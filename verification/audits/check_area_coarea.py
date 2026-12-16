"""面積・余面積の制作計画に明示された依存だけを検査する。Python 3.9 以上。"""
import hashlib
import json
import re
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PLAN = ROOT / "plans/area-coarea.md"

# 58207e4 の前提のうち、線形の場合だけを c486a27 の系13.16に差し替えた。
# 旧証明は定理13.15を引用するため、知識 ID が同じでも使用しない。
SOURCES = {
    "ANA2-C-13.16": "9b0bdafe8de0e1b772b458ba96d650012d317970",
    "ANA2-P-12.15": "891ae5f7b39fddbb669dd8e7972a3e25bac9a73b",
    "ANA2-P-12.19": "891ae5f7b39fddbb669dd8e7972a3e25bac9a73b",
    "ANA2-T-11.3": "687d3b5c71de921ebaa0fb0041e7cc19f68d1fd6",
    "ANA2-T-11.7": "687d3b5c71de921ebaa0fb0041e7cc19f68d1fd6",
    "ANA2-T-12.13": "891ae5f7b39fddbb669dd8e7972a3e25bac9a73b",
    "ANA2-T-13.1": "ff093812df249508f2346a5e04752329c6832a62",
    "ANA2-T-3.5": "d22ee392f0f03b5bcc4f95c89d1e10be9d41931e",
    "ANA2-T-7.5": "01e07282c3c8dba60c9165bdcf36c290ca0a6d23",
    "ANA2-T-8.4": "2bb4e1f84291fa40b4593d2e4d7b4164b761f4e7",
    "CAL2-C-9.11": "de436b36d0547068cefb2e6b43dca54c079b2122",
    "CAL2-T-7.5": "de436b36d0547068cefb2e6b43dca54c079b2122",
    "CAL2-T-9.3": "de436b36d0547068cefb2e6b43dca54c079b2122",
    "LIN2-T-10.6": "a9381b9e1ae9ee6d0ddf31e511bcf79b06147db2",
    "MAN2-P-8.10": "c0526ad2ac1a9cd5ce7ebc31acd85b5e234bcbaf",
}

# 系13.16の直接の前提。計画表にある項目については上と同じ版を用いる。
AFFINE_REFS = {
    "ANA2-T-2.11": "bc40e760b3e37fe283889c27ed7dfe6d43887d50",
    "ANA2-W-11.13": SOURCES["ANA2-T-11.3"],
    "ANA2-P-12.2": "db5d80b8aa8211e2e17e2ae7958c5c03ba7f95a2",
    "ANA2-T-12.13": SOURCES["ANA2-T-12.13"],
    "ANA2-D-12.14": SOURCES["ANA2-P-12.15"],
    "ANA2-P-12.15": SOURCES["ANA2-P-12.15"],
    "ANA2-P-12.16": SOURCES["ANA2-P-12.15"],
    "ANA2-T-13.1": SOURCES["ANA2-T-13.1"],
}
LINEAR_REFS = dict.fromkeys(
    ("LIN1-A4-P-4.4", "LIN1-A4-T-4.5", "LIN1-A4-P-14.2", "LIN1-A4-T-14.1"),
    "c60b7f8b3c9cb7e54018732e3dc39ecf918b0551",
)


def check_affine(row):
    refs = {ref["target"] for ref in row["explicit_refs"]}
    if refs != AFFINE_REFS.keys() or set(row["prior_knowledge_ids"]) != LINEAR_REFS.keys():
        raise ValueError("系13.16の直接証明と台帳の参照を再照合してください")


def read_table(text):
    part = text.split("## 証明の順序\n", 1)[1].split("\n## ", 1)[0]
    table = [s.strip() for s in part.splitlines() if s.strip().startswith("|")]
    graph = {}
    for row in table[2:]:
        if row.count("|") != 4 or not row.endswith("|"):
            raise ValueError(f"列数を確認してください　{row}")
        node, claim, refs = (cell.strip() for cell in row[1:-1].split("|"))
        if not re.fullmatch("[A-Z]+", node) or node in graph or not claim or not refs:
            raise ValueError(f"記号の重複または記入漏れ　{row}")
        graph[node] = refs.split()
    missing = set("HNLJAVSOZMPCR") - graph.keys()
    if missing:
        raise ValueError(f"行がありません　{sorted(missing)}")
    return graph


def check_graph(graph):
    external = {p for refs in graph.values() for p in refs} - graph.keys()
    unknown = external - SOURCES.keys()
    if unknown:
        raise ValueError(f"未登録または独立性の再確認が必要な前提　{sorted(unknown)}")
    try:
        TopologicalSorter(graph).prepare()
    except CycleError as exc:
        raise ValueError("循環　" + " → ".join(exc.args[1])) from exc
    seen = set(external)
    for node, refs in graph.items():
        forward = set(refs) - seen
        if forward:
            raise ValueError(f"{node} が未証明の段階を先取りしています　{sorted(forward)}")
        seen.add(node)
    return external


def check_sources(external):
    courses = json.loads((ROOT / "registry/sources.json").read_text(encoding="utf-8"))["courses"]
    expected = {key: SOURCES[key] for key in external}
    if "ANA2-C-13.16" in external:
        expected.update(AFFINE_REFS)
        expected.update(LINEAR_REFS)
    records = {}
    for course in sorted({key.split("-")[0] for key in expected}):
        ledger = ROOT / courses[course]["ledger"]
        data = json.loads(ledger.read_text(encoding="utf-8"))
        for row in data["records"]:
            key = row["id"]
            if key in expected:
                if key in records:
                    raise ValueError(f"知識 ID の重複　{key}")
                records[key] = row, data.get("source_blob_sha")
    if "ANA2-C-13.16" in external:
        check_affine(records["ANA2-C-13.16"][0])
    for key in sorted(expected):
        row, main_blob = records[key]
        src = row.get("source", {})
        path = src.get("path") or row["source_path"]
        blob = src.get("blob_sha") or row.get("source_blob_sha") or main_blob
        data = (ROOT / path).read_bytes().replace(b"\r\n", b"\n")
        actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if actual != blob or actual != expected[key]:
            raise ValueError(f"{key} の原稿と台帳を再照合してください　{path}")


def main():
    graph = read_table(PLAN.read_text(encoding="utf-8"))
    external = check_graph(graph)
    check_sources(external)
    print(f"表の {len(graph)} 段階に循環・先取りなし。外部 {len(external)} 項目の原稿の版が一致。")
    print("表にない依存、各証明の妥当性、Lean の検証は別途確認してください。")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, IndexError, KeyError) as error:
        raise SystemExit(f"要確認　{error}") from error
