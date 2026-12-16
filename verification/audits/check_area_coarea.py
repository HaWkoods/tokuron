"""面積・余面積の制作計画に明示された依存だけを検査する。Python 3.9 以上。"""
import hashlib
import json
import re
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PLAN = ROOT / "plans/area-coarea.md"

# 58207e4 で各証明の使える範囲を確認した。変更時は引用元の論証を再読する。
# 例えば ANA2-C-13.16 は ANA2-T-13.15 に依存し、線形版の出発点には使えない。
SOURCES = {
    "ANA2-P-12.15": "891ae5f7b39fddbb669dd8e7972a3e25bac9a73b",
    "ANA2-P-12.19": "891ae5f7b39fddbb669dd8e7972a3e25bac9a73b",
    "ANA2-T-11.3": "687d3b5c71de921ebaa0fb0041e7cc19f68d1fd6",
    "ANA2-T-11.7": "687d3b5c71de921ebaa0fb0041e7cc19f68d1fd6",
    "ANA2-T-12.13": "891ae5f7b39fddbb669dd8e7972a3e25bac9a73b",
    "ANA2-T-12.18": "891ae5f7b39fddbb669dd8e7972a3e25bac9a73b",
    "ANA2-T-13.1": "ff093812df249508f2346a5e04752329c6832a62",
    "ANA2-T-3.5": "d22ee392f0f03b5bcc4f95c89d1e10be9d41931e",
    "ANA2-T-7.5": "01e07282c3c8dba60c9165bdcf36c290ca0a6d23",
    "ANA2-T-8.4": "2bb4e1f84291fa40b4593d2e4d7b4164b761f4e7",
    "CAL2-C-9.11": "de436b36d0547068cefb2e6b43dca54c079b2122",
    "CAL2-T-13.4": "de436b36d0547068cefb2e6b43dca54c079b2122",
    "CAL2-T-7.5": "de436b36d0547068cefb2e6b43dca54c079b2122",
    "CAL2-T-9.3": "de436b36d0547068cefb2e6b43dca54c079b2122",
    "LIN2-T-10.6": "a9381b9e1ae9ee6d0ddf31e511bcf79b06147db2",
    "MAN2-P-8.10": "c0526ad2ac1a9cd5ce7ebc31acd85b5e234bcbaf",
}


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
    records = {}
    for course in sorted({key.split("-")[0] for key in external}):
        ledger = ROOT / courses[course]["ledger"]
        for row in json.loads(ledger.read_text(encoding="utf-8"))["records"]:
            key = row["id"]
            if key in external:
                if key in records:
                    raise ValueError(f"知識 ID の重複　{key}")
                records[key] = row
    for key in sorted(external):
        row = records[key]
        src = row.get("source", {})
        path = src.get("path") or row["source_path"]
        blob = src.get("blob_sha") or row["source_blob_sha"]
        data = (ROOT / path).read_bytes().replace(b"\r\n", b"\n")
        actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if actual != blob or actual != SOURCES[key]:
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
