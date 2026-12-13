#!/usr/bin/env python3
"""Regenerate derived lookup indexes without changing mathematical or verification records."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()

def load(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))

def blob(path):
    data = (ROOT / path).read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

pending = {}
def save(path, data):
    pending[path] = data

sources = load("registry/sources.json")
catalog = load("registry/catalog.json")
existing = {c["id"]: c for c in catalog["courses"]}
rows = []
for cid, spec in sources["courses"].items():
    ledger = load(spec["ledger"])
    sha = blob(spec["current"])
    if ledger.get("source_blob_sha") != sha:
        raise SystemExit(f"{cid}: ledger and current source differ; reconcile before indexing")
    spec["current_blob_sha"] = sha
    items = ledger.get("records", ledger.get("items"))
    if not isinstance(items, list):
        raise SystemExit(f"{cid}: unknown ledger structure")
    search = {"schema_version": 1, "course_id": cid, "ledger": spec["ledger"],
              "source": spec["current"], "source_blob_sha": sha,
              "items": [{k: (x.get("title") or x.get("name") if k == "title" else x.get(k))
                         for k in ("id", "title", "kind", "lecture", "number", "status")}
                        for x in items]}
    path = f"registry/search/{cid}.json"
    save(path, search)
    row = dict(existing.get(cid, {}))
    row.update(id=cid, source=spec["current"], ledger=spec["ledger"], search=path,
               items=len(items), registered_ledger=spec.get("registered_ledger"))
    if "title" not in row:
        row["title"] = ledger.get("course_title", ledger.get("title", cid))
    if "semester" not in row:
        row["semester"] = ledger.get("semester")
    rows.append(row)
catalog["courses"] = rows
save("registry/catalog.json", catalog)
save("registry/sources.json", sources)

idx = load("verification/index.json")
ids = list(sources["courses"])
evidence = sorted(str(p.relative_to(ROOT)) for p in (ROOT / "verification").rglob("*")
                  if p.is_file() and not str(p.relative_to(ROOT)).startswith(("verification/cleanup-", "verification/courses/"))
                  and p.name != "index.json" and p.suffix != ".tex")
def course_of(part):
    matches = [cid for cid in ids if part == cid or part.startswith((cid+"-", cid+"."))]
    return max(matches, key=len) if matches else None
def owners(path):
    return {course_of(part) for part in path.split("/")[1:]} - {None}

summaries = []
for cid in ids:
    path = f"verification/courses/{cid}.json"
    data = load(path) if (ROOT / path).exists() else {
        "schema_version":1, "course_id":cid,
        "note":"paths は関連ファイルの索引であり、検証済み判定を意味しない。",
        "records":[], "batches":[]}
    data["paths"] = [p for p in evidence if cid in owners(p)]
    save(path, data)
    summaries.append(dict(course_id=cid,path=path,records=len(data["records"]),
                          batches=len(data["batches"]),related_files=len(data["paths"])))
shared = load(idx["shared"])
shared["paths"] = [p for p in evidence if not owners(p)]
save(idx["shared"], shared)
idx.update(courses=summaries, records_total=sum(x["records"] for x in summaries)+len(shared["records"]),
           batches_total=sum(x["batches"] for x in summaries)+len(shared["batches"]))
save("verification/index.json", idx)

changed = [p for p,d in pending.items() if not (ROOT/p).exists() or load(p) != d]
if args.check:
    if changed:
        raise SystemExit("Stale indexes: " + ", ".join(changed))
else:
    for path in changed:
        file = ROOT / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(json.dumps(pending[path], ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
print(f"{len(rows)} courses; {sum(x['items'] for x in rows)} knowledge items; {idx['records_total']} verification records; {len(changed)} updated/stale indexes")
