import json, pathlib, subprocess, shutil, re, os
P=pathlib.Path
def run(*args): return subprocess.check_output(args,text=True).strip()
def go(*args): subprocess.run(args,check=True)
def blob(path): return run("git","hash-object",str(path))
def save(path,obj): P(path).write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n")
base="d0a92cbeb980fd1108e8421d2635b75fd1fe0a45"
config=json.loads(P("/tmp/semester5-publication.json").read_text())
go("git","fetch","origin","main")
assert run("git","rev-parse","origin/main")==base, "main advanced; rebase publication plan first"
go("git","checkout","--detach",base)
idx=json.loads(P("registry/index.json").read_text())
readme=P("README.md").read_text()
site=P("docs/index.html").read_text()
progress=P("verification/semester5-revision-progress-2026-12-13.md").read_text()
log=["# 3年次前期 改訂確認版公開記録（2026-12-13）","", "ユーザーの掲載指示による確認版の公開。正式完成・独立査読・全対象Lean・意味依存監査を完了したものではない。", "既存の公開PDFは下記候補保存領域とGit履歴に保持。検査済みバイト列のまま反映。",""]
for c in config:
    id=c["id"]; ref=c["ref"]; path=f"docs/pdf-revised/{id}.pdf"; ledger=f"registry/knowledge/{id}.json"
    assert blob(path)==c["old"],f"{id}: previous PDF changed"
    go("git","fetch","--no-tags","origin",ref)
    go("git","checkout",ref,"--",c["source"],ledger,c["record"],*c.get("extras",[]))
    j=json.loads(P(ledger).read_text())
    for s in j["source_files"]:
        assert blob(s["path"])==s["blob_sha"],(id,s["path"])
    assert blob(c["source"]+"/main.tex")==j["source_blob_sha"],id
    records=j.get("records",j.get("items",[]))
    assert len(records)==c["total"] and len({r["id"] for r in records})==c["total"],id
    assert j["counts"]["問"]==c["questions"],id
    assert j["pdf_review"]["pdf_blob"]==c["blob"] and j["pdf_review"]["pages"]==c["pages"],id
    tmp=P("/tmp/semester5-artifacts")/id; tmp.mkdir(parents=True,exist_ok=True)
    go("gh","run","download",str(c["run"]),"--repo","HaWkoods/tokuron","-n",c["artifact"],"-D",str(tmp))
    pdfs=list(tmp.rglob(id+".pdf")); assert len(pdfs)==1,id
    assert blob(pdfs[0])==c["blob"],(id,"PDF hash mismatch")
    info=run("pdfinfo",str(pdfs[0]))
    assert re.search(r"Pages:\s+"+str(c["pages"])+r"\s",info),id
    assert re.search(r"Page size:.*A4",info),id
    archive=P("verification/pdf-candidates/semester5-before-2026-12-13")/(id+".pdf")
    archive.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(path,archive); assert blob(archive)==c["old"],id
    shutil.copyfile(pdfs[0],path)
    assert blob(path)==c["blob"],id
    status=f"revision_{c['version']:03d}_preview_published_pending_full_audits"
    label=f"第{c['version']}稿・増補確認版"
    j["production_status"]=status
    j["pdf_review"].update(status=status,publication="user-directed preview publication; full audits pending",published_path=path,published_pdf_blob_sha=c["blob"],published_as=label,publication_review_record="verification/semester5-publication-2026-12-13.md")
    j["pdf_preview"]={"path":path,"blob_sha":c["blob"],"pages":c["pages"],"paper":"A4","status":status}
    save(ledger,j)
    row=next(x for x in idx["courses"] if x["id"]==id)
    row.update(source_blob_sha=j["source_blob_sha"],total=c["total"],counts=j["counts"],production_status=status,pdf_review=j["pdf_review"],pdf_preview=j["pdf_preview"])
    if "explicit_prior_knowledge_ids" in j: row["explicit_prior_knowledge_ids"]=j["explicit_prior_knowledge_ids"]
    replacement=f'- [{c["title"]}（{label}・A4・{c["pages"]}頁・全15回）]({path}) — [原稿]({c["source"]}/main.tex) — [改訂・検査記録]({c["record"]})。全{c["total"]}知識項目・演習{c["questions"]}問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。'
    pattern=r"(?m)^- \[[^\n]*\]\("+re.escape(path)+r"\)[^\n]*$"
    readme,n=re.subn(pattern,lambda m: replacement,readme); assert n==1,(id,"README")
    pattern=r'<article class="course" data-search="'+id+r' [^>]*>.*?</article>'
    def card(m):
        t=m.group(0)
        t=re.sub(r'<span class="ready">[^<]*</span>','<span class="ready">増補確認版あり</span>',t)
        t=re.sub(r'(<a class="primary"[^>]*>)[^<]*(</a>)',r'\1改訂確認版を閲覧\2',t)
        t=re.sub(r'<small>[^<]*</small>',f'<small>A4 · {c["pages"]}ページ · 全15回 · 第{c["version"]}稿（増補確認版・形式検証・数学査読中）</small>',t)
        return t
    site,n=re.subn(pattern,card,site,flags=re.S); assert n==1,(id,"site")
    log.append(f'- {id}: {label} {c["pages"]}頁、{c["total"]}項目・{c["questions"]}問。候補固定 {ref}、run {c["run"]}、PDF blob {c["blob"]}。旧版 {c["old"]} を {archive} に保持。原稿と台帳の全source_files blob、PDFと候補ハッシュ一致を確認。')
    progress=re.sub(r"(?m)^- "+id+r"：.*$",lambda m:f'- {id}：{label} {c["pages"]}頁、{c["total"]}項目・{c["questions"]}問。候補検査済み、[公開PDF](../{path})・[改訂記録](../{c["record"]})。正式完成ではない。',progress)
    print("VERIFIED",id,c["blob"],flush=True)
save("registry/index.json",idx)
P("README.md").write_text(readme)
P("docs/index.html").write_text(site)
progress=progress.replace("旧公開版維持","旧公開版の履歴を維持し、検査済み候補を確認版として掲載")
P("verification/semester5-revision-progress-2026-12-13.md").write_text(progress)
P("verification/semester5-publication-2026-12-13.md").write_text("\n".join(log)+"\n")
go("git","add","README.md","docs","lectures","registry","verification")
go("git","config","user.name","github-actions[bot]")
go("git","config","user.email","41898282+github-actions[bot]@users.noreply.github.com")
go("git","commit","-m","[reviewed-pdf] Publish verified semester 5 revision previews atomically")
go("git","push","origin","HEAD:refs/heads/publish/semester5-reviewed-20261213-output")
print("OUTPUT_COMMIT",run("git","rev-parse","HEAD"),flush=True)
