"""Link the unchanged 198 system-185 modules to the normalized Q chart."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
DEFAULT_REPO = HERE.parents[1]
INDEX = "06b04f4eac11188f5a976bd127adccc3d7dc3557aae430f2c1fb63f846b689b4"
PARENT = "9df47e457022ba382e2ba05fd2427880db07fff496184d925d1a8f09049c58a4"
MANIFEST = "08d1d4088bd526667b47fa005b3f2a2879d5de8fad7d503ca4b6b2f7ef23473c"
CACHE = "octic-185-v1-61ef2aeaccd57b55bb8208c313b715ae65ae3e8e60d1d6ac0790b729ca244a2f-52134438813-1"
COMPILER = {"lean": "d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490",
            "leanchecker": "437c52be453b0bd769f2c9f852f4a8f1668888a8e7c50b063722e534c5993dd0"}
FIRST = {"checks185.py":"7cf67bc84fc967dd904d1636b4b485bab305a0a28d09bf181d56a41ccae4da23",
         "replay.py":"795fd45951103afcf83cbbb82607e7ad81a4b8ac805b48c29ba2b06ad020faa2"}
STEM = "FirstPeakOctic185"
ROOT = STEM + "Link"
NS = "MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Q185."
GOALS = [NS+x for x in ("excluded", "no_normalized_Q_185", "no_integral_Q_185", "pole_of_Q_185")]
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
OLD_ROOT = "BReflection.OcticDirectRequiredTargets"
PREFIX = "BReflection."

def require(ok,reason):
    if not ok:
        raise ValueError(str(reason))

def sha(data):
    return hashlib.sha256(data).hexdigest()

def canon(obj):
    return json.dumps(obj,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode()

def regular(f):
    require(f.is_file() and not f.is_symlink() and not f.parent.is_symlink(),f)
    return f

def filehash(f):
    with regular(f).open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()

def module(n):
    require(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*",n,re.ASCII),n)
    return Path(*n.split(".")).with_suffix(".lean")

def python_module(n,p):
    spec=importlib.util.spec_from_file_location(n,p)
    app=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(app)
    return app

def program_identity(packet):
    current=packet["identity"]
    return dict(current,programs={**current["programs"],**FIRST})

def parent_packages(root,regenerate):
    mono=root/"MonographV2"
    parent=mono/"Octic185Receipts"
    require(filehash(parent/"Receipt.b64")==PARENT,"unrecognized parent")
    require(filehash(parent/"Sources.json")==MANIFEST,"parent inventory")
    require(filehash(parent/"replay.py")=="d0596c6ff634c4ef0854982e031eb20378377cb19f5c904fdd45e9061e22e49c","replay reader")
    base=mono/"Octic185"
    sys.path.insert(0,str(base))
    proof=python_module("octic_parent",parent/"replay.py")
    cfg,m,r=proof.load()
    require(cfg["initial_run"]==52134438813,"cache provenance")
    proof.verify(cfg,m,r,rebuild=regenerate)
    runner=python_module("octic_runner",base/"replay.py")
    require(runner.c is proof.checker and r["identity"]["flags"]==runner.c.FLAGS,"parent flags")
    return m,r,runner

def inputs(repo,regenerate=False):
    m,packet,runner=parent_packages(repo,regenerate)
    c=runner.c
    require(filehash(HERE/"Sources.json")==INDEX,"bridge inventory")
    from source185 import IMPORT
    refs=json.loads((HERE/"Sources.json").read_bytes())
    order=list(refs)
    require(len(order)==18 and order[-4:]==[STEM+s for s in ("Base","Rows","Pole","Link")],"bridge inputs")
    require(not set(order)&set(m["order"]) and m["root"]==OLD_ROOT,"separate roots")
    old={n:dict(source=p["src"],parts=p["parts"]) for n,p in packet["objects"].items()}
    graph={n:list(p["deps"]) for n,p in packet["objects"].items()}
    sources={}
    libs={d for row in m["sources"].values()for d in row["imports"] if d.startswith("Mathlib.")}
    for n,h in refs.items():
        f=(HERE if n.startswith(STEM)else repo/"MonographV2/Chapter03/Lean")/module(n)
        raw=regular(f).read_bytes()
        require(sha(raw)==h,n+" source")
        imports=IMPORT.findall(raw.decode())
        require(imports and len(set(imports))==len(imports),n+" import list")
        for d in imports:
            if d.startswith("Mathlib."):
                libs.add(d)
            else:
                require(d in graph,n+" unknown or late import "+d)
        graph[n]=[d for d in imports if d in graph]
        sources[n]=raw
    require(all(re.fullmatch(r"Mathlib(?:\.[A-Za-z_]\w*)+",x,re.ASCII)for x in libs),"external libraries")
    require(graph[ROOT]==[STEM+"Pole",OLD_ROOT],"bridge must consume the original terminal")
    raw=sources[STEM+"Base"]
    hit=re.findall(rb"def orig : List .*? := \[([^\]]+)\]",raw)
    require(len(hit)==1 and [int(w,16) for w in hit[0].split(b",")]==[int(w,16)for w in m["words"]],"26 original words")
    require(b"apply sys185_reflection_octic_rank_qsq0_dir_ideal"in sources[ROOT],"literal consumer")
    reached=set()
    def visit(n):
        if n in reached:return
        for d in graph[n]:visit(d)
        reached.add(n)
    visit(ROOT)
    require(len(reached)==216 and reached==set(graph),"full closure")
    identity=dict(root=ROOT,cache=CACHE,parent=PARENT,parent_manifest=MANIFEST,bridge_manifest=INDEX,
                  driver=filehash(HERE/"join.py"),compiler=COMPILER,lean=packet["identity"]["lean"],
                  flags=c.FLAGS,pins=c.PINS,old_identity=sha(canon(program_identity(packet))))
    return dict(runner=runner,c=c,order=order,libs=sorted(libs),graph=graph,sources=sources,
                packet=packet,old=old,identity=identity,manifest=m)

def products(f):
    return {ext:filehash(f.with_suffix(ext)) for ext in SUFFIXES if os.path.lexists(f.with_suffix(ext))}

def inspect(home,names):
    return {n:dict(source=filehash(home/module(n)),parts=products(home/module(n)))for n in names}

def cache_matches(cache,d):
    require(cache.is_dir() and not cache.is_symlink(),"cache directory")
    packet=d["packet"]
    require(json.loads(regular(cache/"Identity.json").read_bytes())==program_identity(packet),"initial cache identity")
    old=inspect(cache,d["old"])
    require(old==d["old"],"cache source or object mismatch")
    for log,buf in packet["logs"].items():
        require(re.fullmatch("[A-Za-z0-9_.]+",log) and regular(cache/log).read_bytes()==buf.encode(),"cached transcript "+log)
    for key,h in packet["probes"].items():
        require(filehash(cache/(key+".lean"))==h,"cached inspection "+key)
    return old

def copy_parent(cache,joined,expected):
    for n,record in expected.items():
        path=module(n)
        for suffix,h in [(".lean",record["source"]),*record["parts"].items()]:
            src=regular(cache/path.with_suffix(suffix))
            dest=joined/path.with_suffix(suffix)
            dest.parent.mkdir(parents=True,exist_ok=True)
            data=src.read_bytes()
            require(sha(data)==h,n+" changed while copying")
            with dest.open("xb")as f:f.write(data)
            require(filehash(dest)==h,n+" copy")

def batches(d):
    order=d["order"]
    pure=[n for n in order if d["sources"][n].lstrip().startswith(b"module\n")]
    plain=[n for n in order if n not in pure]
    require(len(pure)==10 and len(plain)==8 and plain[-1]==ROOT,"audit partition")
    for i,(names,all_parts) in enumerate(((pure[:5],True),(pure[5:],True),(plain[:4],False),(plain[4:],False))):
        wanted=[*GOALS,d["c"].GOALS[-1]]if ROOT in names else []
        yield f"Inspect{i}",names,d["c"].probe(names,all_parts,wanted),wanted

def kernel_groups(d):
    order=d["order"]
    groups=[order[i:i+4]for i in range(0,len(order)-1,4)]
    groups[-1]=[n for n in groups[-1]if n!=ROOT]
    groups.append([ROOT])
    require([n for batch in groups for n in batch]==order,"replay coverage")
    return groups

def check_parts(raw,parts,n):
    fields={".olean"}
    if raw.lstrip().startswith(b"module\n"):fields|={".olean.private",".olean.server"}
    require(fields<=set(parts)<=fields|{".ir",".ir.sig"} and
            all(re.fullmatch("[0-9a-f]{64}",h)for h in parts.values()),n+" compiled parts")

def verify(d,r):
    keys={"identity","before","after","new","deps","probes","runs","claims","counts","order"}
    require(set(r)==keys and r["identity"]==d["identity"] and r["order"]==d["order"],"bridge identity")
    require(r["before"]==d["old"] and set(r["after"])==set(d["graph"]),"full object closure")
    require(set(r["new"])==set(r["deps"])==set(d["order"]),"new module coverage")
    require(r["after"]=={**r["before"],**r["new"]},"before/after agreement")
    runs=r["runs"];seen=set();c=d["c"]
    def log(label,cmd):
        rec=runs[label]
        require(set(rec)=={"command","exit","sha256","output","seconds"} and rec["command"]==cmd,label+" command")
        require(type(rec["exit"])is int and rec["exit"]==0 and math.isfinite(rec["seconds"]) and rec["seconds"]>=0,label+" exit")
        require(sha(rec["output"].encode())==rec["sha256"],label+" log")
        c.clean(rec["output"],label)
        seen.add(label)
        return rec["output"]
    for n,buf in d["sources"].items():
        path=module(n)
        res=r["new"][n]
        require(set(res)=={"source","parts"}and res["source"]==sha(buf),n+" build source")
        check_parts(buf,res["parts"],n)
        require(r["deps"][n]=={u:sha(canon(r["after"][u]))for u in d["graph"][n]},n+" parent bundles")
        log(n,["lean",*c.FLAGS,"-o",path.with_suffix(".olean").as_posix(),path.as_posix()])
    rows={};probes={};claims={}
    for label,names,buf,goals in batches(d):
        probes[label]=sha(buf)
        text=log(label,["lean",*c.FLAGS,label+".lean"])
        part,ax=c.read_audit(text,names,goals)
        require(not set(part)&set(rows),label+" duplicate audit")
        rows.update(part);claims.update(ax)
    require(probes==r["probes"] and set(rows)==set(d["order"]),"probe coverage")
    require({n:len(entries)for n,entries in rows.items()}==r["counts"],"declaration counts")
    require(r["claims"]==claims and claims[c.GOALS[-1]]==d["packet"]["claims"][c.GOALS[-1]],"parent conclusion")
    for name in GOALS:
        entry=rows[ROOT][name]
        require(entry["theorem"] is True and sorted(entry["axioms"])==claims[name],name)
    for owner,names in (("Base",["degree","squares","exclude_of_ideal"]),
                        ("Rows",["equations","vanish","no_Q"]),
                        ("Pole",["lift_inverse","reduce_matrix","bounded_Q"]),("Link",["original_eq"])):
        for n in names:require(rows[STEM+owner][NS+n]["theorem"] is True,n)
    for i,group in enumerate(kernel_groups(d)):
        c.kernel(log(f"Kernel{i}",["leanchecker","-v",*group]),group)
    require(seen==set(runs),"unexpected command")
    return dict(modules=len(r["after"]),compiled=len(rows),declarations=sum(r["counts"].values()),goals=GOALS)

def write(file,data):
    file.parent.mkdir(exist_ok=True,parents=True)
    with file.open("xb") as out:out.write(data)
    require(filehash(file)==sha(data),file.name+" read-back")

def build(d,a):
    require(sys.platform.startswith("linux"),"Linux runner required")
    for path in (a.work,a.cache,a.bin,a.packages):
        require(path and path.is_absolute(),"absolute paths required")
    require(not a.work.resolve().is_relative_to(a.repo.resolve()) and
            not a.work.resolve().is_relative_to(a.cache.resolve()),"separate fresh output")
    a.work.mkdir(exist_ok=False,parents=True)
    joined=a.work/"Objects";reports=a.work/"Reports"
    joined.mkdir();reports.mkdir()
    env,version=d["runner"].read_env(joined,a.bin,a.packages)
    c=d["c"]
    require(version==d["identity"]["lean"],"compiler version")
    require({n:filehash(a.bin/n)for n in COMPILER}==COMPILER,"unexpected tools")
    before=cache_matches(a.cache,d)
    copy_parent(a.cache,joined,before)
    require(inspect(joined,before)==before,"staged cache")
    print("Verified all",len(before),"archived source and object bundles",flush=True)
    runs={};built={};deps={};probes={};counts={};claims={}
    def execute(label,cmd):
        start=time.monotonic()
        job=subprocess.run([str(a.bin/cmd[0]),*cmd[1:]],cwd=joined,env=env,stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1800)
        text=job.stdout.decode()
        write(reports/(label+".log"),job.stdout)
        elapsed=round(time.monotonic()-start,3)
        print("CHECK",label,job.returncode,elapsed,flush=True)
        if job.returncode:print(text[:3000],text[-1500:],flush=True)
        require(job.returncode==0,label)
        c.clean(text,label)
        runs[label]=dict(command=cmd,exit=job.returncode,output=text,sha256=sha(job.stdout),seconds=elapsed)
        return text
    for n,buf in d["sources"].items():
        known={**before,**built}
        path=module(n)
        deps[n]={m:sha(canon(known[m]))for m in d["graph"][n]}
        write(joined/path,buf)
        execute(n,["lean",*c.FLAGS,"-o",path.with_suffix(".olean").as_posix(),path.as_posix()])
        built[n]=inspect(joined,[n])[n]
        require(built[n]["source"]==sha(buf),n+" source changed")
        check_parts(buf,built[n]["parts"],n)
    for label,names,buf,wanted in batches(d):
        probes[label]=sha(buf)
        write(joined/(label+".lean"),buf)
        log=execute(label,["lean",*c.FLAGS,label+".lean"])
        entries,ax=c.read_audit(log,names,wanted)
        counts.update({n:len(table)for n,table in entries.items()})
        claims.update(ax)
    for i,group in enumerate(kernel_groups(d)):
        c.kernel(execute(f"Kernel{i}",["leanchecker","-v",*group]),group)
    require(cache_matches(a.cache,d)==before,"cache changed")
    for key,h in probes.items():require(filehash(joined/(key+".lean"))==h,"inspection changed")
    for key,entry in runs.items():require(filehash(reports/(key+".log"))==entry["sha256"],"transcript changed")
    after=inspect(joined,d["graph"])
    report=dict(identity=d["identity"],before=before,after=after,new=built,deps=deps,
                probes=probes,runs=runs,claims=claims,counts=counts,order=d["order"])
    data=c.encode(report)
    summary=verify(d,c.unpack(data))
    write(reports/"Bridge.b64",data)
    write(reports/"Accepted.json",canon(dict(**summary,sha256=sha(data),bytes=len(data))))
    print("ACCEPTED",sha(data),summary)

def receive(path,h,d):
    require(h and re.fullmatch("[a-f0-9]{64}",h),"expected receipt hash")
    data=regular(path).read_bytes()
    require(sha(data)==h,"receipt digest")
    obj=d["c"].unpack(data)
    summary=verify(d,obj)
    return obj,summary

def main():
    require(__debug__,"optimized Python is not supported")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=DEFAULT_REPO)
    for k in ("cache","bin","packages"):p.add_argument("--"+k,type=Path)
    p.add_argument("--sha")
    p.add_argument("--rebuild-inputs",action="store_true")
    group=p.add_mutually_exclusive_group()
    group.add_argument("--work",type=Path)
    group.add_argument("--verify",type=Path)
    group.add_argument("--imports",action="store_true")
    a=p.parse_args()
    require(not(a.imports and a.rebuild_inputs),"select imports separately")
    d=inputs(a.repo.resolve(),a.rebuild_inputs)
    if a.imports:print(*d["libs"],sep="\n")
    elif a.verify:print("VERIFIED",receive(a.verify,a.sha,d)[1])
    elif a.work:build(d,a)
    else:
        list(batches(d));kernel_groups(d)
        print("INPUTS",len(d["old"]),len(d["order"]),len(d["graph"]),d["identity"]["bridge_manifest"])

if __name__=="__main__":
    main()

