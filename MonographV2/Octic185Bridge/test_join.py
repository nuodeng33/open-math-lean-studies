"""Reject malformed inputs and mutations of an actual bridge receipt."""
import argparse
from copy import deepcopy
from pathlib import Path
import tempfile
import join as j

def reject(label,func,*args):
    try:
        func(*args)
    except (ValueError,KeyError,StopIteration,TypeError,FileNotFoundError):
        return label
    raise AssertionError("accepted "+label)

def before(d):
    c=d["c"]
    checks=[]
    for name in ("../X","X.","X/Y","x:12","A..B","β"):
        checks.append(reject(name,j.module,name))
    checks.append(reject("extraneous parent object",c.objects_for,d["manifest"],{**d["packet"]["objects"],"X":{}}))
    for key in ("parts_after","deps","src_after","obj"):
        damaged=deepcopy(d["packet"]["objects"])
        damaged[j.OLD_ROOT][key]=None
        checks.append(reject("parent "+key,c.objects_for,d["manifest"],damaged))
    checks.append(reject("missing private part",j.check_parts,b"module\n",{".olean":"0"*64},"Example"))
    checks.append(reject("bad bundle",j.check_parts,b"import Lean\n",{".olean":"not a hash"},"Example"))
    checks.append(reject("extra executable",j.check_parts,b"import Lean\n",{".olean":"0"*64,".so":"1"*64},"Example"))
    checks.append(reject("warning",c.clean,"warning: any","strict"))
    checks.append(reject("wrong kernel target",c.kernel,"replaying Tail\n",[j.ROOT]))
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        checks.append(reject("missing cache",j.cache_matches,root,d))
        j.write(root/"Identity.json",j.canon(d["packet"]["identity"]))
        checks.append(reject("wrong cache identity",j.cache_matches,root,d))
    j.require(len(j.kernel_groups(d))==6 and len(list(j.batches(d)))==4,"complete schedule")
    return checks

def mutations(d,original):
    result=[]
    def attempt(label,change):
        r=deepcopy(original)
        change(r)
        j.require(r!=original,"ineffective test "+label)
        result.append(reject(label,j.verify,d,r))
    def transcript(r,key,fn):
        rec=r["runs"][key]
        rec["output"]=fn(rec["output"])
        rec["sha256"]=j.sha(rec["output"].encode())
    root=j.ROOT
    old=j.OLD_ROOT
    attempt("missing original",lambda r:r["before"].pop(old))
    attempt("cache source",lambda r:r["before"][old].update(source="1"*64))
    attempt("cached object",lambda r:r["before"][old]["parts"].update({".olean":"1"*64}))
    attempt("hidden post-build change",lambda r:r["after"][old].update(source="2"*64))
    attempt("wrong compiler",lambda r:r["identity"]["compiler"].update(lean="3"*64))
    attempt("different source index",lambda r:r["identity"].update(bridge_manifest="0"*64))
    attempt("missing audited module",lambda r:r["counts"].pop(root))
    attempt("extra unverified command",lambda r:r["runs"].update(Other={}))
    attempt("order",lambda r:r["order"].reverse())
    attempt("omitted support module",lambda r:r["new"].pop("FirstResidueDirections"))
    attempt("missing source object",lambda r:r["new"][root]["parts"].pop(".olean"))
    attempt("dependency removed",lambda r:r["deps"][root].pop(old))
    attempt("endpoint substituted",lambda r:r["claims"].pop(j.GOALS[0]))
    attempt("strict options",lambda r:r["runs"][root]["command"].remove("--trust=0"))
    attempt("extra kernel target",lambda r:r["runs"]["Kernel5"]["command"].append(old))
    attempt("changed probe",lambda r:r["probes"].update(Inspect3="0"*64))
    attempt("wrong transcript",lambda r:r["runs"]["Kernel5"].update(sha256="1"*64))
    for label in (root,"Inspect3","Kernel5"):
        attempt("nonzero "+label,lambda r:r["runs"][label].update(exit=1))
        attempt("missing "+label,lambda r:r["runs"].pop(label))
    attempt("failed strict",lambda r:transcript(r,root,lambda t:t+"\nwarning: bad\n"))
    attempt("empty kernel",lambda r:transcript(r,"Kernel5",lambda t:""))
    attempt("duplicate kernel",lambda r:transcript(r,"Kernel5",lambda t:t+t))
    attempt("changed declaration",lambda r:transcript(r,"Inspect3",lambda t:t.replace(j.GOALS[0],j.GOALS[0]+"_renamed")))
    attempt("unauthorized axiom",lambda r:transcript(r,"Inspect3",lambda t:t.replace("propext","extraAxiom")))
    attempt("parent claim missing",lambda r:transcript(r,"Inspect3",lambda t:t.replace(d["c"].GOALS[-1],"other")))
    j.verify(d,original)
    return result

if __name__=="__main__":
    j.require(__debug__,"optimized Python is unsupported")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=j.DEFAULT_REPO)
    p.add_argument("--verify",type=Path)
    p.add_argument("--sha")
    a=p.parse_args()
    d=j.inputs(a.repo.resolve())
    print("INPUT REJECTIONS",len(before(d)))
    if a.verify:
        record,summary=j.receive(a.verify,a.sha,d)
        print("RECEIPT REJECTIONS",len(mutations(d,record)))
        print("READ BACK",summary)
