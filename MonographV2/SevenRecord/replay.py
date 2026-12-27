"""Check the archived Chapter 7 geometry audit against a local source tree."""
from pathlib import Path
import argparse
import ast
import base64
import hashlib
import json
import re
import zlib

HERE = Path(__file__).resolve().parent
PIN = "e67f72072362d67b289ef1f8f33525fb0c8c18ef07a025e6a23c802b409d4f30"
FULL = "5a3a6f666690c465889a62843ebe25d6c3035fa77e60e6a3aa556076860a9e03"
GROUP = "04792a2e2ff95af8cfc0246d03f8f391f55cbebfcf7d41c3be185b87c6aacc45"
FIVE = {"Intrinsic", "IntrinsicExamples", "ProjectionAxis", "ProjectionBands", "Triangulation"}
CHECKS = {"CheckBase.lean", "CheckProper.lean", "CheckSharp.lean", "CheckTarget.lean"}
HEAD = re.compile(r"^(\['[^\n]*?\]) (\d+\.?\d*) (-?\d+) ", re.M)
AXIOMS = {"Quot.sound", "Classical.choice", "propext"}


def need(test, message):
    if not test:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def reader():
    data = (HERE / "Record.b64").read_bytes()
    need(sha(data) == PIN, "record digest")
    out = json.loads(zlib.decompress(base64.b64decode(data.strip(), validate=True)))
    return {k:base64.b64decode(v,validate=True) for k,v in out.items()}


def unpack(rec, name):
    return rec[name].decode("utf-8").replace("\r\n","\n")


def modules(rec, repo):
    root = Path(repo).resolve() / "StructureCompetition/Lean"
    marks = json.loads(rec["hashes.json"])
    raw = "".join(marks[k] + "  " + k + "\n" for k in sorted(marks)).encode()
    need(len(marks)==283 and raw==rec["sources.sha256"] and sha(raw)==FULL, "source inventory")
    subset = [p for p in sorted(marks) if p.split('/')[1] in FIVE]
    selected = "".join(marks[k] + "  " + k + "\n" for k in subset).encode()
    need(len(subset)==191 and sha(selected)==GROUP, "five subject directories")
    report = (root/"Audit/CHAPTER7_BLIND.zh.md").read_text(encoding="utf-8")
    need(FULL in report and GROUP in report, "published fingerprints")
    examples = (root/"Audit/CHAPTER7_BLIND_CHECKS.zh.md").read_text(encoding="utf-8")
    for n in CHECKS:
        need(unpack(rec,n) in examples, n+" transcription")
    ids, deps, official = {}, {}, set()
    for rel,digest in marks.items():
        raw = (root/rel).read_bytes()
        need(sha(raw)==digest, rel)
        text = raw.decode("utf-8")
        n = rel[:-5].replace("/",".")
        imports = re.findall(r"^(?:public )?(?:meta )?import\s+(StructureCompetition\.\S+)",text,re.M)
        need(all(k in ids for k in imports), n+" import order")
        ids[n] = sha(raw + str([ids[k] for k in imports]).encode())
        deps[n] = imports
        if n.startswith("Audit."):
            official.update(re.findall(r"^#print axioms (\S+)",text,re.M))
    need(ids==json.loads(rec["built.json"])==json.loads(rec["replay.json"]), "recursive digests")
    leaves = set(ids)-{k for parents in deps.values() for k in parents}
    need(len(leaves)==8 and all(k.startswith("Audit.") for k in leaves), "eight audit entries")
    for p in ("Probe.lean","Inspection.lean"):
        need(set(re.findall(r"^import (Audit\.\S+)",unpack(rec,p),re.M))==leaves,p+" parents")
    return ids,official


def records(rec):
    text = unpack(rec,"audit.log")
    heads = list(HEAD.finditer(text))
    need(len(heads)==325 and heads[0].start()==0, "number of commands")
    for i,m in enumerate(heads):
        stop = heads[i+1].start() if i+1 < len(heads) else len(text)
        yield i, ast.literal_eval(m[1]), int(m[3]), text[m.end():stop].rstrip()


def verify(rec,repo):
    modules_seen,official = modules(rec,repo)
    compiled,checked,last,fail = {},{},{},[]
    batches = 0
    for i,cmd,rc,out in records(rec):
        if rc:
            need(len(cmd)==1 and cmd[0] in CHECKS and "error:" in out, "nonzero status")
            fail.append((cmd[0],i))
            continue
        need(not re.search(r"\b(?:warning|error)(?:\([^\)]*\))?:|\bsorryAx\b",out), "successful log")
        if cmd[0]=="-o":
            need(len(cmd)==3 and cmd[2].endswith(".lean") and cmd[1]==cmd[2][:-5]+".olean","compiler argument")
            compiled[cmd[2][:-5].replace("\\",".")] = i
        elif cmd==["--stdin"]:
            batches += 1
            for l in out.splitlines():
                n = l.removeprefix("replaying ")
                need(l=="replaying "+n and n not in checked and n in compiled, l)
                checked[n]=i
        else:
            need(len(cmd)==1 and cmd[0] in CHECKS|{"Probe.lean","Inspection.lean"}, "unexpected command")
            last[cmd[0]]=(i,out)
    need(compiled.keys()==checked.keys()==modules_seen.keys() and batches==30, "module coverage")
    need(all(checked[n]>t for n,t in compiled.items()), "replay predates compilation")
    need(set(last)==CHECKS|{"Probe.lean","Inspection.lean"}, "checks")
    need(fail==[("CheckSharp.lean",202),("CheckProper.lean",263)] and
         all(last[k][0]>i for k,i in fail), "preliminary failures and successful replacements")
    need(all(not last[n][1] for n in CHECKS), "external examples")
    need(min(last[n][0] for n in ("Probe.lean","Inspection.lean"))>max(checked.values()), "audit timing")
    probed = re.findall(r"^#print axioms (\S+)",unpack(rec,"Probe.lean"),re.M)
    ax = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
                    last["Probe.lean"][1],re.M)
    need(len(ax)==len(set(probed))==1162 and [k for k,_ in ax]==probed, "probes")
    need(dict(ax)==json.loads(rec["axioms.json"]) and official<=set(probed), "probe results")
    rows = re.findall(r"^AUDIT_MODULE (\S+) (\d+) (\d+) #?\[([^\]]*)\]$",last["Inspection.lean"][1],re.M)
    counts = {k:[int(n),int(t),a] for k,n,t,a in rows}
    need(len(rows)==283 and counts.keys()==modules_seen.keys() and
         counts==json.loads(rec["environment.json"]), "environment")
    for a in [a for _,a in ax]+[a for *_,a in rows]:
        need({x.strip() for x in a.split(",") if x.strip()}<=AXIOMS,"axiom set")
    need([sum(q[i] for q in counts.values()) for i in (0,1)]==[2549,1829], "declaration counts")
    return dict(modules=len(checked),batches=batches,probes=len(ax),declarations=2549,
                theorems=1829,examples=len(CHECKS),discarded_attempts=len(fail))


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo",type=Path,default=HERE.parent.parent)
    print(verify(reader(),ap.parse_args().repo))
