"""Recheck Chapter 5 construction and printed-map packets on the source checkout."""
from hashlib import sha256
from pathlib import Path
import argparse
import base64
import collections
import importlib.util
import json
import re
import subprocess
import sys
import zlib

ROOT = Path(__file__).resolve().parent
PACKETS = {
    "wiring": ("Transfer",226,124),
    "limits": ("Transfer",756,126),
    "table": ("PrintedTable",302,198),
}
DRIVERS = {
    "Transfer": "a97beb3442e3f38fc300b539835fcf398df9db2aa1a591b1c515def0629db7d7",
    "PrintedTable": "c109e686df56b6b17a609cc9f3cae4d15fcc9eeff1ef9c85502306fcd7397814"
}
PRINTED = {
    "1": "233bbd8cb3db9dec7cba5f9e25fd73ce2ce8de36f6cdfdfb507cd14cdfe5aac3",
    "6": "11809b6f2faee81ab64db30595c5bc80b1954fc37b0aac35636e89acd7702103"
}


def check(cond, why):
    if not cond:
        raise ValueError(why)


def digest(b):
    return sha256(b).hexdigest()


def canonical(x):
    return (json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode()


def supporting_records(chapter):
    old = chapter/"PrintedJ"
    subprocess.run([sys.executable, "-B", str(old/"verify_closure.py")], cwd=old, check=True)
    earlier = {}
    for tag, target in PRINTED.items():
        raw = (old/"Receipts"/("R"+tag+".b64")).read_bytes()
        saved = json.loads(zlib.decompress(base64.b64decode(raw)))
        item = saved["receipt"]
        check(digest(canonical(item))==target and item["case"]==tag, "printed source")
        earlier[target] = item
    return earlier


def confirm_cache(report, previous):
    for n, origin in report["cache"].items():
        check(origin in previous, n+" unknown supporting run")
        record = previous[origin]
        check(report["objects"][n]==record["objects"][n],n+" earlier object fingerprint")
        log = n+".strict.log"
        check(report["logs"][log]==record["logs"][log],n+" earlier elaboration log")


def same_run(first, second):
    check(first["tag"]=="wiring" and second["tag"]=="limits","case order")
    check(first["plan"]==second["plan"] and first["driver"]==second["driver"],"plan changed")
    for m,item in first["objects"].items():
        check(second["objects"].get(m)==item,m+" changed program object")
        check(first["coverage"][m]==second["coverage"][m],m+" changed replay method")
        for suffix in (".strict.log",".kernel.log"):
            log = m+suffix
            check(first["logs"].get(log)==second["logs"].get(log),log+" changed between stages")


def driver(chapter, name):
    f = chapter/name/"jobs.py"
    check(digest(f.read_bytes())==DRIVERS[name],name+" script")
    spec = importlib.util.spec_from_file_location("stored_build",f)
    j = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(j)
    return j


def read_packet(chapter, tag, raw, previous, dest=None):
    name, nmodules, nactive = PACKETS[tag]
    j = driver(chapter,name)
    job = j.Source(j.inputs(),tag)
    job.check()
    check((len(job.modules),len(job.active))==(nmodules,nactive),tag+" expected closure")
    j.archives(job,chapter)
    decoder = zlib.decompressobj()
    body = decoder.decompress(base64.b64decode(raw,validate=True),64<<20)
    check(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,"compressed payload")
    content = j.parse(body)
    check(set(content)=={"receipt","logs"},"payload members")
    r = content["receipt"]
    logs = {n:t.encode()for n,t in content["logs"].items()}
    if tag!="table":
        logs["Inspect.log"]+=job.limbs()
    j.verify(job,r,logs,False)
    check(set(r["modules"])==set(job.active),tag+" audit coverage")
    confirm_cache(r,previous)
    if dest:
        dest.mkdir(parents=True,exist_ok=False)
        (dest/"Inspect.lean").write_bytes(job.probe)
        (dest/"Receipt.json").write_bytes(canonical(r))
        for k,log in logs.items():
            check(re.fullmatch(r"[A-Za-z0-9_.'-]+\.log",k),k)
            (dest/k).write_bytes(log)
    summary = dict(packet=digest(raw),receipt=digest(canonical(r)),
        plan=r["plan"],driver=r["driver"],claims=r["claims"],logs=len(logs),modules=len(r["objects"]),
        cached=len(r["cache"]),coverage=dict(collections.Counter(r["coverage"].values())),
        active=len(r["modules"]),declarations=sum(v[0] for v in r["modules"].values()),
        theorems=sum(v[1]for v in r["modules"].values()))
    return summary,r


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--chapter",type=Path,default=ROOT.parent)
    p.add_argument("--extract",type=Path)
    args=p.parse_args()
    chapter=args.chapter.resolve()
    old=supporting_records(chapter)
    data=json.loads((ROOT/"Index.json").read_bytes())
    check(data and set(data)<=set(PACKETS),"case inventory")
    check(set(x.name for x in (ROOT/"Receipts").iterdir())=={k+".b64"for k in data},"receipt set")
    records={}
    if args.extract:
        args.extract.mkdir(parents=True,exist_ok=False)
    for k in PACKETS:
        if k not in data:
            continue
        buf=(ROOT/"Receipts"/(k+".b64")).read_bytes().strip()
        check(digest(buf)==data[k]["packet"],k+" transfer hash")
        entry,records[k]=read_packet(chapter,k,buf,old,args.extract/k if args.extract else None)
        check(entry==data[k],k+" index")
        print(k,"verified",entry["modules"],"total modules,",entry["active"],"audited here,",entry["claims"])
    if "limits" in records:
        check("wiring" in records,"missing construction")
        same_run(records["wiring"],records["limits"])


if __name__=="__main__":
    main()
