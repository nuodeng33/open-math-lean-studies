"""Verify returned finite-field receipts against the original candidate files."""
from hashlib import sha256
from pathlib import Path
import argparse
import importlib.util
import json
import re

HERE = Path(__file__).resolve().parent
SCRIPT = "ce970b1a9313558e12368c77fee9b910d089c64472b5a052ab3ab3eadcd2c614"
PLAN = "ebf53fd8258d123b240fe31da3a3844ff1e9ffd9fdbb3d8960aee0f0510b4b6c"


def require(flag, why):
    if not flag:
        raise ValueError(why)


def driver(folder):
    f = folder/"jobs.py"
    require(sha256(f.read_bytes().replace(b"\r\n", b"\n")).hexdigest()==SCRIPT, "driver identity")
    spec = importlib.util.spec_from_file_location("finite_jobs", f)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    require(m.PIN==PLAN, "plan identity")
    return m


def verify(repo, packet, tag, jobs):
    plan, case, files = jobs.inputs(repo, tag)
    buf = (packet/"Receipt.txt").read_bytes().strip()
    require(re.fullmatch(b"[A-Za-z0-9+/]+=*",buf), "base64 receipt")
    sign = (packet/"SHA256.txt").read_text().strip()
    require(jobs.digest(buf)==sign, "transfer digest")
    rec = jobs.unpack(buf)
    counts = jobs.verify(rec,tag,plan,case,files)
    require(rec==jobs.loads(packet/"Receipt.json"), "decoded record")
    require(jobs.normalized(packet/"Inspect.lean")==jobs.inspection(files,case["goals"]["1"]), "audit code")
    folder = packet/"Logs"
    require({p.name for p in folder.iterdir()}=={k+".txt" for k in rec["logs"]}, "transcript inventory")
    for k, text in rec["logs"].items():
        require(jobs.normalized(folder/(k+".txt"))==text.encode(), k)
    for m,name in enumerate(rec["order"]):
        item=rec["objects"][name]
        require(item["source"]==plan["sources"][name]["compiled"],name+" source")
        require(all(d in rec["order"][:m] for d in item["imports"]),name+" topological order")
    require(set(rec["seconds"])==set(rec["logs"]) and all(type(t) in {int,float} and 0<=t<10**7 for t in rec["seconds"].values()),"timings")
    require(rec["goal"]==case["goals"]["1"],"goal")
    return dict(receipt=sign,inputs=case["row_sha256"],modules=len(files),declarations=counts[0],
                theorems=counts[1],claim=rec["goal"],axioms=rec["axioms"])


def main(repo):
    jobs=driver(repo/"MonographV2/FiniteJobs")
    data=jobs.loads(HERE/"Index.json")
    require(data["driver"]==SCRIPT and data["plan"]==PLAN and data["jobs"],"index")
    folder=HERE/"Evidence"
    require({p.name for p in folder.iterdir()}==set(data["jobs"]), "evidence inventory")
    for tag, row in data["jobs"].items():
        require(tag in jobs.CASES and verify(repo,folder/tag,tag,jobs)==row,tag)
        print("VERIFIED",tag,row["modules"],"modules",row["declarations"],"declarations",row["claim"])


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo",type=Path,default=HERE.parent.parent)
    main(parser.parse_args().repo.resolve())
