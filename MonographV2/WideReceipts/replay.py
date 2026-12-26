"""Verify returned finite-field receipts against the original candidate files."""
from hashlib import sha256
from pathlib import Path
import argparse
import importlib.util
import json
import re

HERE = Path(__file__).resolve().parent
PINS = {
 "WideJobs": ("c997c4b88d88b4838153c3c2c973b11881cf1a7f73f55b1981f15a88cbd7cdf1",
              "fa9bd8704c5908ad9b39ed478777a0f26d2e81881893a6efa24234016b00fad4"),
 "LargeJobs": ("9fdd5ef075cc3c4780422924d834da02e617a50e7ba96b71aa436623cbad2c73",
               "e0b9664cf1cb6fe41a2081143baa72e8011489faf81bfec25fdb117fa513322c")
}


def require(flag, why):
    if not flag:
        raise ValueError(why)


def driver(folder):
    SCRIPT, PLAN = PINS[folder.name]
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
    require(jobs.normalized(packet/"Inspect.lean")==jobs.inspection(files,list(case["goals"].values())), "audit code")
    folder = packet/"Logs"
    require({p.name for p in folder.iterdir()}=={k+".txt" for k in rec["logs"]}, "transcript inventory")
    for k, text in rec["logs"].items():
        require(jobs.normalized(folder/(k+".txt"))==text.encode(), k)
    for m,name in enumerate(rec["order"]):
        item=rec["objects"][name]
        require(item["source"]==plan["sources"][name]["compiled"],name+" source")
        require(all(d in rec["order"][:m] for d in item["imports"]),name+" topological order")
    require(set(rec["seconds"])==set(rec["logs"]) and all(type(t) in {int,float} and 0<=t<10**7 for t in rec["seconds"].values()),"timings")
    require(rec["goal"]==list(case["goals"].values()),"goal")
    return dict(receipt=sign,inputs=case["row_sha256"],modules=len(files),declarations=counts[0],
                theorems=counts[1],claims=rec["goal"],axioms=rec["axioms"])


def main(repo):
    data=json.loads((HERE/"Index.json").read_bytes())
    source=data["source"]
    require(source in PINS and HERE.name==source.replace("Jobs","Receipts"),"source packet")
    SCRIPT,PLAN=PINS[source]
    jobs=driver(repo/"MonographV2"/source)
    require(data["driver"]==SCRIPT and data["plan"]==PLAN and data["jobs"],"index")
    folder=HERE/"Evidence"
    require({p.name for p in folder.iterdir()}==set(data["jobs"]), "evidence inventory")
    for tag, row in data["jobs"].items():
        require(tag in jobs.CASES and verify(repo,folder/tag,tag,jobs)==row,tag)
        print("VERIFIED",tag,row["modules"],"modules",row["declarations"],"declarations",row["claims"])


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo",type=Path,default=HERE.parent.parent)
    main(parser.parse_args().repo.resolve())
