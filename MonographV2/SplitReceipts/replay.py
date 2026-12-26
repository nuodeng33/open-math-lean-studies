"""Check the saved strict builds, declaration logs and independent replays."""
from pathlib import Path
from hashlib import sha256
import argparse
import importlib.util
import json
import re

HERE = Path(__file__).resolve().parent
PROGRAM = "117e2df7f28015e98d40ba4fe0bda0fef5c53b8e2328079bee7f953f5f550431"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def load_driver(repo):
    q = repo/"MonographV2/SplitJobs/replay.py"
    require(sha256(q.read_bytes().replace(b"\r\n",b"\n")).hexdigest()==PROGRAM, "partition verifier")
    spec = importlib.util.spec_from_file_location("split_run",q)
    d = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(d)
    return d


def material(row, report, runner):
    for key,body in report["logs"].items():
        require(Path(key).name==key, "log name")
        yield Path("Logs",key+".txt"),body.encode()
    for tag, _, buf in runner.audits(row,report["order"],report["goals"]):
        yield Path("Audits",tag+".lean"),buf
    yield Path("Receipt.json"),(json.dumps(report, ensure_ascii=False, indent=2,sort_keys=True)+"\n").encode()


def verify(repo, tag, raw, checksum, dest=None):
    require(re.fullmatch(r"\d{3}", tag), "system label")
    d = load_driver(repo)
    require(d.digest(raw)==checksum, "packet hash")
    j,plan,case,files = d.load(repo,tag)
    rec = j.unpack(raw)
    t,h = d.verify(j,tag,plan,case,files,rec)
    require(rec["goals"]==list(case["goals"].values()), "all targets required")
    if dest is not None:
        dest.mkdir(parents=True, exist_ok=False)
        for name,buf in material(j,rec,d):
            f = dest/name
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_bytes(buf)
    summary = dict(receipt=checksum, plan=j.PIN, inputs=case["row_sha256"],
                   original_modules=len(files), modules=len(rec["order"]),
                   declarations=t, theorems=h, claims=rec["goals"], axioms=rec["axioms"],
                   batches=len(list(d.groups(rec["order"],d.KERNEL_BATCH))))
    return summary,rec


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path,default=HERE.parent.parent)
    ap.add_argument("--extract",type=Path,help="write the original logs, probes and JSON to a new directory")
    opts = ap.parse_args()
    index = json.loads((HERE/"Index.json").read_bytes())
    require(index["driver"]==PROGRAM and index["jobs"], "index identity")
    packets = HERE/"Evidence"
    require(sorted(p.name for p in packets.iterdir())==sorted(k+".b64" for k in index["jobs"]), "packet inventory")
    if opts.extract:
        opts.extract.mkdir(parents=True,exist_ok=False)
    for tag,r in sorted(index["jobs"].items()):
        require(re.fullmatch(r"\d{3}",tag), "case id")
        buf = (packets/(tag+".b64")).read_bytes().strip()
        result,_ = verify(opts.repo,tag,buf,r["receipt"],opts.extract/tag if opts.extract else None)
        require(result==r,tag+" index")
        print("VERIFIED",tag,result["original_modules"],"original sources,",result["modules"],"modules,",
              result["declarations"],"declarations,",result["claims"])


if __name__=="__main__":
    main()
