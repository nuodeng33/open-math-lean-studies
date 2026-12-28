"""Compare the joined imports with both parent kernel replays."""
import json
import importlib.util
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
spec = importlib.util.spec_from_file_location("proof_assembly", MONO / "SecondAssembly/assemble.py")
join = importlib.util.module_from_spec(spec)
spec.loader.exec_module(join)

PIN = "be443156d9dc29120b64bccf2af269861db7648c23cc90f0548a1f1e4d5c0623"
sha, need = join.sha, join.need


def inputs():
    index = (HERE / "Index.json").read_bytes()
    need(sha(index) == PIN, "unexpected index")
    meta = json.loads(index)
    info, = meta["packages"]
    receipt = (HERE / "Receipt.b64").read_bytes()
    summary = (HERE / "Accepted.json").read_bytes()
    need(info["files"] == {"Receipt.b64": sha(receipt), "Accepted.json": sha(summary)}, "files")
    data = join.sources()
    need(sha(join.canon(data[1])) == meta["tied"], "tied endpoint")
    plane = (MONO / "PlaneKernelReceipts/Receipt.b64").read_bytes()
    need(sha(plane) == meta["plane"], "plane graph")
    pr = join.stock.unpack(plane)
    join.pl.verify(data[2]["plane"], pr)
    return data, info, pr["products"], summary, join.stock.unpack(receipt)


def validate(data, info, plane, summary, record):
    need(record["run"] == str(info["run"]) and record["revision"] == info["revision"], "source revision")
    need(plane == record["tables"]["plane"], "parent product disagreement")
    need(len(plane.keys() & data[1]["products"].keys()) == 96, "shared parents")
    result = join.verify(data, record)
    result["sha256"] = info["files"]["Receipt.b64"]
    need(join.canon(result) == summary, "summary")
    need((result["modules"], result["imports"], result["replayed"]) == (4988, 3421, 1567), "scope")
    need((result["batches"], result["rebuilt"], len(result["goals"]), len(result["rows"])) ==
         (62, 29, 22, 9), "joint verification coverage")
    return result


if __name__ == "__main__":
    outcome = validate(*inputs())
    print("Verified 4988 modules including 1567 replays and 22 named conclusions")
