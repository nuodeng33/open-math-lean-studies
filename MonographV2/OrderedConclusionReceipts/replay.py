"""Compare the joined imports with both parent kernel replays."""
import json
import importlib.util
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
spec = importlib.util.spec_from_file_location("proof_assembly", MONO / "OrderedConclusion/assemble.py")
join = importlib.util.module_from_spec(spec)
spec.loader.exec_module(join)

PIN = "30a7b38df45b88390358a8c8e40685fa7e21e0657aa243836e750387aab841f1"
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
    need((result["modules"], result["imports"], result["replayed"]) == (5946, 5580, 366), "scope")
    need((result["batches"], result["rebuilt"], len(result["goals"]), len(result["rows"])) ==
         (15, 40, 45, 17), "joint verification coverage")
    return result


if __name__ == "__main__":
    outcome = validate(*inputs())
    print("Verified 5946 modules including 366 replays and 45 named conclusions")
