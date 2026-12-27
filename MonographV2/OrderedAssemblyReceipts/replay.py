"""Compare the joined imports with both parent kernel replays."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path.insert(0, str(MONO / "OrderedAssembly"))
import assemble as join

PIN = "75ada4a7e5b01b5bed9f301d7ebeb46ab483264078db10e735ca10f709b49079"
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
    need((result["modules"], result["imports"], result["replayed"]) == (3422, 3421, 1), "scope")
    return result


if __name__ == "__main__":
    outcome = validate(*inputs())
    print("Verified 3,422 modules, 96 shared inputs and the new filling obstruction")
