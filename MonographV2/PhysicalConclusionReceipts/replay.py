"""Recheck every module and declaration in the physical transition calculation."""
from pathlib import Path
import importlib.util
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "PhysicalConclusion"))
import finish as physical

parent = importlib.util.spec_from_file_location("physical_base_evidence",
    HERE.parent / "PhysicalKernelReceipts" / "replay.py")
earlier = importlib.util.module_from_spec(parent)
parent.loader.exec_module(earlier)

sha, canon, need = physical.sha, physical.canon, physical.need
INDEX = "6d3ccee78d003160918494b65e426f3198b7b73e6535b1039c8337601c6cf64b"


def read():
    b = (HERE / "Index.json").read_bytes()
    need(sha(b) == INDEX, "checker index")
    entries = json.loads(b)["packages"]
    need([item["part"] for item in entries] == list(physical.STAGES), "part list")
    result = {}
    for item in entries:
        part = item["part"]
        need(set(item["files"]) == {"Accepted.json", "Kernel.json", "Receipt.b64"}, "expected files")
        folder = HERE / part
        blobs = {name: (folder / name).read_bytes() for name in item["files"]}
        need({k: sha(v) for k, v in blobs.items()} == item["files"], "pinned records")
        result[part] = (physical.stock.unpack(blobs["Receipt.b64"]), blobs)
    return result


def check_part(data, part, contents):
    report, blobs = contents
    summary = physical.verify(data, part, report)
    need(canon(report["kernel"]) == blobs["Kernel.json"], "checker logs")
    summary.update(sha256=sha(blobs["Receipt.b64"]))
    need(canon(summary) == blobs["Accepted.json"], "summary")
    return summary


def coverage(data, parts):
    files = parts["One"][0]["products"]
    order, identity = physical.fingerprint(data, files)
    old = parts["One"][0]["products"].keys() - physical.ADDED
    need(old == physical.EARLIER and set(data[3]) == physical.EARLIER | physical.ADDED, "base")
    seen = []
    for part in physical.STAGES:
        rec, _ = parts[part]
        need(rec["products"] == files and rec["identity"] == identity, "inconsistent proof objects")
        for _, _, names in physical.batches(order, part):
            seen.extend(names)
    need(sorted(seen) == sorted(physical.ADDED) and len(seen) == 314, "overlap or omission")
    return files


def validate(data, parts):
    reports = [check_part(data, name, parts[name]) for name in physical.STAGES]
    files = coverage(data, parts)
    totals = {n: sum(r[n] for r in reports) for n in ("modules", "declarations", "theorems", "batches")}
    need(totals["modules"] == len(physical.ADDED) and totals["batches"] == 16, "kernel totals")
    goals = sorted(n for r in reports for n in r["goals"])
    need(goals == sorted(physical.selected(data[3])) and len(goals) == 400, "endpoint coverage")
    need(sorted(n for r in reports for n in r["rows"]) == sorted(physical.ADDED), "declaration coverage")
    return files, totals


def joined():
    old, first = earlier.validate(earlier.physical.inputs(), earlier.read())
    files, last = validate(physical.inputs(), read())
    need(set(old) == physical.EARLIER and all(files[n] == v for n, v in old.items()), "base proofs differ")
    totals = {k: first[k] + last[k] for k in first}
    need(totals["modules"] == len(files) == 1617, "combined inventory")
    return files, totals


if __name__ == "__main__":
    files, totals = joined()
    print("Ordinary coefficient theorem and companion calculations", totals)
