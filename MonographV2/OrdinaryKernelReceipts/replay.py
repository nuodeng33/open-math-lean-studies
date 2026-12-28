"""Recheck every module and declaration in the The restored fold in ordinary coordinates."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "OrdinaryKernel"))
import independent as physical

sha, canon, need = physical.sha, physical.canon, physical.need
INDEX = "83886b9e3c956179b9b2dae5f61adf2210a5fb1d213e8ea21cd97c3835b9d59b"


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
    seen = []
    for part in physical.STAGES:
        rec, _ = parts[part]
        need(rec["products"] == files and rec["identity"] == identity, "inconsistent proof objects")
        for _, _, names in physical.batches(order, part):
            seen.extend(names)
    need(sorted(seen) == sorted(data[3]) and len(seen) == 409, "overlap or omission")
    return files


def validate(data, parts):
    reports = [check_part(data, name, parts[name]) for name in physical.STAGES]
    files = coverage(data, parts)
    totals = {n: sum(r[n] for r in reports) for n in ("modules", "declarations", "theorems", "batches")}
    need(totals["modules"] == len(files) and totals["batches"] == 24, "kernel totals")
    goals = sorted(n for r in reports for n in r["goals"])
    need(goals == sorted(physical.selected(data[3])) and len(goals) == 14, "endpoint coverage")
    need(sorted(n for r in reports for n in r["rows"]) == sorted(files), "declaration coverage")
    return files, totals


if __name__ == "__main__":
    files, totals = validate(physical.inputs(), read())
    print("The restored fold in ordinary coordinates", totals)
