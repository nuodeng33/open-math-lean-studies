"""Recheck every module and declaration in the relative top group argument."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "SectionKernel"))
import top

sha, canon, need = top.sha, top.canon, top.need
INDEX = "c0dd42e609064aae9b9c2cc7d4887634e0b4ca3e640fcb5aa2f5915f1c4d6eeb"


def read():
    b = (HERE / "Index.json").read_bytes()
    need(sha(b) == INDEX, "checker index")
    entries = json.loads(b)["packages"]
    need([item["part"] for item in entries] == list(top.STAGES), "part list")
    result = {}
    for item in entries:
        part = item["part"]
        need(set(item["files"]) == {"Accepted.json", "Kernel.json", "Receipt.b64"}, "expected files")
        folder = HERE / part
        blobs = {name: (folder / name).read_bytes() for name in item["files"]}
        need({k: sha(v) for k, v in blobs.items()} == item["files"], "pinned records")
        result[part] = (top.stock.unpack(blobs["Receipt.b64"]), blobs)
    return result


def check_part(data, part, contents):
    report, blobs = contents
    summary = top.verify(data, part, report)
    need(canon(report["kernel"]) == blobs["Kernel.json"], "checker logs")
    summary.update(sha256=sha(blobs["Receipt.b64"]))
    need(canon(summary) == blobs["Accepted.json"], "summary")
    return summary


def coverage(data, parts):
    files = parts["One"][0]["products"]
    order, identity = top.fingerprint(data, files)
    seen = []
    for part in top.STAGES:
        rec, _ = parts[part]
        need(rec["products"] == files and rec["identity"] == identity, "inconsistent proof objects")
        need(rec["endpoint"]["text"] == parts["One"][0]["endpoint"]["text"], "different audit")
        for _, _, names in top.batches(order, part):
            seen.extend(names)
    need(sorted(seen) == sorted(data[3]) and len(seen) == 1079, "overlap or omission")
    return files


def validate(data, parts):
    reports = [check_part(data, name, parts[name]) for name in top.STAGES]
    files = coverage(data, parts)
    totals = {n: sum(r[n] for r in reports) for n in ("modules", "declarations", "theorems", "batches")}
    need(totals["modules"] == len(files) and totals["batches"] == 39, "kernel totals")
    return files, totals


if __name__ == "__main__":
    files, totals = validate(top.section.inputs(), read())
    print("Relative top group", totals)
