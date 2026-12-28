"""Recheck every module and declaration in the printed preparation and the real boundary."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "RollingKernel"))
import rolling

sha, canon, need = rolling.sha, rolling.canon, rolling.need
INDEX = "1e5bcf61a7d642b9c1830f89a825b7377ec7dfee66c37bd8eb0519b3aad00d18"


def read():
    b = (HERE / "Index.json").read_bytes()
    need(sha(b) == INDEX, "checker index")
    entries = json.loads(b)["packages"]
    need([item["part"] for item in entries] == list(rolling.STAGES), "part list")
    result = {}
    for item in entries:
        part = item["part"]
        need(set(item["files"]) == {"Accepted.json", "Kernel.json", "Receipt.b64"}, "expected files")
        folder = HERE / part
        blobs = {name: (folder / name).read_bytes() for name in item["files"]}
        need({k: sha(v) for k, v in blobs.items()} == item["files"], "pinned records")
        result[part] = (rolling.stock.unpack(blobs["Receipt.b64"]), blobs)
    return result


def check_part(data, part, contents):
    report, blobs = contents
    summary = rolling.verify(data, part, report)
    need(canon(report["kernel"]) == blobs["Kernel.json"], "checker logs")
    summary.update(sha256=sha(blobs["Receipt.b64"]))
    need(canon(summary) == blobs["Accepted.json"], "summary")
    return summary


def coverage(data, parts):
    files = parts["One"][0]["products"]
    order, identity = rolling.fingerprint(data, files)
    seen = []
    for part in rolling.STAGES:
        rec, _ = parts[part]
        need(rec["products"] == files and rec["identity"] == identity, "inconsistent proof objects")
        need(rec["endpoint"]["text"] == parts["One"][0]["endpoint"]["text"], "different audit")
        for _, _, names in rolling.batches(order, part):
            seen.extend(names)
    need(sorted(seen) == sorted(data[3]) and len(seen) == 691, "overlap or omission")
    return files


def validate(data, parts):
    reports = [check_part(data, name, parts[name]) for name in rolling.STAGES]
    files = coverage(data, parts)
    totals = {n: sum(r[n] for r in reports) for n in ("modules", "declarations", "theorems", "batches")}
    need(totals["modules"] == len(files) and totals["batches"] == 26, "kernel totals")
    return files, totals


if __name__ == "__main__":
    files, totals = validate(rolling.inputs(), read())
    print("Rolling preparation and the real boundary", totals)
