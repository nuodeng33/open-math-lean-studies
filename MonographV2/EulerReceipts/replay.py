"""Recheck every module and declaration in the relative Euler calculation."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "EulerExtension"))
import euler

sha, canon, need = euler.sha, euler.canon, euler.need
INDEX = "c57a89bcdba45d4012280b34bc5763a026e9954af2fd8ae432e120dddff6e07f"
PRODUCTS = "3b2715ce843018c07221c224e8f1992ce054fbe9bd10dd822bffe3e605f3e6fe"


def read():
    b = (HERE / "Index.json").read_bytes()
    need(sha(b) == INDEX, "checker index")
    entries = json.loads(b)["packages"]
    need([item["part"] for item in entries] == list(euler.STAGES), "part list")
    result = {}
    for item in entries:
        part = item["part"]
        need(set(item["files"]) == {"Accepted.json", "Kernel.json", "Receipt.b64"}, "expected files")
        folder = HERE / part
        blobs = {name: (folder / name).read_bytes() for name in item["files"]}
        need({k: sha(v) for k, v in blobs.items()} == item["files"], "pinned records")
        result[part] = (euler.stock.unpack(blobs["Receipt.b64"]), blobs)
    return result


def check_part(data, part, contents):
    report, blobs = contents
    need(sha(canon(report["products"])) == PRODUCTS, "Euler proof objects")
    summary = euler.verify(data, part, report)
    need(canon(report["kernel"]) == blobs["Kernel.json"], "checker logs")
    summary.update(sha256=sha(blobs["Receipt.b64"]))
    need(canon(summary) == blobs["Accepted.json"], "summary")
    return summary


def coverage(data, parts):
    files = parts["Euler"][0]["products"]
    order, identity = euler.fingerprint(data, files)
    need(sha(canon(files)) == PRODUCTS, "Euler proof objects")
    seen = []
    for part in euler.STAGES:
        rec, _ = parts[part]
        need(rec["products"] == files and rec["identity"] == identity, "inconsistent proof objects")
        need(rec["endpoint"]["text"] == parts["Euler"][0]["endpoint"]["text"], "different audit")
        for _, _, names in euler.batches(order, part):
            seen.extend(names)
    need(sorted(seen) == sorted(set(data[3]) - euler.original_objects().keys()) and len(seen) == 12, "overlap or omission")
    return files


def validate(data, parts):
    reports = [check_part(data, name, parts[name]) for name in euler.STAGES]
    files = coverage(data, parts)
    totals = {n: sum(r[n] for r in reports) for n in ("modules", "declarations", "theorems", "batches")}
    need(totals == dict(modules=12, declarations=160, theorems=106, batches=1), "kernel totals")
    return files, totals


if __name__ == "__main__":
    files, totals = validate(euler.inputs(), read())
    print("Additional Euler modules", totals)
