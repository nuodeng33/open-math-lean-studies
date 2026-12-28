"""Recheck every module and declaration in the fixed lower coefficient argument."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "FixedLines"))
import fixed_lines as lines

sha, canon, need = lines.sha, lines.canon, lines.need
INDEX = "dcf4cd8152c2fa38277b80419283a75b3160b76118e4481ea367cf1c5dd2da3e"
PRODUCTS = "7cbdd8e558c29b7ba1d7ec8d796fd227b56121a6293c49b0089ea525a050635a"


def read():
    b = (HERE / "Index.json").read_bytes()
    need(sha(b) == INDEX, "checker index")
    entries = json.loads(b)["packages"]
    need([item["part"] for item in entries] == list(lines.STAGES), "part list")
    result = {}
    for item in entries:
        part = item["part"]
        need(set(item["files"]) == {"Accepted.json", "Kernel.json", "Receipt.b64"}, "expected files")
        folder = HERE / part
        blobs = {name: (folder / name).read_bytes() for name in item["files"]}
        need({k: sha(v) for k, v in blobs.items()} == item["files"], "pinned records")
        result[part] = (lines.stock.unpack(blobs["Receipt.b64"]), blobs)
    return result


def check_part(data, part, contents):
    report, blobs = contents
    need(sha(canon(report["products"])) == PRODUCTS, "proof objects")
    summary = lines.verify(data, part, report)
    need(canon(report["kernel"]) == blobs["Kernel.json"], "checker logs")
    summary.update(sha256=sha(blobs["Receipt.b64"]))
    need(canon(summary) == blobs["Accepted.json"], "summary")
    return summary


def coverage(data, parts):
    files = parts["Lines"][0]["products"]
    need(sha(canon(files)) == PRODUCTS, "proof objects")
    order, _ = lines.fingerprint(data, files)
    seen = [n for _, _, names in lines.batches(order, "Lines") for n in names]
    need(len(seen) == 382 and sorted(seen + list(lines.common()[1])) == sorted(data[3]),
         "complete line argument")
    return files


def validate(data, parts):
    reports = [check_part(data, name, parts[name]) for name in lines.STAGES]
    files = coverage(data, parts)
    totals = {n: sum(r[n] for r in reports) for n in ("modules", "declarations", "theorems", "batches")}
    need(totals == dict(modules=382, batches=14, declarations=7488, theorems=5410), "kernel totals")
    return files, totals


if __name__ == "__main__":
    files, totals = validate(lines.inputs(), read())
    print("Additional modules for both signs", totals)
