"""Check the replay of the 756 completed first-pencil inputs and all shared products."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "FirstKernel"))
import first

sha, canon, need = first.sha, first.canon, first.need
INDEX = "0b333a08a5b1b9f508e67ecb8d858a5df2ead512ee20836866b70f34b7c236a3"


def read():
    b = (HERE / "Index.json").read_bytes()
    need(sha(b) == INDEX, "checker index")
    entries = json.loads(b)["packages"]
    need([item["part"] for item in entries] == list(first.PARTS), "part list")
    result = {}
    for item in entries:
        part = item["part"]
        need(set(item["files"]) == {"Accepted.json", "Kernel.json", "Receipt.b64"}, "expected files")
        folder = HERE / part
        blobs = {name: (folder / name).read_bytes() for name in item["files"]}
        need({k: sha(v) for k, v in blobs.items()} == item["files"], "pinned records")
        result[part] = (first.stock.unpack(blobs["Receipt.b64"]), blobs)
    return result


def check_part(data, part, contents):
    report, blobs = contents
    summary = first.verify(data, part, report)
    need(canon(report["kernel"]) == blobs["Kernel.json"], "checker logs")
    summary.update(sha256=sha(blobs["Receipt.b64"]))
    need(canon(summary) == blobs["Accepted.json"], "summary")
    return summary


def coverage(data, parts):
    files, reviewed = {}, {}
    for name in first.PARTS:
        report, _ = parts[name]
        need(set(report["files"]) == set(data[7][name]), "part inventory")
        for n, output in report["files"].items():
            need(files.setdefault(n, output) == output, "overlap " + n)
        for n in data[6][name]:
            need(n not in reviewed, "duplicate target")
            reviewed[n] = files[n]
    need(set(files) == set(data[5]) and len(reviewed) == 756, "combined first-pencil coverage")
    return reviewed


def validate(data, parts):
    records = [check_part(data, n, parts[n]) for n in first.PARTS]
    return coverage(data, parts), sum(s["batches"] for s in records)


if __name__ == "__main__":
    files, batches = validate(first.inputs(), read())
    print("Completed first-pencil inputs", len(files), "modules", batches, "checker batches")
