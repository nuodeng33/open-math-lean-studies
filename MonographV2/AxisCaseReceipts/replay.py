"""Check the signed degree-56 certificates and their common chart."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "AxisCases"))
import boxes

sha, canon, need = boxes.sha, boxes.canon, boxes.need
INDEX = "6f261b52f6069c982d1b993873e409cde94bb8b390deb9e836adb1323cc41eca"


def read():
    b = (HERE / "Index.json").read_bytes()
    need(sha(b) == INDEX, "checker index")
    entries = json.loads(b)["packages"]
    need([item["part"] for item in entries] == list(boxes.PARTS), "part list")
    result = {}
    for item in entries:
        part = item["part"]
        need(set(item["files"]) == {"Accepted.json", "Kernel.json", "Receipt.b64"}, "expected files")
        folder = HERE / part
        blobs = {name: (folder / name).read_bytes() for name in item["files"]}
        need({k: sha(v) for k, v in blobs.items()} == item["files"], "pinned records")
        result[part] = (boxes.stock.unpack(blobs["Receipt.b64"]), blobs)
    return result


def check_part(data, part, contents):
    report, blobs = contents
    summary = boxes.verify(data, part, report)
    need(canon(report["kernel"]) == blobs["Kernel.json"], "checker logs")
    summary.update(sha256=sha(blobs["Receipt.b64"]))
    need(canon(summary) == blobs["Accepted.json"], "summary")
    return summary


def coverage(data, parts):
    files, axes, checked = {}, [], []
    for part in boxes.PARTS:
        packet, _ = parts[part]
        base, names = boxes.selection(data, part)
        need(set(packet["products"]) == set(base + names), "part inventory")
        for n, value in packet["products"].items():
            need(files.setdefault(n, value) == value, "shared import mismatch " + n)
        axes.extend(names)
        for _, targets in boxes.replay_groups(data, part):
            checked.extend(targets)
    need(sorted(axes) == data[5] and len(axes) == 74, "all signed cases")
    need(sorted(checked) == sorted(data[1]) and len(files) == 149, "all dependency replays")
    return files


def validate(data, parts):
    rows = [check_part(data, k, parts[k]) for k in boxes.PARTS]
    files = coverage(data, parts)
    total = {}
    for row in rows:
        for n, counts in row["rows"].items():
            need(total.setdefault(n, counts) == counts, "declaration count mismatch " + n)
    need(set(total) == {boxes.CORE, *data[5]}, "declaration coverage")
    return files, dict(cases=sum(t["boxes"] for t in rows), batches=sum(t["batches"] for t in rows),
                       modules=len(files), declarations=sum(t[0] for t in total.values()),
                       theorems=sum(t[1] for t in total.values()))


if __name__ == "__main__":
    files, totals = validate(boxes.inputs(), read())
    print("Signed degree-56 certificates", totals)
