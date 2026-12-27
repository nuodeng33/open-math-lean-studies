"""Check all five Linux source replays and the agreement of their shared modules."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "EditionReplay"))
import original as build

PIN = "edc8b7983519047c16f1a740cd202e08ffd19824436badfad40bc3956153d101"
sha, canon, need = build.sha, build.cc.canon, build.need


def read():
    raw = (HERE / "Index.json").read_bytes()
    need(sha(raw) == PIN, "source replay index")
    return json.loads(raw)["packages"]


def load(item):
    folder = HERE / item["part"]
    pieces = {f: (folder / f).read_bytes() for f in item["files"]}
    need({n: sha(b) for n, b in pieces.items()} == item["files"], "artifact contents")
    return (build.stock.unpack(pieces["Receipt.b64"]), json.loads(pieces["Summary.json"]),
            pieces["Accepted.json"])


def validate(item, data, report, logs, accepted):
    k, sources, graph, order, _, identity, _, roots = data
    need(item["part"] == f"Chapter{k:02d}", "chapter number")
    outcome = build.verify(data, report)
    outcome.update(sha256=item["files"]["Receipt.b64"])
    need(canon(outcome) == accepted, "computed summary")
    need(logs["revision"] == item["revision"] and logs["environment"] == identity, "revision")
    need(logs["roots"] == roots and not logs["failed"] and not logs["blocked"], "successful build")
    need(logs["changed"] == sorted(sources), "fresh build of every module")
    hashes = {}
    for n in order:
        goal = dict(input=sha(sources[n]), environment=sha(canon(identity)),
                    imports={m: hashes[m] for m in graph[n]})
        hashes[n] = sha(canon([goal, report["products"][n]]))
    need(logs["results"] == hashes, "recursive record of inputs and products")
    return outcome


def main():
    shared = {}
    chapters, modules, batches = [], 0, 0
    for item in read():
        group = load(item)
        report = group[0]
        data = build.inputs(report["chapter"])
        answer = validate(item, data, *group)
        chapters.append(answer["chapter"])
        modules += answer["modules"]
        batches += answer["batches"]
        for n, h in report["sources"].items():
            entry = (h, report["products"][n])
            need(shared.setdefault(n, entry) == entry, n + " inconsistent shared module")
        print("Chapter", answer["chapter"], answer["modules"], "modules",
              answer["declarations"], "declarations", answer["theorems"], "theorems")
    need(chapters == [1, 2, 7, 8, 9] and (modules, batches, len(shared)) == (1249, 35, 1112),
         "joint coverage")
    print("Verified 1,249 builds, 1,112 distinct modules and 35 full batches of kernel replay")


if __name__ == "__main__":
    main()
