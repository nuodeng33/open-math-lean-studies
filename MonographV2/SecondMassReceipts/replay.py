"""Verify the original second pencil and its finite, axial and joint inputs."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "MassApplication"))
import apply as mass

pk, sha, canon, need = mass.pk, mass.sha, mass.canon, mass.need
INDEX = "f271cea80119c4e8d7cc2a65b57cbd74c6fd7a2924025f971e2b8065fa01330a"
PARTS = ("finite", "axis", "second", "application")


def read():
    b = (HERE / "Index.json").read_bytes()
    need(sha(b) == INDEX, "index digest")
    packages = json.loads(b)["packages"]
    need([x["part"] for x in packages] == list(PARTS), "part list")
    pieces = {}
    for item in packages:
        p = item["part"]
        names = ({"Receipt.b64", "Report.json"} if p == "application" else
                 {"Receipt.b64", "Accepted.json", "Kernels.json"})
        need(set(item["files"]) == names, "package contents")
        folder = HERE / p
        blobs = {n: (folder / n).read_bytes() for n in names}
        need({n: sha(v) for n, v in blobs.items()} == item["files"], "receipt contents")
        pieces[p] = (mass.stock.unpack(blobs["Receipt.b64"]), blobs)
    return pieces


def selected(data, p):
    names = sorted(data[6][p])
    return p, data[0], {n: data[1][n] for n in names}, {n: data[2][n] for n in names}, data[4], data[3]


def parent(data, p, item):
    record, blobs = item
    done = pk.verify(selected(data, p), record)
    raw = blobs["Receipt.b64"]
    done.update(bytes=len(raw), sha256=sha(raw))
    need(canon(done) == blobs["Accepted.json"], "parent acceptance")
    need(canon(record["kernel"]) == blobs["Kernels.json"], "parent checker transcript")
    return done


def result(data, item):
    record, blobs = item
    done = mass.verify(data, record)
    done.update(receipt=sha(blobs["Receipt.b64"]))
    need(canon(done) == blobs["Report.json"], "joint acceptance")
    return done


def coverage(data, pieces):
    joint = pieces["application"][0]
    covered = set()
    for part in PARTS[:-1]:
        packet = pieces[part][0]
        need(set(packet["products"]) == data[-1][part], part + " coverage")
        for n, products in packet["products"].items():
            need(products == joint["table"][n], "different parent output " + n)
            covered.add(n)
    need(len(covered) == 1984, "independent imports")
    extra = [k for _, names in mass.extra_batches(data) for k in names]
    need(len(extra) == len(set(extra)) == 107 and covered.isdisjoint(extra), "new replay targets")
    need(covered.union(extra) == set(joint["table"]) | {mass.FINAL}, "kernel coverage")
    return {**joint["table"], mass.FINAL: joint["output"]}


def validate(data, pieces):
    parents = [parent(data, k, pieces[k]) for k in PARTS[:-1]]
    joint = result(data, pieces["application"])
    products = coverage(data, pieces)
    return products, sum(t["batches"] for t in [joint, *parents]), joint["conclusions"]


if __name__ == "__main__":
    products, batches, goals = validate(mass.inputs(), read())
    print("Second pencil", len(products), "modules", batches, "batches", sorted(goals))
