"""Alter one datum at a time in memory and require rejection."""
import argparse
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import replay as r


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("accepted modified data in " + fn.__name__)


def main(repo, archive=None):
    path = archive or repo / "Monograph/ABC/ReviewB/bases.json.xz"
    r.inspect(repo, path)
    old = r.loads(r.pinned(r.HERE / "Evidence/HistoricalSystems.json", r.HISTORICAL))
    archive_data = path.read_bytes()
    data = r.read_archive(archive_data)
    src = r.sources()
    rows, encoded = r.equations(src, data, old)

    reject(r.loads, '{"x":1,"x":2}')
    reject(r.read_archive, archive_data[:-1]+b"0")
    reject(r.source_path, "BReflection.TransferCerts../Batch01", {"bucket": "Batches"})
    reject(r.pinned, r.HERE / "Evidence/Sources.json", "1"*64)
    reject(r.decode, (1 << 64)+1, 1, 31, 2)
    reject(r.decode, (32 << 14)+1, 1, 31, 2)
    reject(r.decode, 31, 1, 31, 2)
    reject(r.decode, 1, 1, 31, 0)

    count = 8
    def change(name, old_text, new_text):
        before = src[name]
        after = before.replace(old_text, new_text, 1)
        r.require(before != after, "missing test input "+old_text)
        return {**src, name: after}

    batch = rows[16]["module"]
    prefix = rows[16]["key"]
    directed = rows[187]["key"]
    examples = [
        change(batch, prefix+"_orig : List ℕ := [0x100000a,", prefix+"_orig : List ℕ := [0x1000009,"),
        change(batch, prefix+"_cert : checkSystemDAG 31 3 7", prefix+"_cert : checkSystemDAG 31 3 1"),
        change(batch, prefix+"_cert : checkSystemDAG 31", prefix+"_cert : checkSystemDAG 29"),
        change(batch, prefix+"_unit_ideal :", prefix+"_unit_ideals :"),
        change(batch, "theorem "+prefix+"_unit_ideal : (1", "theorem "+prefix+"_unit_ideal : (0"),
        change(batch, "def "+directed+"_targets", "def "+directed+"_other"),
        change(batch, "([(1073741824, 1)],", "([(1073741825, 1)],"),
    ]
    for values in examples:
        reject(r.equations, values, data, old)
        count += 1
    altered = [*data]
    row = list(data[16])
    row[2] = row[2].replace("t,c,r","t,r,c")
    altered[16] = row
    reject(r.equations, src, altered, old)
    count += 1

    links = r.referrals(src, rows, encoded)
    target = next(row for row in links if row["id"] == 120)
    caller, mapping = target["consumer"], target["mapping"]
    mutations = [
        change(caller, "import BReflection.TransferCerts.Batch01", "import BReflection.TransferCerts.Batch02"),
        change(caller, "uFuel:=19", "uFuel:=18"),
        change(caller, "chartVal x ∘ slot_a120", "chartVal x ∘ slot_a121"),
        change(caller, "exact "+target["target"], "exact "+target["target"].replace("120", "121")),
        change(mapping, "orig_a120 : List ℕ := [0x8000b", "orig_a120 : List ℕ := [0x8000a"),
        change(mapping, "theorem kills_a120", "theorem kills_a121"),
        change(caller, "have hraw := kills_a120 x", "have hraw := kills_a121 x"),
    ]
    for values in mutations:
        reject(r.referrals, values, rows, encoded)
        count += 1
    print(f"All {count} negative tests passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=r.HERE.parent.parent)
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    main(args.repo.resolve(), args.archive)
