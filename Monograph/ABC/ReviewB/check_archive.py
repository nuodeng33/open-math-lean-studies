"""Offline verification of the frozen 335 ordered B inputs and solver outputs.

Python 3.10+ standard library. No generator, solver, or library is imported.
By default nothing is written. --extract requires a new directory and saves
the inputs, shared full bases, and both mode receipts without time stamps.
--compare compares the regenerated .in files byte for byte against the archive.
This is an audit of the evidence and its provenance, not a test of membership
in the original ideals.
"""

import argparse
from collections import Counter
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re


ARCHIVE = "cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425"
SUMMARY = "578613486232d28229ed209f1739383dbfcaa96009ef5f01277edc5af233822d"
MSOLVE = "d4ac03756d92fb45b446ae78aad48079a9e46739e6c7a85060398eda8e58d249"
GROUPS = {
    "reflection_free_ninth":
        (50, "e6dd5958404cb46917433167108c19f9be662cf13dcf18b8d75942049c42dd2d"),
    "reflection_free_tenth_g":
        (26, "5b41b01b006ef7104b651842af94096f602a01346c6c2b05b35099eec36da180"),
    "reflection_tenth_complete":
        (142, "c34265494a198cb882ff3bf7127fb78aee3d2504a04f905f8c6fa6376cd1db6f"),
    "reflection_balanced_complete":
        (101, "9e5850a21ac504c6687c3d1d97f66ce14c8d27a7bc761c4b71ad216b3e453e81"),
    "reflection_octic_rank":
        (16, "91df9fc2eed36f55f1472d16d830daeb4c5d6670a098bde06bb9fe25a09e99ca"),
}


def require(value, text):
    if not value:
        raise ValueError(text)


def digest(text):
    return sha256(text.encode("ascii")).hexdigest()


def validate(record):
    group, name, source, result, modes = record
    require(group in GROUPS and re.fullmatch(r"[a-z0-9_]+", name), "unsafe name")
    desc = group + "/" + name
    order, field = source.splitlines()[:2]
    require(field == ("10007" if group == "reflection_octic_rank" else "31"), desc + " characteristic")
    expected, n, threads, table = "1", 1, 1, 15
    if group == "reflection_tenth_complete" and name == "affine":
        expected, n, threads, table = "bwgr", 20, 3, 16
    if group == "reflection_balanced_complete" and name == "main":
        threads, table = 4, 16
    if group == "reflection_octic_rank":
        table = 14
        if re.fullmatch(r"[pq]sq[012]", name):
            expected, n = "afsnm", (15, 8, 8)[int(name[-1])]
    require(result.startswith("#Reduced Groebner basis data\n"), desc + " full basis")
    for label, value in (("field characteristic", field), ("variable order", order),
                         ("monomial order", "graded reverse lexicographical")):
        lines = re.findall(r"^#" + label + r":[ \t]*(.+)$", result, re.MULTILINE)
        require(len(lines) == 1 and lines[0].replace(", ", ",") == value, desc + " " + label)
    require(re.search(r"^#length of basis:\s+" + str(n) + r" elements?(?: sorted by increasing leading monomials)?$", result, re.MULTILINE),
            desc + " reported length")
    body = "".join(line.strip() for line in result.splitlines() if not line.startswith("#"))
    require(body.startswith("[") and body.endswith("]:"), desc + " output format")
    rows = sorted(body[1:-2].replace(" ", "").split(","))
    require(len(rows) == len(set(rows)) == n, desc + " row count")
    if expected == "1":
        require(rows == ["1"], desc + " unit ideal")
    else:
        require(all("1*" + x + "^1" in rows for x in expected), desc + " pure equations")
    require(len(modes) == 2, desc + " mode count")
    for i, mode in enumerate(modes, 1):
        command = ["-t", str(threads), "-s", str(table), "-l", str(i), "-v", "0", "-g", "2"]
        require(mode == {"binary": MSOLVE, "input": digest(source), "output": digest(result),
                         "size": n, "required": expected, "options": command}, desc + " run receipt")
    return [group, name, digest(source), expected, n, digest("\n".join(rows))]


def check(archive, compare=None):
    payload = archive.read_bytes()
    require(sha256(payload).hexdigest() == ARCHIVE, "compressed file digest")
    records = json.loads(lzma.decompress(payload))
    report = [validate(r) for r in records]
    keys = {(r[0], r[1]) for r in records}
    require(len(records) == len(keys) == 335, "system count")
    require(Counter(r[3] for r in report) == {"1": 328, "afsnm": 6, "bwgr": 1}, "conclusion counts")
    for group, expected in GROUPS.items():
        batch = sorted((r[1], r[2]) for r in records if r[0] == group)
        require((len(batch), digest("".join(name + "\0" + src for name, src in batch))) == expected,
                group + " frozen inputs")
        print(group, *expected)
    summary = json.dumps(sorted(report), separators=(",", ":"))
    require(digest(summary) == SUMMARY, "results summary digest")
    if compare is not None:
        require({(f.parent.name, f.stem) for f in compare.glob("*/*.in")} == keys,
                "regenerated input names")
        for group, name, src, _, _ in records:
            require((compare/group/(name + ".in")).read_bytes() == src.encode("ascii"), group + "/" + name)
        print("Regenerated inputs match all 335 archived inputs byte for byte.")
    print("335 full bases, 670 receipts, 328 units and 7 direction systems.", SUMMARY)
    return records, summary


def unpack(dest, records, summary):
    dest.mkdir(parents=True, exist_ok=False)
    for group in GROUPS:
        for folder in ("rows", "bases"):
            (dest/folder/group).mkdir(parents=True)
    for group, name, src, basis, modes in records:
        (dest/"rows"/group/(name + ".in")).write_bytes(src.encode("ascii"))
        (dest/"bases"/group/(name + ".out")).write_bytes(basis.encode("ascii"))
        receipts = json.dumps(modes, indent=2, sort_keys=True) + "\n"
        (dest/"bases"/group/(name + ".json")).write_bytes(receipts.encode("ascii"))
    (dest/"results.json").write_bytes(summary.encode("ascii"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=Path(__file__).with_name("bases.json.xz"))
    parser.add_argument("--compare", type=Path)
    parser.add_argument("--extract", type=Path)
    args = parser.parse_args()
    data, summary = check(args.archive, args.compare)
    if args.extract:
        unpack(args.extract, data, summary)
