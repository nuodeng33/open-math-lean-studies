#!/usr/bin/env python3
"""Match the eight frozen declarations, with an optional upstream checkout."""
from pathlib import Path
import argparse
import hashlib
import json

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "Lean" / "PolygonXC"


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="Root of the pinned Formal Conjectures tree")
    args = parser.parse_args()
    data = json.loads((HERE / "target.json").read_bytes())
    count = 0
    for f in data["files"]:
        if args.upstream:
            content = (args.upstream / f["path"]).read_bytes().replace(b"\r\n", b"\n")
            require(hashlib.sha256(content).hexdigest() == f["sha256"], "Unexpected file " + f["path"])
            lines = content.decode().splitlines()
        for span in f["sections"]:
            dest = SOURCE / span["destination"]
            text = dest.read_text(encoding="utf-8")
            a, b = span["first"], span["last"]
            excerpt = span["excerpt"]
            if args.upstream:
                require(excerpt == "\n".join(lines[a-1:b]), f"Mismatch at {f['path']} {a}-{b}")
            key = "\n" + excerpt + "\n"
            require(text.count(key) == 1, f"Expected an exact, unique match in {dest.name}")
            start = text[:text.index(key)].count("\n") + 2
            print(f"{f['path']} {a}-{b} = {dest.name} {start}-{start+b-a}")
            count += 1
    require(count == 8, "Wrong number of declaration regions")
    print("Matched 8 regions at", data["revision"])


if __name__ == "__main__":
    main()
