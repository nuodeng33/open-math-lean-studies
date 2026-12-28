"""Recompute the derivatives, inverse tables and integral minors for Section 10.5.2."""

from pathlib import Path
import hashlib
import json
import re

import exact
import middle
import higher

ORBIT = Path(__file__).resolve().parent.parent / "InputOrbits"


def generated():
    if not __debug__:
        raise RuntimeError("the reconstruction must run with assertions enabled")
    sources = {}
    for group in (
        middle.sources(20),
        middle.sources(32),
        higher.sources(34),
        higher.sources(56),
        exact.source_map(),
    ):
        if sources.keys() & group.keys():
            raise ValueError("duplicate generated module")
        sources.update(group)
    return sources


def check(files, expected, plan):
    if len(files) != 37 or set(files) != set(expected):
        raise ValueError("source inventory")
    for name, data in files.items():
        if not name.endswith(".lean") or not name[:-5].isidentifier():
            raise ValueError("module name")
        digest = hashlib.sha256(data).hexdigest()
        if expected[name] != data or plan.get(name[:-5]) != ["source", digest]:
            raise ValueError(name)
    return len(files)


def inputs():
    ms = json.loads((ORBIT / "Plan.json").read_bytes())["modules"]
    names = {
        n
        for n in ms
        if re.fullmatch(
            r"Orbit(?:History(?!Core)\w+|(?:Open|Middle)(?:Model|Entries|Permit|Final|Rows|Inverse)\d+[A-Z]?)",
            n,
        )
    }
    disk = {n + ".lean": (ORBIT / "Lean" / (n + ".lean")).read_bytes() for n in names}
    return disk, ms


if __name__ == "__main__":
    print("Reconstructed Lean modules", check(generated(), *inputs()))
