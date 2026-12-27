"""Check system 185 against the archived input, all Lean sources and all 252 transcripts."""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "Octic185"
sys.path.insert(0, str(SOURCE))
import checks185 as checker
from source185 import need, sha, source, write_sources

INDEX = "a2e6fb57c54e4f96ab7d23a27efbd0b8f97e246cd617bdc14b3a73a0eb014365"


def open_record(index, inventory, receipt):
    need(sha(index) == INDEX, "index")
    saved = json.loads(index)
    need(sha(inventory) == saved["input"], "source manifest")
    need(len(receipt) == saved["bytes"] and sha(receipt) == saved["sha256"], "receipt")
    m = json.loads(inventory)
    packet = checker.unpack(receipt)
    need(m["system"] == saved["system"] == 185 and m["field"] == 10007, "system")
    need(m["variables"] == "a f g x t u c s r n m".split(), "order of variables")
    need(m["group_width"] == 0 and len(m["checked_coefficients"]) == 25, "component layout")
    need(saved["input"] == packet["identity"]["manifest"], "regenerated source digest")
    need(saved["lean"] == packet["identity"]["lean"], "compiler")
    need(len(m["order"]) == len(set(m["order"])) == len(m["sources"]) == 198, "module coverage")
    return saved, m, packet


def original_sources(m):
    expected = set()
    for name in m["order"]:
        need(re.fullmatch(r"BReflection\.[A-Za-z0-9_]+", name), "module name")
        file = HERE / "Lean" / Path(*name.split(".")).with_suffix(".lean")
        expected.add(file)
        buf = file.read_bytes()
        need(not file.is_symlink() and sha(buf) == m["sources"][name]["sha256"]
             and len(buf) == m["sources"][name]["bytes"], name + " source")
    need(set((HERE / "Lean").rglob("*.lean")) == expected, "extra Lean sources")


def verify(saved, m, packet, rebuild=True):
    original_sources(m)
    if rebuild:
        with tempfile.TemporaryDirectory() as path:
            work = Path(path)
            write_sources(HERE.parent.parent, SOURCE / "Cofactors", work, m["group_width"])
            need(sha((work / "Sources.json").read_bytes()) == saved["input"], "identity reconstruction")
            for file in (HERE / "Lean").rglob("*.lean"):
                need((work / "src" / file.relative_to(HERE / "Lean")).read_bytes() == file.read_bytes(),
                     "regenerated " + file.name)
    summary = checker.verify(m, packet)
    need(summary == {k: saved[k] for k in ("modules", "declarations", "checks", "endpoints")},
         "proof totals")
    need(summary["modules"] == 198 and summary["checks"] == 285 and summary["declarations"] == 2719,
         "audit size")
    logs = packet["logs"]
    need(len(logs) == 252 and sum(n.startswith("Audit") for n in logs) == saved["audits"] == 21
         and sum(n.startswith("Kernel") for n in logs) == saved["kernels"] == 33, "transcript coverage")
    need(set(m["goals"]) == set(summary["endpoints"]) == set(checker.GOALS), "conclusions")
    return summary


def load():
    return open_record(source(HERE / "Index.json"), (HERE / "Sources.json").read_bytes(),
                       (HERE / "Receipt.b64").read_bytes())


if __name__ == "__main__":
    need(__debug__, "optimized execution is unsupported")
    print("Verified 185", verify(*load()))
