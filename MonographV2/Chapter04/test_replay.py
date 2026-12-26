"""Negative checks for the source closure, kernel records and axiom reports."""
from __future__ import annotations

import argparse
import copy
from pathlib import Path
import sys
from unittest.mock import patch

sys.dont_write_bytecode = True
import replay


def reject(label, action):
    try:
        action()
    except (ValueError, FileNotFoundError, KeyError):
        print(f"Rejected {label}.")
        return
    raise AssertionError(f"Accepted {label}")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--repository", type=Path, default=replay.HERE.parent.parent)
    root = p.parse_args().repository.resolve()
    manifest, _, _ = replay.load_packet(root)
    original = replay.read

    def alter(label, mutation):
        changed = copy.deepcopy(manifest)
        mutation(changed)
        with patch.object(replay, "read", lambda path: changed if path.name == "manifest.json" else original(path)):
            reject(label, lambda: replay.load_packet(root))

    mod = "Ch4.TrueCharts"
    alter("modified source", lambda p: p["sources"][mod].update(sha256="0" * 64))
    alter("unresolved edge", lambda p: p["sources"][mod]["imports"].pop())
    alter("missing independent replay", lambda p: p["local_replays"].pop(mod))
    alter("changed kernel object", lambda p: p["local_replays"][mod].update(object="1" * 64))
    alter("wrong compiler", lambda p: p.update(lean="0" * 40))
    alter("failed elaboration", lambda p: p["local_replays"][mod]["elaboration"].update(exit=1))
    alter("broken replay coverage", lambda p: p["local_replays"][mod].update(replay_group=[]))
    alter("missing inspection", lambda p: p["audits"].pop("Joint"))
    reject("an undeclared axiom", lambda: replay.validate_output("'sample' depends on axioms: [placeholder]"))
    print("All negative tests passed.")


if __name__ == "__main__":
    main()
