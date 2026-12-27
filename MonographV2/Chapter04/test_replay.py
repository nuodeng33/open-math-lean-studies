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
    manifest, order, _ = replay.load_packet(root)
    groups = list(replay.kernel_plan(manifest, order))
    selected = [m for _, names in groups for m in names]
    replay.require(len(selected) == len(set(selected)), "duplicate independent replay")
    replay.require(set(manifest["local_replays"]) <= set(selected), "incomplete local replay plan")
    replay.require(max(len(group) for _, group in groups) <= 8, "unchecked library prefix")
    replay.require(all(len(g) == 1 or mod.startswith("TauCeti.") for mod, g in groups),
                   "unexpected joint module group")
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
    alter("failed inspection kernel", lambda p: p["audits"]["Joint"]["kernel"].update(exit=1))
    alter("missing inspection", lambda p: p["audits"].pop("Joint"))
    reject("an undeclared axiom", lambda: replay.validate_output("'sample' depends on axioms: [placeholder]"))
    joint = (replay.HERE / "Evidence" / "Joint.txt").read_text(encoding="utf8")
    damaged = joint.replace("'MultiplicationBudget.", "'DifferentName.", 1)
    reject("incorrect declaration reference", lambda: replay.audit(damaged, manifest["audits"]["Joint"]["targets"]))
    damaged = joint.replace("[propext, Classical.choice, Quot.sound]", "[propext]", 1)
    reject("incorrect axiom list", lambda: replay.audit(damaged, manifest["audits"]["Joint"]["targets"]))
    tau = manifest["upstream"]
    mod = next(iter(tau["modified"]))
    shared = next(m for m in manifest["reused"] if m.startswith("OrderedB."))
    wire = "Prop47ActualWireOutput"
    alter("changed shared source link", lambda p: p["reused"][shared]["original"].update(source="0"*64))
    alter("changed saved transcript link", lambda p: p["reused"][wire].update(historical_hashes=[]))
    alter("changed upstream commit", lambda p: p["upstream"].update(commit="0"*40))
    alter("changed historical record", lambda p: p["historical"].update(digest="0"*64))
    alter("changed source adaptation", lambda p: p["sources"][mod]["tau"].update(blob="0"*40))
    alter("changed adaptation notice", lambda p: p["sources"][mod]["tau"].update(distributed="0"*64))
    alter("changed proposition index", lambda p: p.update(statements="1" * 64))
    alter("changed reading guide", lambda p: p.update(guide="1" * 64))
    alter("unsupported compiler resource argument",
          lambda p: p["worker_stack_kib"].update({"Ch4.Cone": -1}))
    alter("changed earlier package assignment", lambda p: p["previous"]["ABCCommon"]["used"].pop())
    alter("changed earlier receipt identity", lambda p: p["previous"]["PairB"].update(blob="0"*40))
    restored = next(iter(manifest["supplementary"]["records"]))
    earlier = next(iter(manifest["shared_rechecks"]["records"]))
    alter("changed strict compiler stamp",
          lambda p: p["shared_rechecks"]["records"][earlier].update(stamp="0"*64))
    alter("missing independent shared replay",
          lambda p: p["shared_rechecks"]["replays"].popitem())
    alter("missing supplementary declaration scan", lambda p: p["supplementary"]["scans"].pop())
    alter("incorrect supplementary source link",
          lambda p: p["supplementary"]["records"][restored].update(source="0"*64))
    alter("wrong official replay source", lambda p: p["kernel_methods"].update(source="0"*64))
    alter("wrong exact-name driver", lambda p: p["kernel_methods"].update(driver="0"*64))
    alter("incomplete method ledger", lambda p: p["kernel_methods"]["methods"].popitem())
    alter("wrong method for endpoint", lambda p: p["kernel_methods"]["methods"].update({"Ch4.FillingCoverage":"exact"}))
    alter("missing comparison", lambda p: p["kernel_methods"]["comparison"].popitem())
    alter("missing original geometric source", lambda p: p["geometry"]["originals"].popitem())
    alter("changed physical assembly", lambda p: p["geometry"].update(sha256="0"*64))
    alter("missing physical audit", lambda p: p["geometry"]["audits"].pop())
    if manifest["kernel_methods"].get("graphs"):
        alter("incorrect grouped replay driver", lambda p: p["kernel_methods"].update(graph_driver="0"*64))
        alter("missing grouped target", lambda p: p["kernel_methods"]["graphs"].popitem())
    if manifest["kernel_methods"]["series"]:
        alter("incorrect sequential replay driver", lambda p: p["kernel_methods"].update(series_driver="0"*64))
        alter("incomplete sequential target group", lambda p: p["kernel_methods"]["series"].popitem())
    print("All negative tests passed.")


if __name__ == "__main__":
    main()

