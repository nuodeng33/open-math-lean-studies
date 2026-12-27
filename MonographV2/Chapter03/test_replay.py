"""Negative tests for the Chapter 3 proof record verifier."""
from __future__ import annotations

import argparse
from pathlib import Path
import replay as r


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("invalid evidence accepted")


def main(repo):
    meta, _ = r.inspect(repo)
    reject(r.file_for, "Bad/Module")
    m = next(iter(meta["modules"]))
    info = dict(meta["modules"][m])
    reject(r.source, repo, m, dict(info, source="0"*64))
    reject(r.source, repo, m, dict(info, compiled_source="0"*64))
    reject(r.source, repo, m, dict(info, root=".."))
    old = next(k for k, x in meta["reused"].items() if x["kind"] == "shift")
    reject(r.verify_history, repo, meta["modules"][old], old, dict(meta["reused"][old], receipt="0"*64))
    old = next(k for k, x in meta["reused"].items() if x["kind"] == "prior")
    reject(r.verify_history, repo, meta["modules"][old], old, dict(meta["reused"][old], log="0"*64))
    audit = meta["audits"]["SecondFirst"]
    text = r.normalized(r.HERE / "Evidence/Audits/SecondFirst.txt").decode()
    reject(r.validate_audit, text.replace("propext", "other"), audit["counts"])
    reject(r.validate_audit, text.replace("DECL ", "OMITTED ", 1), audit["counts"])
    check = meta["checks"]["SecondFirst"]
    out = r.normalized(r.HERE / "Evidence/Kernels/SecondFirst.txt").decode()
    reject(r.validate_kernel, out + out, check["objects"])
    reject(r.validate_kernel, "", check["objects"])
    name = next(k for k, v in meta["checks"].items()
                if v["method"] == "LeanChecker.replayFromImports")
    single = meta["checks"][name]
    evidence = r.HERE / "Evidence"
    raw = r.normalized(evidence / "Kernels" / (name + ".txt"))
    reject(r.validate_method, evidence, name, dict(single, method="unknown"), raw)
    reject(r.validate_method, evidence, name, dict(single, checker="0"*64), raw)
    reject(r.validate_method, evidence, name, single, raw + b"replaying Extra\n")
    reject(r.validate_method, evidence, name, dict(single, objects={"Extra": "0"*64}), raw)
    paths = r.inventory(meta)
    for extra in ("Lean/Stale.lean", "Evidence/Audits/Orphan.txt", "Evidence/Kernels/Discarded.txt"):
        reject(r.verify_inventory, meta, paths | {extra})
    reject(r.verify_inventory, meta, paths - {min(paths)})
    count = 18
    if "FirstDVRPlain" in meta["audits"]:
        tag = "FirstDVRPlain"
        a = r.normalized(evidence / "Audits" / (tag+".txt")).decode()
        counts = meta["audits"][tag]["counts"]
        key = "MultiplicationBudget.BReflection.FirstRank.row5.eq_1"
        assert key not in r.validate_audit(a,counts)
        line = next(x for x in a.splitlines() if x.startswith("DECL ") and key in x)
        printed = next(x for x in a.splitlines() if x.startswith("'"+key+"'"))
        reject(r.validate_audit, a.replace(printed, "", 1), counts)
        reject(r.validate_audit, a.replace(printed,printed.replace("propext","Quot.sound"),1), counts)
        reject(r.validate_audit, a.replace(line, line.replace('"line":null','"line":1'), 1), counts)
        reject(r.validate_audit, a.replace(key,key[:-4]+"named"), counts)
        changed = a.replace(line,line.replace("FirstRank.WidePivots","FirstRank.Weighted"),1)
        other = next(x for x in a.splitlines() if x.startswith("DECL ") and
                     'FirstRank.Weighted"' in x and key not in x and "FirstRank.WidePivots" not in x)
        reject(r.validate_audit, changed.replace(other,other.replace('FirstRank.Weighted"',
               'FirstRank.WidePivots"'),1), counts)
        label = "MultiplicationBudget.BReflection.FirstRank.Kernel.rescale"
        assert r.spells_claim("theorem Kernel.rescale {x : A} : True", label)
        if r.spells_claim("theorem Other.rescale {x : A} : True", label):
            raise RuntimeError("unrelated qualified declaration accepted")
        count += 6
    if "NW019S.Prepare" in meta["modules"]:
        import re
        key = "NW019S.Prepare"
        encoded = r.source(repo, key, meta["modules"][key]).decode()
        reject(r.check_019, repo, encoded.replace("def orig ", "def renamed "))
        reject(r.check_019, repo, encoded + "\n" + encoded)
        reject(r.check_019, repo, re.sub(r"0x[0-9a-f]+", "0x0", encoded, count=1))
        reject(r.check_019, repo, re.sub(r"0x[0-9a-f]+", lambda h:hex(int(h.group(), 16)^1), encoded, count=1))
        count += 4
        if "FirstBoundary019" in meta["modules"]:
            key = "CF000.Original"
            base = r.source(repo, key, meta["modules"][key]).decode()
            reject(r.check_boundary019, repo, encoded, re.sub(r"0x[0-9a-f]+", "0x0", base, count=1))
            reject(r.check_boundary019, repo, re.sub(r"0x[0-9a-f]+", "0x0", encoded, count=1), base)
            reject(r.check_boundary019, repo, base, encoded)
            count += 3
    for key, group in meta["checks"].items():
        if group["method"] == "LeanChecker.replayFromImports sequential":
            buf = r.normalized(evidence / "Kernels" / (key + ".txt"))
            order = group["modules"]
            reject(r.validate_method, evidence, key, dict(group, checker="0"*64), buf)
            reject(r.validate_method, evidence, key, dict(group, modules=order[::-1]), buf)
            reject(r.validate_method, evidence, key, dict(group, modules=[order[0]]*2), buf)
            reject(r.validate_method, evidence, key, group, buf.splitlines(keepends=True)[0])
            reject(r.validate_method, evidence, key, group, buf + b"replaying Extra\n")
            count += 5
            break
    for key, group in meta["checks"].items():
        if group["method"] == "Lean.Kernel.Environment.replay graph":
            buf = r.normalized(evidence / "Kernels" / (key + ".txt"))
            order = group["modules"]
            reject(r.validate_method, evidence, key, dict(group, checker="0"*64), buf)
            reject(r.validate_method, evidence, key, dict(group, modules=order[::-1]), buf)
            reject(r.validate_method, evidence, key, dict(group, modules=[order[0]]*2), buf)
            reject(r.validate_method, evidence, key, group, buf.splitlines(keepends=True)[0])
            reject(r.validate_method, evidence, key, group, buf + b"replaying Extra\n")
            reject(r.graph_order, {"A": [], "B": ["A"]}, ["B", "A"])
            reject(r.graph_order, {"A": [], "B": ["A"], "C": ["B"]}, ["A", "C"])
            reject(r.validate_method, evidence, key, dict(group, lean="0"*64), buf)
            reject(r.validate_method, evidence, key, dict(group, checker_object="0"*64), buf)
            count += 9
            break
    if "QuarterRankHead" in meta["modules"]:
        key = "SecondPoleOpenAudit1ba779aab29f"
        buf = r.normalized(evidence / "Audits" / (key + ".txt")).decode()
        counts = meta["audits"][key]["counts"]
        if r.SEVENTH in r.validate_audit(buf, counts) or r.SEVENTH in meta["claims"]:
            raise ValueError("shared equation attributed to one client")
        for bad in (buf + "\n", buf.replace(r.SEVENTH, r.SEVENTH + "0"),
                    buf.replace("QuarterRankRowsM", "QuarterRankRowsX"),
                    buf.replace('"line":null', '"line":50')):
            reject(r.validate_audit, bad, counts)
            count += 1
    if "SixthPacketDeepShape" in meta["modules"]:
        key = "SixthCellsAudit48381d0211a6"
        buf = r.normalized(evidence / "Audits" / (key + ".txt")).decode()
        counts = meta["audits"][key]["counts"]
        if r.ELL in r.validate_audit(buf, counts) or r.ELL in meta["claims"]:
            raise ValueError("shared equation attributed to one client")
        for bad in (buf + "\n", buf.replace(r.ELL, r.ELL + "0"),
                    buf.replace("SixthPacketFirstShape", "SixthPacketOtherShape"),
                    buf.replace('"line":null', '"line":50')):
            reject(r.validate_audit, bad, counts)
            count += 1
    for key, (_, clients) in r.POLE_REPORTS.items():
        if key not in meta["audits"]:
            continue
        buf = r.normalized(evidence / "Audits" / (key + ".txt")).decode()
        counts = meta["audits"][key]["counts"]
        eq = next(iter(next(iter(clients.values()))))
        reject(r.validate_audit, buf + "\n", counts, key)
        reject(r.validate_audit, buf.replace(eq, eq + "_renamed"), counts, key)
        reject(r.validate_audit, buf, counts, key + "_renamed")
        count += 3
    if r.NUMERATOR_GRAPH in meta["checks"]:
        original = meta["supplementary"][r.ORIGINAL_RUN]
        reject(r.extra_replay, evidence, dict(meta, supplementary={}))
        count += 1
        for ref in (dict(original, exit=1), dict(original, log="0"*64),
                    dict(original, objects={r.NUMERATOR: "0"*64})):
            reject(r.extra_replay, evidence, dict(meta, supplementary={r.ORIGINAL_RUN: ref}))
            count += 1
    if "SixthBranchSpecialize" in meta["modules"]:
        key = "SixthInputsAuditae2f7298e273"
        buf = r.normalized(evidence / "Audits" / (key + ".txt")).decode()
        counts = meta["audits"][key]["counts"]
        names = r.validate_audit(buf, counts)
        if r.ACTUAL in names or r.ACTUAL in meta["claims"]:
            raise ValueError("shared evaluation equation listed as a claim")
        for bad in (buf + "\n", buf.replace(r.ACTUAL, r.ACTUAL + "0"),
                    buf.replace("SixthBranchCandidates", "Other"),
                    buf.replace('"line":null', '"line":23')):
            reject(r.validate_audit, bad, counts)
            count += 1
    if "SixthBranchTransform" in meta["modules"]:
        key = "SixthEquationsAudit8d4f7b10d899"
        buf = r.normalized(evidence / "Audits" / (key + ".txt")).decode()
        counts = meta["audits"][key]["counts"]
        names = r.validate_audit(buf, counts)
        if not r.DIVISION_FIELDS.isdisjoint(names) or not r.DIVISION_FIELDS.isdisjoint(meta["claims"]):
            raise ValueError("shared division equation attributed to one client")
        for field in sorted(r.DIVISION_FIELDS):
            reject(r.validate_audit, buf.replace(field, field + "0"), counts)
            count += 1
        for bad in (buf + "\n", buf.replace("SixthBranchTransform", "Unknown"),
                    buf.replace('"line":null', '"line":23')):
            reject(r.validate_audit, bad, counts)
            count += 1
    for module,(key,_) in r.EQUATION_CLIENTS.items():
        if module not in meta["modules"]:
            continue
        buf = r.normalized(evidence / "Audits" / (key + ".txt"))
        if r.generated_equations(key, buf, meta["claims"]) != {module}:
            raise ValueError("equation client")
        sample = next(n.encode() for n in sorted(r.EQUATIONS) if n.encode() in buf)
        for bad in (buf + b"\n", buf.replace(sample, sample + b"2"),
                    buf.replace(module.encode(), b"Unknown"), buf.replace(b'"line":null', b'"line":1')):
            reject(r.generated_equations, key, bad, meta["claims"])
        reject(r.generated_equations, "Different", buf, meta["claims"])
        for n in r.EQUATIONS:
            reject(r.generated_equations, key, buf, {n: {}})
        count += 5 + len(r.EQUATIONS)
    print(f"All {count} negative tests passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=r.HERE.parent.parent)
    main(parser.parse_args().repo.resolve())
