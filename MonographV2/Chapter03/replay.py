"""Validate the recorded Chapter 3 graph and optionally rebuild the entire closure."""
from __future__ import annotations

import argparse
from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LOCK = Path("StructureCompetition/Lean")
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
FLAGS = ["-j1", "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-R", "."]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = {"Lean", "Init", "Mathlib", "Std", "Batteries", "Qq", "Aesop"}
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return sha256(data).hexdigest()


def normalized(f):
    return f.read_bytes().replace(b"\r\n", b"\n")


def loads(file):
    return json.loads(file.read_bytes())


def file_for(module):
    require(all(s.isidentifier() for s in module.split(".")), module)
    return Path(*module.split(".")).with_suffix(".lean")


def source(repo, name, info):
    roots = {"here": HERE / "Lean", "legacy": repo / "Monograph/Legacy4371",
             "shift": repo / "MonographV2/Shift/Lean",
             "finite": repo / "MonographV2/Finite/Lean", "core": repo / LOCK}
    key = info["root"]
    require(key in roots, key)
    data = normalized(roots[key] / file_for(name))
    require(digest(data) == info["source"], name + " source")
    if info.get("all_crlf"):
        require(info.get("final_crlf") and data.endswith(b"\n"), name + " line endings")
        data = data.replace(b"\n", b"\r\n")
    elif info.get("final_crlf"):
        data = data[:-1]+b"\r\n"
    require(digest(data) == info["compiled_source"], name + " compiled source")
    return data


def clean(text, name):
    require(not re.search(r"(?im)(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx)\b",
                          text), name)


def validate_audit(text, counts):
    clean(text, "audit")
    labels = re.findall(r"^MODULE (\S+) (\d+)$", text, re.M)
    require(len(labels) == len(counts) and {k: int(v) for k, v in labels} == counts,
            "audit module list")
    entries = [json.loads(s[5:]) for s in text.splitlines() if s.startswith("DECL ")]
    require(Counter(d["module"] for d in entries) == Counter(counts), "declaration count")
    require(all(d["module"] in counts for d in entries), "extra module")
    declared = {x["name"]: set(x["axioms"]) for x in entries}
    require(len(declared) == len(entries), "duplicate declaration")
    lines = re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                       text, re.M)
    printed = {name: {a.strip() for a in axioms.split(",") if a.strip()} for name, axioms in lines}
    require(len(lines) == len(entries) and printed == declared, "incomplete axiom report")
    require(all(v <= ALLOWED for v in printed.values()), "unexpected axiom")
    return {x["name"]: (x["module"], set(x["axioms"])) for x in entries if x["theorem"]}


def validate_kernel(text, modules):
    clean(text, "kernel")
    names = re.findall(r"^replaying (\S+)$", text, re.M)
    require(sorted(names) == sorted(modules), "kernel target list")


def validate_method(evidence, name, info, raw):
    if info.get("method") == "LeanChecker.replayFromImports sequential":
        order = info["modules"]
        require(2 <= len(order) <= 4 and len(order) == len(set(order)) and
                set(order) == set(info["objects"]), name + " independent group")
        require(name == "Sequential_" + digest("|".join(order).encode())[:24], name)
        require(raw.decode().splitlines() == ["replaying " + m for m in order], name)
        require(info["checker"] == digest(normalized(evidence / "ExactReplayGroup.lean")) ==
                "3375f089aa5bb53147b3b254486a0e07ddfd42040f5517e25f3dc0b875fc7698", name)
    elif info.get("method") == "LeanChecker.replayFromImports":
        require(len(info["objects"]) == 1, name + " independent target")
        require(raw.decode().splitlines() == ["replaying " + next(iter(info["objects"]))], name)
        require(info["checker"] == digest(normalized(evidence / "ExactReplay.lean")) ==
                "75211b0b77a953167cb25da51c23599995954ba08a9ffceee1fc7d10fe7e6a70", name)
    else:
        require(info["method"] == "leanchecker -v", name + " checker method")


def verify_history(repo, info, name, row):
    for k in ("receipt", "object", "source"):
        require(re.fullmatch(r"[0-9a-f]{64}", row[k]), name + " receipt")
    require(row["object"] == info["object"] and row["source"] == info["compiled_source"], name)
    if row["kind"] == "shift":
        shared = repo / "MonographV2/Shift/Evidence"
        group = loads(shared / "manifest.json")["checks"]["Shift"]
        old = normalized(shared / "Kernels/Shift.txt")
        require(digest(old) == row["receipt"] == group["log"], name + " shared replay")
        require(group["exit"] == 0 and group["objects"][name] == row["object"], name + " replay")
        validate_kernel(old.decode(), group["objects"])
    elif row["kind"] == "prior":
        transcript = normalized(HERE / "Evidence/Prior" / (name + ".txt"))
        require(digest(transcript) == row["log"], name + " prior transcript")
        clean(transcript.decode(), name + " prior")
        if row["verbose"]:
            validate_kernel(transcript.decode(), [name])
            require("CHECKER_EXIT=0" in transcript.decode(), name + " prior exit")
    else:
        require(row["kind"] in {"stage", "library"}, name + " unknown history")


def inspect(repo):
    evidence = HERE / "Evidence"
    data = loads(evidence / "manifest.json")
    require(data["lean"] == LEAN and data["mathlib"] == MATHLIB and data["flags"] == FLAGS,
            "toolchain")
    require((repo / LOCK / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1",
            "Lean release")
    pins = {x["name"]: x["rev"] for x in loads(repo / LOCK / "lake-manifest.json")["packages"]}
    require(pins == data["pins"] and pins["mathlib"] == MATHLIB, "Lake lock")
    modules, graph, sources = data["modules"], {}, {}
    for name, info in modules.items():
        text = source(repo, name, info).decode()
        sources[name] = text
        imports = list(dict.fromkeys(IMPORT.findall(text)))
        require(imports == info["imports"], name + " imports")
        require(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\bnative_decide\b", text), name)
        require(re.fullmatch(r"[0-9a-f]{64}", info["object"]), name + " object hash")
        if info["root"] in {"here", "finite", "shift"}:
            require(info["exit"] == 0 and digest(info["stdout"].encode()) == info["elaboration"],
                    name + " strict")
            clean(info["stdout"], name)
        graph[name] = [k for k in imports if k.split(".")[0] not in EXTERNAL]
        require(all(k in modules for k in graph[name]), name + " closure")
        require({k: modules[k]["object"] for k in graph[name]} == info["imports_checked"],
                name + " dependency object")
    order = list(TopologicalSorter(graph).static_order())
    visited = set()
    todo = list(data["roots"])
    while todo:
        n = todo.pop()
        if n not in visited:
            require(n in graph, n + " root")
            visited.add(n)
            todo.extend(graph[n])
    require(visited == set(modules), "module outside the closure")
    verified, audited, theorems = set(), {}, {}
    for name, info in data["checks"].items():
        require(name.isidentifier(), name)
        raw = normalized(evidence / "Kernels" / (name + ".txt"))
        require(digest(raw) == info["log"] and info["exit"] == 0, name)
        validate_kernel(raw.decode(), info["objects"])
        validate_method(evidence, name, info, raw)
        for m, h in info["objects"].items():
            require(m not in verified and modules[m]["object"] == h, m + " replayed object")
            verified.add(m)
    for m, info in data["reused"].items():
        require(m not in verified, m + " repeated replay")
        verify_history(repo, modules[m], m, info)
        verified.add(m)
    require(verified == set(modules), "unverified module")
    for name, info in data["audits"].items():
        require(name.isidentifier(), name)
        raw = normalized(evidence / "Audits" / (name + ".lean"))
        out = normalized(evidence / "Audits" / (name + ".txt"))
        require(info["source"] == digest(raw) and info["log"] == digest(out) and info["exit"] == 0,
                name + " audit hashes")
        require(b"#print axioms" in raw, name + " print command")
        thms = validate_audit(out.decode(), info["counts"])
        for m, count in info["counts"].items():
            require(m not in audited or audited[m] == count, m + " conflicting audit")
            audited[m] = count
        for t, value in thms.items():
            require(t not in theorems or theorems[t] == value, t + " conflicting axiom report")
            theorems[t] = value
    require(set(audited) == {m for m, d in modules.items() if d["root"] in {"here", "finite", "shift"}},
            "uninspected module")
    require(sum(audited.values()) == data["declarations"], "declaration total")
    for name, info in data["claims"].items():
        require(theorems.get(name) == (info["module"], set(info["axioms"])), name)
        label = re.escape(name.split(".")[-1])
        require(re.search(r"\b(?:lemma|theorem)\s+"+label+r"(?:\s|\(|:)", sources[info["module"]]),
                name + " source")
    require(len(data["claims"]) > 0, "empty theorem map")
    if "SecondOriginalTerminalChart" in modules:
        columns = data["terminal_columns"]
        require(columns["terms"] == 34 and columns["tests"] == 4, "terminal coefficient scope")
        require(columns["checker"] == digest(normalized(HERE / "terminal_columns.py")), "terminal script")
        require(columns["generator"] == digest(normalized(repo / "MonographV2/Shift/derive_rows.py")),
                "division generator")
    return data, order


def execute(args, cwd, env):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = p.stdout.decode("utf8", "replace").replace("\r\n", "\n")
    require(p.returncode == 0, (args[0], p.returncode, text[-2000:]))
    clean(text, args[-1])
    return text


def build(repo, packages, data, order):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(name, None)
    lock = repo / LOCK
    require(LEAN in execute(["lean", "--version"], lock, env), "Lean commit")
    prefix = Path(execute(["lean", "--print-prefix"], lock, env).strip())
    binaries = prefix / "bin"
    with tempfile.TemporaryDirectory(prefix="chapter03-") as tmp:
        dest = Path(tmp)
        libs = [dest]
        for name, pin in data["pins"].items():
            checkout = packages / name
            require(execute(["git", "rev-parse", "HEAD"], checkout, env).strip() == pin, name)
            require(not execute(["git", "status", "--porcelain", "-uno"], checkout, env), name)
            path = checkout / ".lake/build/lib/lean"
            if path.is_dir():
                libs.append(path)
        env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
        for j, m in enumerate(order, 1):
            print(f"{j}/{len(order)} {m}", flush=True)
            src = file_for(m)
            (dest / src).parent.mkdir(exist_ok=True, parents=True)
            (dest / src).write_bytes(source(repo, m, data["modules"][m]))
            execute([binaries / "lean", *FLAGS, "-o", src.with_suffix(".olean"), src], dest, env)
        for name, info in data["audits"].items():
            probe = Path(name + "Inspection.lean")
            (dest / probe).write_bytes(normalized(HERE / "Evidence/Audits" / (name + ".lean")))
            text = execute([binaries / "lean", *FLAGS, probe], dest, env)
            fresh = validate_audit(text, info["counts"])
            for goal, claim in data["claims"].items():
                if claim["module"] in info["counts"]:
                    require(fresh.get(goal) == (claim["module"], set(claim["axioms"])), goal)
        ml = packages / "mathlib/.lake/build/lib/lean"
        env["LEAN_PATH"] = os.pathsep.join(map(str, [ml, prefix / "lib/lean", *[x for x in libs if x != ml]]))
        for family in sorted({m.split(".")[0] for m in order}):
            print(f"Replaying {family}", flush=True)
            text = execute([binaries / "leanchecker", "-v", family], dest, env)
            validate_kernel(text, [m for m in order if m.split(".")[0] == family])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parent.parent)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    root = args.repo.resolve()
    meta, ordered = inspect(root)
    print("Verified saved records for", len(ordered), "modules, including", len(meta["reused"]),
          "reused records,", meta["declarations"], "audited declarations and", len(meta["claims"]), "claims.")
    if args.build:
        build(root, (args.packages or root / LOCK / ".lake/packages").resolve(), meta, ordered)
        print("Rebuild and independent replay passed.")
