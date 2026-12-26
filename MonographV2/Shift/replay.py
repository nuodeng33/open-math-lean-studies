"""Check the displacement residues and the Chapter 3 Lean proof records."""
from __future__ import annotations

import argparse
from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from derive_rows import verify as verify_rows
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
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)\s*$", re.M)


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


def validate_audit(text, expected):
    mod_lines = re.findall(r"^MODULE (\S+) (\d+)$", text, re.M)
    require(len(mod_lines) == len(expected) and
            {k: int(s) for k, s in mod_lines} == expected, "audit module list")
    entries = [json.loads(t[5:]) for t in text.splitlines() if t.startswith("DECL ")]
    require(Counter(x["module"] for x in entries) == expected, "declaration count")
    declared = {x["name"]: set(x["axioms"]) for x in entries}
    require(len(declared) == len(entries), "duplicate declaration")
    results = re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text, re.M)
    printed = {n: {a.strip() for a in values.split(",") if a.strip()} for n, values in results}
    require(len(results) == len(entries) and printed == declared, "incomplete axiom printout")
    require(all(v <= ALLOWED for v in printed.values()), "unexpected axiom")
    return {x["name"]: set(x["axioms"]) for x in entries if x["theorem"]}


def validate_kernel(output, expected):
    names = re.findall(r"^replaying (\S+)$", output, re.M)
    require(sorted(names) == sorted(expected), "incomplete kernel replay")


def clean(text, name):
    require(not re.search(r"(?im)(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx)\b", text),
            name)


def inspect(repo, here=HERE):
    evidence = here / "Evidence"
    meta = loads(evidence / "manifest.json")
    require(meta["lean"] == LEAN and meta["mathlib"] == MATHLIB and meta["flags"] == FLAGS, "toolchain")
    require((repo / LOCK / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1", "Lean release")
    pins = {x["name"]: x["rev"] for x in loads(repo / LOCK / "lake-manifest.json")["packages"]}
    require(pins == meta["pins"] and pins["mathlib"] == MATHLIB, "Lake lock")
    modules = meta["modules"]
    check_set, audit_set, theorems, sources, graph = set(), set(), {}, {}, {}
    for m, data in modules.items():
        src = normalized(here / "Lean" / file_for(m))
        require(digest(src) == data["source"], m + " source")
        exact = src[:-1] + b"\r\n" if data["final_crlf"] else src
        require(digest(exact) == data["compiled_source"], m + " recorded source")
        sources[m] = src.decode()
        imports = IMPORT.findall(sources[m])
        require(imports == data["imports"], m + " imports")
        graph[m] = [k for k in imports if k.split(".")[0] != "Mathlib"]
        require(all(k in modules for k in graph[m]), m + " closure")
        require(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\bnative_decide\b", sources[m]), m)
        require(data["exit"] == 0 and digest(data["stdout"].encode()) == data["elaboration"], m + " strict")
        clean(data["stdout"], m)
        require(re.fullmatch(r"[0-9a-f]{64}", data["object"]), m + " object")
        for k in graph[m]:
            require(data["dependencies"].get(k) == modules[k]["object"], m + " imported object")
    order = list(TopologicalSorter(graph).static_order())
    for name, data in meta["checks"].items():
        require(name.isidentifier(), name)
        buf = normalized(evidence / "Kernels" / (name + ".txt"))
        require(digest(buf) == data["log"] and data["exit"] == 0, name)
        validate_kernel(buf.decode(), data["objects"])
        clean(buf.decode(), name)
        for m, h in data["objects"].items():
            require(m not in check_set and modules[m]["object"] == h, m + " replayed object")
            check_set.add(m)
    for name, data in meta["audits"].items():
        require(name.isidentifier(), name)
        audit_src = normalized(evidence / "Audits" / (name + ".lean"))
        output = normalized(evidence / "Audits" / (name + ".txt"))
        require(digest(audit_src) == data["source"] and digest(output) == data["log"] and data["exit"] == 0, name)
        require(b"#print axioms" in audit_src, name + " inspection")
        clean(output.decode(), name)
        require(audit_set.isdisjoint(data["counts"]), name + " repeated audit")
        audit_set.update(data["counts"])
        theorems.update(validate_audit(output.decode(), data["counts"]))
    require(check_set == audit_set == set(modules), "incomplete coverage")
    require(digest(normalized(here / "derive_rows.py")) == meta["derivation"], "derivation")
    require(verify_rows(sources["ShiftLabel.Rows"]) == 816, "displacement coefficients")
    for name, data in meta["claims"].items():
        require(name in theorems and theorems[name] == set(data["axioms"]), name)
        require(f"theorem {name.split('.')[-1]} " in sources[data["module"]], name + " source")
    require(len(meta["claims"]) == 17, "theorem count")
    return meta, order


def execute(args, cwd, env):
    r = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = r.stdout.decode("utf8", "replace").replace("\r\n", "\n")
    require(r.returncode == 0, (str(args[0]), r.returncode, text[-2000:]))
    clean(text, args[-1])
    return text


def build(repo, packages, meta, order):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    lock = repo / LOCK
    require(LEAN in execute(["lean", "--version"], lock, env), "Lean commit")
    binaries = Path(execute(["lean", "--print-prefix"], lock, env).strip()) / "bin"
    with tempfile.TemporaryDirectory(prefix="shift-") as tmp:
        dest = Path(tmp)
        libs = [dest]
        for name, pin in meta["pins"].items():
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
            data = normalized(HERE / "Lean" / src)
            if meta["modules"][m]["final_crlf"]:
                data = data[:-1] + b"\r\n"
            (dest / src).write_bytes(data)
            execute([binaries / "lean", *FLAGS, "-o", src.with_suffix(".olean"), src], dest, env)
        for name, info in meta["audits"].items():
            probe = Path(name + "Inspection.lean")
            (dest / probe).write_bytes(normalized(HERE / "Evidence/Audits" / (name + ".lean")))
            text = execute([binaries / "lean", *FLAGS, probe], dest, env)
            fresh = validate_audit(text, info["counts"])
            for goal, claim in meta["claims"].items():
                if claim["module"] in info["counts"]:
                    require(goal in fresh and fresh[goal] == set(claim["axioms"]), goal)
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
    repo = args.repo.resolve()
    meta, order = inspect(repo)
    count = sum(sum(d["counts"].values()) for d in meta["audits"].values())
    print("Verified eleven residue rows, 816 coefficients and recorded evidence for",
          len(order), "modules and", count, "declarations.")
    if args.build:
        build(repo, (args.packages or repo / LOCK / ".lake/packages").resolve(), meta, order)
        print("Rebuild and independent kernel replay passed.")
