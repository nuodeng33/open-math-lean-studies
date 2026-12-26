"""Validate Chapter 3 finite-field evidence, optionally rebuild it with Lean."""
from __future__ import annotations

import argparse
from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASES = Path("Monograph/ABC/ReviewB/bases.json.xz")
LOCK = Path("StructureCompetition/Lean")
ORIGINAL = "cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425"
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


def parse_row(row, variables, prime):
    terms = {}
    for term in re.findall(r"[+-]?[^+-]+", row.strip().replace(" ", "")):
        c = -1 if term.startswith("-") else 1
        powers = [0] * len(variables)
        for factor in term.lstrip("+-").split("*"):
            if factor.isdecimal():
                c *= int(factor)
            else:
                name, sep, exponent = factor.partition("^")
                powers[variables.index(name)] += int(exponent) if sep else 1
        key = tuple(powers)
        terms[key] = (terms.get(key, 0) + c) % prime
    return {k: c for k, c in terms.items() if c}


def decode(raw, n, p, fuel, stride=64):
    require(stride in (64, 80) and 5*n+14 <= stride, "wrong word length")
    last = -1
    terms = {}
    while raw:
        raw, item = divmod(raw, 1 << stride)
        key, coefficient = divmod(item, 1 << 14)
        require(last < key < (1 << (5*n)) and 0 < coefficient < p, "invalid term")
        last = key
        terms[tuple((key >> (5*i)) & 31 for i in range(n))] = coefficient
    require(len(terms) <= fuel, "truncated generator")
    return terms


def compare_equations(case, original, source, endpoint):
    i = case["index"]
    group, name, text, *_ = original[i]
    require((group, name) == (case["group"], case["name"]), "wrong problem")
    require(digest(text.encode()) == case["row_sha256"], "wrong original bytes")
    header, prime, equations = text.split("\n", 2)
    variables = header.split(",")
    n, p, u = len(variables), int(prime), case["fuel"]
    require(variables == case["variables"] and p == case["prime"], "field or variables")
    expected = [parse_row(s, variables, p) for s in equations.split(",") if s.strip()]
    matches = re.findall(r"^def (?:sys\w+_)?orig : List ℕ := \[([^\]]*)\]", source, re.M)
    require(len(matches) == 1, "original list")
    stride = 80 if case["endpoint_module"].startswith("NW") else 64
    require(stride == case["word_bits"], "decoder selection")
    actual = [decode(int(s.strip(), 16), n, p, u, stride) for s in matches[0].split(",")]
    require(len(actual) == case["generators"] and expected == actual, "equation mismatch")
    exact = f"Ideal.span {{g | ∃ raw ∈ orig, g = spolyToMvPoly {p} {n} (unpackSPoly {u} raw)}}"
    for variable, theorem in case["goals"].items():
        label = theorem.rsplit(".", 1)[-1]
        if variable == "1":
            expr = f"(1 : MvPolynomial (Fin {n}) (ZMod {p}))"
        else:
            pos = variables.index(variable)
            expr = f"(MvPolynomial.X (⟨{pos}, by decide⟩ : Fin {n}) : MvPolynomial (Fin {n}) (ZMod {p}))"
        statement = f"theorem {label} : {expr} ∈ {exact} :="
        require(statement in endpoint and f"#print axioms {label}" in endpoint, label)


def check_alias(case, source, bridge):
    label = f"sys{case['index']:03d}_{case['group']}_{case['name']}_orig"
    require(f"def {label} : List ℕ := [" in source, "literal source")
    require(f"def orig : List ℕ := TransferExtra.{label}\n" in bridge, "literal bridge")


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
    raw = (repo / BASES).read_bytes()
    require(digest(raw) == ORIGINAL == meta["original"], "ReviewB archive")
    records = json.loads(lzma.decompress(raw))
    require(len(records) == 335, "ReviewB count")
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
    indices = set()
    for case in meta["cases"]:
        i = case["index"]
        require(0 <= i < len(records) and i not in indices, "duplicate or wrong index")
        indices.add(i)
        compare_equations(case, records, sources[case["original_module"]], sources[case["endpoint_module"]])
        if i == 272:
            require(case["alias_module"] == "CF272.Prefix014", "missing prefix")
            check_alias(case, sources[case["original_module"]], sources[case["alias_module"]])
        else:
            require(case["alias_module"] is None, "unexpected alias")
        for goal in case["goals"].values():
            require(goal in theorems and theorems[goal] == set(case["axioms"][goal]), goal)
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
    with tempfile.TemporaryDirectory(prefix="finite-") as tmp:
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
            for case in meta["cases"]:
                if case["endpoint_module"] in info["counts"]:
                    for goal in case["goals"].values():
                        require(goal in fresh and fresh[goal] == set(case["axioms"][goal]), goal)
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
    print("Verified recorded evidence for systems", [case["index"] for case in meta["cases"]],
          "with", len(order), "modules and", count, "declarations.")
    if args.build:
        build(repo, (args.packages or repo / LOCK / ".lake/packages").resolve(), meta, order)
        print("Rebuild and independent kernel replay passed.")
