"""Check the chapter 4 evidence, optionally re-elaborate and replay the full source graph."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from graphlib import TopologicalSorter
from verify_geometry import verify_geometry
from check_exact import verify_exact
from proof_history import check_previous
from proof_history import proof_input, check_history
from check_shared import check_shared

HERE = Path(__file__).resolve().parent
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
FLAGS = ["--trust=0", "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
BAD = re.compile(r"(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx)\b", re.M)
EXTERNAL = {"Lean", "Init", "Mathlib", "Std", "Batteries", "Qq", "Aesop"}


def require(condition, label):
    if not condition:
        raise ValueError(label)


def read(path):
    return json.loads(path.read_bytes())


def data(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def digest(content):
    return hashlib.sha256(content).hexdigest()


def module_path(name):
    require(all(part.isidentifier() for part in name.split(".")), name)
    return Path(*name.split(".")).with_suffix(".lean")


def print_reports(output):
    require(not BAD.search(output), output[-1500:])
    reports = re.findall(
        r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        output, re.M,
    )
    for name, axioms in reports:
        require({a.strip() for a in axioms.split(",") if a.strip()} <= ALLOW, name)
    return [(name, sorted(a.strip() for a in axioms.split(",") if a.strip())) for name, axioms in reports]


def validate_output(output):
    return len(print_reports(output))


def audit(output, wanted):
    count = validate_output(output)
    modules = re.findall(r"^MODULE (\S+) (\d+)$", output, re.M)
    require(sorted(m for m, _ in modules) == sorted(wanted), "inspection module set")
    decls = [json.loads(s) for s in re.findall(r"^DECL (.*)$", output, re.M)]
    require(len(decls) == len({(d["module"], d["name"]) for d in decls}), "duplicate declaration")
    require(count == len(decls), "missing #print axioms output")
    require(all(set(d["axioms"]) <= ALLOW for d in decls), "unexpected axiom")
    actual = sorted(print_reports(output))
    expected = sorted((row["name"], sorted(row["axioms"])) for row in decls)
    require(actual == expected, "inconsistent printed axiom report")
    table = {}
    for m, total in modules:
        rows = [d for d in decls if d["module"] == m]
        require(len(rows) == int(total), m)
        table[m] = [len(rows), sum(d["theorem"] for d in rows)]
    require(sum(v[0] for v in table.values()) == len(decls), "unclaimed declarations")
    return table


def load_packet(root):
    evidence = HERE / "Evidence"
    pack = read(evidence / "manifest.json")
    require(pack["lean"] == LEAN and pack["mathlib"] == MATHLIB, "toolchain")
    require(pack["flags"] == FLAGS and pack["threads"] == 1, "strict elaboration options")
    lock = root / "StructureCompetition" / "Lean"
    pins = {r["name"]: r["rev"] for r in read(lock / "lake-manifest.json")["packages"]}
    require(pins == pack["pins"] and pins["mathlib"] == MATHLIB, "package pins")
    bases = {"local": HERE / "Lean", "legacy": root / "Monograph" / "Legacy4371", "structure": lock}
    deps, sources = {}, {}

    def visit(m):
        if m in deps:
            return
        row = pack["sources"][m]
        src = data(bases[row["base"]] / module_path(m))
        src = proof_input(m, src, row)
        require(digest(src) == row["sha256"], f"{m} source hash")
        imports = list(dict.fromkeys(IMPORT.findall(src.decode("utf8"))))
        deps[m] = [d for d in imports if d.split(".")[0] not in EXTERNAL]
        require(row["imports"] == deps[m], f"{m} imports")
        sources[m] = src
        for mod in deps[m]:
            visit(mod)

    for m in pack["roots"]:
        visit(m)
    order = list(TopologicalSorter(deps).static_order())
    require(set(order) == set(pack["sources"]), "unreachable source")
    actual_files = {p.relative_to(HERE / "Lean") for p in (HERE / "Lean").rglob("*.lean")}
    expected_files = {module_path(k) for k, v in pack["sources"].items() if v["base"] == "local"}
    require(actual_files == expected_files, "source directory inventory")
    require(set(pack["objects"]) == set(pack["local_replays"]) | set(pack["reused"]), "evidence set")
    require(set(pack["local_replays"]).isdisjoint(pack["reused"]), "overlapping evidence")
    require(set(pack["objects"]) == set(order), "object coverage")
    for m in order:
        obj = pack["objects"][m]
        require(re.fullmatch("[a-f0-9]{64}", obj) is not None, m)
        if m in pack["reused"]:
            previous = pack["reused"][m]
            require(previous["source"] == digest(sources[m]), f"{m} prior source")
            require(previous["object"] == obj, f"{m} prior object")
            if "blob" in previous:
                buf = sources[m]
                blob = hashlib.sha1(b"blob " + str(len(buf)).encode() + b"\0" + buf).hexdigest()
                require(blob == previous["blob"], f"{m} Git object")
            continue
        item = pack["local_replays"][m]
        require(item["source"] == digest(sources[m]), f"{m} replayed source")
        require(item["object"] == obj, f"{m} replayed object")
        require(item["deps"] == {d: pack["objects"][d] for d in deps[m]}, f"{m} dependency object")
        for key in ("elaboration", "replay"):
            log = item[key]
            require(log["exit"] == 0 and re.fullmatch(r"[\w.]+\.txt", log["file"]), f"{m} {key}")
            raw = data(evidence / log["file"])
            require(log["sha256"] == digest(raw), f"{m} {key} log")
            text = raw.decode("utf8")
            count = validate_output(text)
            if key == "replay":
                replayed = re.findall(r"^replaying (\S+)$", text, re.M)
                require(m in replayed and sorted(replayed) == item["replay_group"], f"{m} kernel")
                require(all(pack["local_replays"][t]["replay"] == log for t in replayed), f"{m} group")
            else:
                require(count == item["reports"], f"{m} axiom reports")
    inspected = set()
    audited = set()
    for name, item in pack["audits"].items():
        src = data(evidence / (name + ".lean"))
        require(digest(src) == item["source"], f"{name} inspection source")
        require(set(IMPORT.findall(src.decode())) - EXTERNAL == set(item["targets"]), name)
        require(set(item["targets"]) <= set(order), name)
        text = data(evidence / (name + ".txt"))
        require(digest(text) == item["log"] and item["exit"] == 0, name)
        require(audit(text.decode("utf8"), item["targets"]) == item["counts"], f"{name} audit")
        checker = item["kernel"]
        expected_name = "Ch4Audit." + name
        require(checker["file"] == expected_name + ".kernel.txt" and checker["exit"] == 0, name)
        raw = data(evidence / checker["file"])
        require(checker["sha256"] == digest(raw), f"{name} audit kernel hash")
        require(raw.decode().splitlines() == ["replaying " + expected_name], f"{name} audit kernel")
        for raw_row in re.findall(r"^DECL (.*)$", text.decode("utf8"), re.M):
            entry = json.loads(raw_row)
            audited.add((entry["module"], entry["name"]))
        inspected.update(item["targets"])
    require(set(pack["local_replays"]) <= inspected, "missing declaration audit")
    check_history(HERE, pack, validate_output)
    check_previous(HERE, pack)
    sizes = pack["worker_stack_kib"]
    require(set(sizes) <= set(order) and all(size == 65536 for size in sizes.values()),
            "resource settings")
    require(digest(data(HERE / "STATEMENTS.md")) == pack["guide"], "statement guide")
    index_raw = data(evidence / "statements.json")
    require(digest(index_raw) == pack["statements"], "statement index")
    index = json.loads(index_raw)
    require(index["edition"] == "10.5281/zenodo.25578336", "book edition")
    require(index["chapter04_tex"] == "e6534982389a7d7216a826bd47c714dd56e9fe3bda334c24cff76499ad6a898c", "book source digest")
    for claim in index["rows"]:
        first, last = claim["lines"]
        require(1 <= first <= last <= 488 and claim["declarations"], claim["claim"])
        for declaration in claim["declarations"]:
            m, full, short = declaration["module"], declaration["name"], declaration["declaration"]
            require((m, full) in audited and full.endswith("." + short), full)
            lines = sources[m].decode("utf8").splitlines()
            pos = declaration["line"]
            require(1 <= pos <= len(lines), full)
            pat = r"^(?:noncomputable )?(?:lemma|theorem|def|abbrev) " + re.escape(short) + r"(?=[ :{(]|$)"
            require(re.match(pat, lines[pos - 1]), full)
    check_shared(HERE, pack, inspected, validate_output)
    extra = pack["supplementary"]
    for m, row in extra["records"].items():
        require(m in pack["local_replays"] and m in inspected, f"{m} supplementary replay")
        require(row["source"] == pack["sources"][m]["sha256"], f"{m} restored source")
        require(row["expected"] and all(re.fullmatch(r"[a-f0-9]{64}", v)
                                         for v in row["expected"]), f"{m} earlier object reference")
    extra_names = [m for k in extra["scans"] for m in pack["audits"][k]["targets"]]
    required = {m for m, r in extra["records"].items() if not r["prior_audit"]}
    require(len(extra_names) == len(required) and set(extra_names) == required,
            "supplementary declaration scans")
    verify_exact(HERE, pack)
    verify_geometry(HERE, pack, sources)
    return pack, order, sources


def execute(command, cwd, env):
    p = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = p.stdout.decode("utf8", "replace").replace("\r\n", "\n")
    require(p.returncode == 0, f"{command} exited {p.returncode}\n{text[-3000:]}")
    validate_output(text)
    return text


def kernel_plan(pack, order):
    census = {k: counts for a in pack["audits"].values() for k, counts in a["counts"].items()}
    # A broad prefix gives leanchecker many simultaneous imports. Use exact
    # module names and skip only audited declaration-free import files.
    checked = set()
    for mod in sorted(order, key=lambda m: m.count(".")):
        if mod in checked or census.get(mod) == [0, 0]:
            continue
        group = [m for m in order if m == mod or m.startswith(mod + ".")]
        yield mod, group
        checked.update(group)
    require(all(m in checked or census.get(m) == [0, 0] for m in order), "missing independent replay")


def rebuild(root, pack, order, sources, packages, target):
    lock = root / "StructureCompetition/Lean"
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(name, None)
    require(LEAN in execute(["lean", "--version"], lock, env), "wrong Lean binary")
    prefix = Path(execute(["lean", "--print-prefix"], lock, env).strip())
    binary = prefix / "bin"
    libs = [target]
    for name, pin in pack["pins"].items():
        dep = packages / name
        require(execute(["git", "rev-parse", "HEAD"], dep, env).strip() == pin, name)
        require(not execute(["git", "status", "--porcelain", "-uno"], dep, env).strip(), name)
        lib = dep / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    env["LEAN_SYSROOT"] = str(prefix)
    for i, mod in enumerate(order, 1):
        print(f"{i}/{len(order)} {mod}", flush=True)
        path = module_path(mod)
        (target / path).parent.mkdir(exist_ok=True, parents=True)
        (target / path).write_bytes(sources[mod])
        stack = pack["worker_stack_kib"].get(mod)
        resource = [f"--tstack={stack}"] if stack is not None else []
        text = execute([binary / "lean", *FLAGS, *resource, "-o", path.with_suffix(".olean"), path], target, env)
        if mod in pack["local_replays"]:
            require(validate_output(text) == pack["local_replays"][mod]["reports"], f"{mod} report count")
    for name, item in pack["audits"].items():
        module = "Ch4Audit." + name
        path = module_path(module)
        (target / path).parent.mkdir(exist_ok=True, parents=True)
        (target / path).write_bytes(data(HERE / "Evidence" / path.name))
        text = execute([binary / "lean", *FLAGS, "-o", path.with_suffix(".olean"), path], target, env)
        checked = execute([binary / "leanchecker", "-v", module], target, env)
        require(checked.splitlines() == ["replaying " + module], f"{name} audit replay")
        require(audit(text, item["targets"]) == item["counts"], f"{name} new inspection")
    for mod, expected in kernel_plan(pack, order):
        print(f"Independent kernel replay of {mod}", flush=True)
        text = execute([binary / "leanchecker", "-v", mod], target, env)
        actual = re.findall(r"^replaying (\S+)$", text, re.M)
        require(sorted(actual) == sorted(expected), f"{mod} incomplete independent replay")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=HERE.parent.parent)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--chapter-source", type=Path, help="compare the first edition chapter-04.tex")
    parser.add_argument("--packages", type=Path)
    args = parser.parse_args()
    root = args.repository.resolve()
    pack, order, sources = load_packet(root)
    total = sum(c[0] for v in pack["audits"].values() for c in v["counts"].values())
    print(f"Verified {len(order)} sources, {len(pack['local_replays'])} local kernel records "
          f"and {total} declaration reports.")
    if args.chapter_source:
        edition = read(HERE / "Evidence" / "statements.json")
        require(digest(data(args.chapter_source)) == edition["chapter04_tex"], "book source mismatch")
        print("Verified the published Chapter 4 source used for the line references.")
    if args.build:
        packages = args.packages or root / "StructureCompetition/Lean/.lake/packages"
        with tempfile.TemporaryDirectory(prefix="chapter04-") as td:
            rebuild(root, pack, order, sources, packages.resolve(), Path(td).resolve())
        print("Full source rebuild and kernel replay passed.")


if __name__ == "__main__":
    main()

