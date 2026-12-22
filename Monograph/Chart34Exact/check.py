"""Rebuild the chart and its four Extensions imports against a verified core."""

from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

import chart34

HERE = Path(__file__).resolve().parent
EXT = HERE.parent / "Extensions"
CORE = HERE.parent / "Legacy4371"
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("extensions_check", EXT / "check.py")
ext = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ext)
base = ext.base
require = base.require
AUDIT = "Chart34Exact.Audit"
ROOT = "Chart34Exact.Main"
HEAVY = {"Extensions.MultiplicationRank", "Chart34Exact.Sample", AUDIT}
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)$", re.M)
EXT_SNAPSHOT = "1751021eb809241104698ed18dc1e690f37560d5"
CORE_PIN = "987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c"
EXT_PIN = "1f6ad7af95c526ac9a63fa87418c6719cf5148a5d932feadef5417e76e73bf9f"
RESEARCH = {
    "README.md": "ac3b5c378ec97420f1ce51045408cea807cff182",
    "jacobian32.py": "58d15ff8b1ba91cecb56c457533995037c859aff",
    "sample_check.py": "c56ba44be1b63cee5b9d5e47b7db0c99a9d22c7d",
}


def aggregate(hashes):
    return sha256(json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def source_hashes(directory):
    return {p.name: base.source_hash(p) for p in sorted(directory.iterdir())
            if p.is_file() and p.suffix in (".lean", ".py")}


def core_environment(build):
    files = list(base.sources().values())
    for rel in files:
        obj = build / ".lake/build/lib/lean" / rel.with_suffix(".olean")
        require(obj.is_file(), f"missing compiled core object: {rel}")
    files += [Path(p) for p in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "verify.py")]
    hashes = {p.as_posix(): base.source_hash(CORE / p) for p in files}
    require(aggregate(hashes) == CORE_PIN, "unexpected Legacy4371 source bundle")
    for p in files:
        require(base.source_hash(build / p) == hashes[p.as_posix()], f"core source drift: {p}")
    env = dict(base.ENV, LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH", None)
    lean_path = base.run(build, ["lake", "env", "printenv", "LEAN_PATH"], env=env).strip()
    paths = [Path(p).resolve() for p in lean_path.split(os.pathsep)]
    require((build / ".lake/build/lib/lean").resolve() in paths, "missing core LEAN_PATH")
    bin_dir = paths[-1].parents[1] / "bin"
    require((bin_dir / "lean").is_file() and (bin_dir / "leanchecker").is_file(),
            f"Lean tools not found at {bin_dir}")
    return dict(env, PATH=str(bin_dir) + os.pathsep + env["PATH"], LEAN_PATH=lean_path)


def check_upstream():
    sources = source_hashes(EXT)
    require(aggregate(sources) == EXT_PIN, "Extensions sources differ from pinned revision")
    upstream, _ = ext.graph()
    record = json.loads(base.read(EXT / "AUDIT.json"))
    require(record["sha256"] == ext.fingerprint(upstream) and
            record["check_script_sha256"] == sources["check.py"] and
            record["replayed"] == sorted(upstream) and record["trust"] == 0 and
            record["core_source_sha256"] == CORE_PIN, "Extensions record differs")
    return upstream, sources


def graph(upstream):
    local = {"Chart34Exact." + p.stem: p for p in sorted(HERE.glob("*.lean"))}
    inputs = upstream | local
    deps = {}
    todo = [ROOT]
    while todo:
        m = todo.pop()
        if m in deps:
            continue
        src = base.read(inputs[m]).decode()
        require(not base.FORBIDDEN.search(src), f"forbidden construction: {m}")
        deps[m] = {x for x in IMPORT.findall(src) if x.startswith(("Extensions.", "Chart34Exact."))}
        require(deps[m] <= set(inputs), f"missing import in {m}")
        todo.extend(deps[m])
    require(set(deps) & set(local) == set(local)-{AUDIT}, "unreachable proof module")
    require(set(deps) & set(upstream) == {"Extensions."+m for m in
            ("Chart34", "MultiplicationRank", "MultiplicationOpen", "Neighborhood")},
            "unexpected Extensions closure")
    src = base.read(inputs[AUDIT]).decode()
    require(not base.FORBIDDEN.search(src) and not list(base.named(inputs[AUDIT])),
            "unexpected audit content")
    imports = re.findall(r"^import all ([\w.]+)$", src, re.M)
    require(sorted(imports) == sorted(deps), "incomplete module audit")
    deps[AUDIT] = set(imports)
    return {m: inputs[m] for m in deps}, list(TopologicalSorter(deps).static_order())


def check_input_arrays():
    # The input_data theorem and Extensions' amodel prove these literal
    # arrays equal the original chart parameters, columns and derivatives.
    text = base.read(HERE / "Weights.lean").decode()
    data = [list(map(int, v.split(","))) for v in re.findall(r"!\[([\d,]+)\]", text)]
    require(data == [list(chart34.SAMPLE), chart34.ACTIVE], "point or column order differs")
    text = base.read(EXT / "MultiplicationRank.lean").decode()
    rows = re.findall(r"^private def a(\d+) .*?!\[([\d,]+)\]$", text, re.M)
    require([(int(i), list(map(int, row.split(",")))) for i, row in rows]
            == list(enumerate(chart34.differences())), "finite differences differ from Lean")
    order = re.findall(r"^private def a : M := !\[([^\]]+)\]$", text, re.M)
    require(order == [",".join(f"a{i}" for i in range(33))], "sample row order differs")


def inspect(out, files):
    decls, named = ext.check_output(out, {m: p for m, p in files.items() if m != AUDIT})
    original = base.read(EXT / "DECLARATIONS.tsv").decode().splitlines()
    selected = [s for s in original[1:] if s.split("\t")[0] in files]
    require([s for s in named[1:] if s.startswith("Extensions.")] == selected,
            "a rebuilt upstream proof differs from the pinned declaration record")
    check_input_arrays()
    return decls, named


def verify(work, core, lock):
    initial = source_hashes(HERE)
    upstream, upstream_hashes = check_upstream()
    files, order = graph(upstream)
    numbers = chart34.verify()
    env = core_environment(core)
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    version = base.run(work, ["lean", "--version"], env=env)
    require("version 4.37.1," in version and base.LEAN in version, "unexpected Lean version")
    prefix = ["flock", str(lock)] if lock else []
    for m in order:
        src = Path(*m.split(".")).with_suffix(".lean")
        (work / src.parent).mkdir(exist_ok=True)
        shutil.copyfile(files[m], work / src)
        print("Checking", m, flush=True)
        cmd = ["lean", "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "-o", str(src.with_suffix(".olean")), str(src)]
        out = base.run(work, (prefix if m in HEAVY else []) + cmd, env=env)
        if m == AUDIT:
            decls, proofs = inspect(out, files)
        else:
            require(not out.strip(), f"unexpected compiler output in {m}: {out[:300]}")

    replayed = []
    for m in order:
        print("Replaying", m, flush=True)
        raw = base.run(work, prefix + ["leanchecker", "-v", m], env=env)
        found = re.findall(r"^replaying (\S+)$", raw, re.M)
        require(found == [m], f"unexpected replay coverage for {m}: {found}")
        replayed.extend(found)
    require(sorted(replayed) == sorted(files), "incomplete replay")
    require(source_hashes(HERE) == initial and source_hashes(EXT) == upstream_hashes, "source drift")
    for m, path in files.items():
        require(base.source_hash(work / m.split(".")[0] / path.name) == base.source_hash(path),
                f"changed copy at {m}")
    local = [n for n in replayed if n.startswith("Chart34Exact.")]
    selected = [n for n in replayed if n.startswith("Extensions.")]
    n_local = sum(r["module"] in local for r in decls)
    p_local = sum(line.startswith("Chart34Exact.") for line in proofs)
    snapshot = dict(research_snapshot=base.PIN, research_blobs=RESEARCH,
                    lean=base.LEAN, mathlib=base.MATHLIB, core_source_sha256=CORE_PIN,
                    extensions_snapshot=EXT_SNAPSHOT, extensions_source_sha256=EXT_PIN,
                    extensions_sources=upstream_hashes, sources=initial, source_sha256=aggregate(initial),
                    replayed=sorted(replayed), local_replayed=sorted(local),
                    extensions_replayed=sorted(selected), trust=0, compiler_threads=1,
                    replay_threads=1, replay_batch_size=1, print_axioms=len(decls),
                    named_proofs=len(proofs)-1, local_declarations=n_local, local_proofs=p_local,
                    axioms=sorted({ax for r in decls for ax in r["axioms"]}), recalculation=numbers)
    print(f"{len(local)} new and {len(selected)} upstream modules, {len(decls)} declarations "
          f"({n_local} new), {len(proofs)-1} named proofs ({p_local} new).", flush=True)
    return {"AUDIT.json": json.dumps(snapshot, indent=2, sort_keys=True, ensure_ascii=False)+"\n",
            "DECLARATIONS.tsv": "\n".join(proofs)+"\n"}, decls


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core-build", type=Path, required=True, help="verified Legacy4371 build")
    p.add_argument("--research", type=Path, help="also compare the three original research files")
    p.add_argument("--build-dir", type=Path, help="retain the new objects in an empty directory")
    p.add_argument("--replay-lock", type=Path, help="share this flock for heavy modules and replays")
    p.add_argument("--record", action="store_true", help="write audit snapshots")
    p.add_argument("--report", type=Path, help="save full declaration dependencies separately")
    args = p.parse_args()
    core = args.core_build.resolve(strict=True)
    lock = args.replay_lock.resolve() if args.replay_lock else None
    if args.research:
        for name, blob in RESEARCH.items():
            require(base.git_blob(args.research / name) == blob, f"research file changed: {name}")
    if args.build_dir:
        work = args.build_dir.resolve()
        work.mkdir(parents=True, exist_ok=True)
        require(not any(work.iterdir()), "choose an empty build directory")
        result, decls = verify(work, core, lock)
    else:
        with tempfile.TemporaryDirectory(prefix="chart34-") as tmp:
            result, decls = verify(Path(tmp).resolve(), core, lock)
    for name, text in result.items():
        if args.record:
            (HERE / name).write_bytes(text.encode("utf-8"))
        else:
            require(base.read(HERE / name) == text.encode("utf-8"), f"{name} differs")
    if args.report:
        args.report.write_text(json.dumps(decls, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
