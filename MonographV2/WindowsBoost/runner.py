"""Build a pinned subset in native Windows format and replay its checked modules.

All products go into fresh folders outside the checkout. A validated transcript
and the compiler output are separate products. A partial build has no receipt.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

GROUPS = {
    "corners": ("CF236", "CF249", "NW226", "NW238"),
    "upper": ("NW252", "CF002"),
    "cubic": ("CF003",),
    "split": ("NW028", "NW041", "NW020"),
}
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
FLAGS = ["-j1", "--trust=0", "-DwarningAsError=true",
         "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
VERSION = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
ROOT = Path(__file__).resolve().parents[2]


def require(value, message):
    if not value:
        raise ValueError(message)


def file_hash(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def canonical(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def save(p, data):
    with p.open("xb") as f:
        f.write(canonical(data))


def module_path(name, ext):
    require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", name), "module")
    require(ext in (*SUFFIXES, ".lean"), "extension")
    return Path(*name.split(".")).with_suffix(ext)


def inputs(path):
    raw = path.read_bytes().decode("utf8")
    require(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\bnative_decide\b", raw),
            "unsupported proof input")
    return list(dict.fromkeys(re.findall(
        r"(?m)^[ \t]*(?:(?:public|private|meta) +)*import +(?:all +)?([\w.]+)", raw)))


def validate_files(source, cases, order):
    require(order and len(order) == len(set(order)), "source order")
    seen, local, roots, external = set(), set(order), {}, set()
    for name in order:
        p = source / module_path(name, ".lean")
        require(p.resolve().is_relative_to(source.resolve()) and not p.is_symlink(), "source path")
        for dep in inputs(p):
            if dep in local:
                require(dep in seen, f"dependency order at {name}")
            else:
                require(dep.startswith(("Mathlib.", "Lean.", "Init.", "Std.")) or
                        dep in ("Mathlib", "Lean", "Init", "Std"), "missing local import " + dep)
                external.add(dep)
        roots[name] = file_hash(p)
        seen.add(name)
    require(all(case + ".Final" in seen for case in cases), "missing final module")
    return roots, sorted(external)


def run_native(exe, arguments, wd, env, output, timeout=1500):
    cmd = [str(exe), *map(str, arguments)]
    start = time.monotonic()
    with output.open("xb") as out:
        p = subprocess.run(cmd, cwd=wd, env=env, stdin=subprocess.DEVNULL,
                           stdout=out, stderr=subprocess.STDOUT, timeout=timeout, check=False)
    dt = round(time.monotonic() - start, 3)
    value = output.read_text(encoding="utf8")
    if p.returncode:
        for line in value.splitlines()[:15]:
            print(line[:240], flush=True)
        raise RuntimeError(f"{output.name} failed with exit {p.returncode}")
    require(not re.search(r"\b(?:sorryAx|panic)\b", value, re.I), "invalid output")
    return dict(command=cmd, log=file_hash(output), exit=0, elapsed=dt, run_seconds=dt)


def imported(search, name):
    rel = module_path(name, ".olean")
    for home in search:
        candidate = home / rel
        if candidate.is_file():
            return candidate
    raise FileNotFoundError(name)

def identity(bin_dir):
    version = subprocess.check_output([bin_dir / "lean.exe", "--version"],
                                      text=True, encoding="utf8").strip()
    require("version 4.37.1," in version and "windows" in version and VERSION in version,
            "native Lean 4.37.1 required")
    ml = Path(".lake/packages/mathlib")
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ml, text=True).strip()
    require(rev == MATHLIB, "mathlib revision")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(re.fullmatch("[0-9a-f]{40}", head), "bad Git revision")
    if os.environ.get("GITHUB_ACTIONS") == "true":
        require(os.environ["GITHUB_SHA"] == head, "working tree commit")
    binaries = (bin_dir / "lean.exe", bin_dir / "leanchecker.exe",
                bin_dir.parent / "lib/lean/LeanChecker.olean")
    require([file_hash(p) for p in binaries] == [
        "9f17e82cc15a9b041196ed12899cee65db0791847a3777fbe1953d1aebaf7c9c",
        "b3f36e63e548d8c673685ac63af585297ecb6de336cb326ab2300122a48c6253",
        "76ce36adce4033272a401fc6e316826b2ae1d7e48ea0d6213e85acf07b316118",
    ], "compiler or checker identity")
    return {"compiler": version, "lean": file_hash(bin_dir / "lean.exe"),
            "checker": file_hash(bin_dir / "leanchecker.exe"),
            "checker_object": file_hash(bin_dir.parent / "lib/lean/LeanChecker.olean"),
            "mathlib": rev, "head": head, "runner": file_hash(Path(__file__)),
            "extractor": file_hash(Path(__file__).with_name("extract.py"))}


def build(root, group, bin_dir, ident, paths):
    import extract
    cases = GROUPS[group]
    source = root / "src"
    out = root / "compiled"
    objects, logs = out / "obj", out / "log"
    require(not root.exists(), "a new build directory is required")
    root.mkdir()
    objects.mkdir(parents=True)
    logs.mkdir()
    plan = extract.restore(ROOT, ",".join(cases), source)
    packages = json.loads(Path("lake-manifest.json").read_bytes())["packages"]
    require({p["name"]: p["rev"] for p in packages} == plan["packages"], "package revisions")
    order = plan["order"]
    hashes, external = validate_files(source, cases, order)
    require(hashes == plan["hashes"], "source identity mismatch")
    search = [objects, *paths]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(bin_dir.parent),
               LEAN_PATH=os.pathsep.join(map(str, search)))
    shared = {m: file_hash(imported(paths, m)) for m in external}
    records = {}
    for i, name in enumerate(order, 1):
        f = source / module_path(name, ".lean")
        o = objects / module_path(name, ".olean")
        o.parent.mkdir(exist_ok=True, parents=True)
        log = logs / (name + ".log")
        ds = {d: file_hash(imported(search, d)) for d in inputs(f)}
        require(file_hash(f) == hashes[name], "source changed")
        result = run_native(bin_dir / "lean.exe",
                            [*FLAGS, "-R", ".", "-o", o, f.relative_to(source)], source, env, log)
        require(file_hash(f) == hashes[name], "source changed after Lean")
        require(all(file_hash(imported(search, d)) == h for d, h in ds.items()), "changed parent")
        files = {suffix: file_hash(objects / module_path(name, suffix)) for suffix in SUFFIXES
                 if (objects / module_path(name, suffix)).is_file()}
        require(".olean" in files, "no compiler output")
        receipt = logs / (name + ".strict.json")
        save(receipt, dict(module=name, source=hashes[name], object=files[".olean"],
                           files=files, deps=ds, sysroot=env["LEAN_SYSROOT"],
                           lean_path=env["LEAN_PATH"], origin=ident, **result))
        records[name] = file_hash(receipt)
        print(f"checked {i}/{len(order)} {name} {result['elapsed']}s", flush=True)
    require(shared == {m: file_hash(imported(paths, m)) for m in external}, "library drift")
    data = dict(version=1, group=group, cases=list(cases), identity=ident, packages=plan["packages"],
                order=order, external=shared, strict=records, sources=hashes)
    save(out / "Index.json", data)
    print("COMPILED", group, len(records), file_hash(out / "Index.json"), flush=True)


def replay(root, group, bin_dir, ident, paths):
    out = root / "compiled"
    index = json.loads((out / "Index.json").read_bytes())
    order = index["order"]
    require(index["identity"] == ident and index["group"] == group, "wrong build")
    objects, logs = out / "obj", out / "log"
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(bin_dir.parent),
               LEAN_PATH=os.pathsep.join(map(str, [objects, *paths])))
    dest = root / "replayed"
    dest.mkdir()
    manifest = {}
    for name in order:
        receipt = logs / (name + ".strict.json")
        require(file_hash(receipt) == index["strict"][name], "changed receipt")
        row = json.loads(receipt.read_bytes())
        require(row["source"] == file_hash(root / "src" / module_path(name, ".lean")), "changed source")
        require(all(file_hash(objects / module_path(name, e)) == h
                    for e, h in row["files"].items()), "changed compiler output")
        require(file_hash(logs / (name + ".log")) == row["log"], "changed transcript")
    for unit in index["cases"]:
        packages = [name for name in order if name.split(".")[0] == unit]
        require(packages and packages[-1] == unit + ".Final", "terminal missing")
        for i in range(0, len(packages) - 1, 3):
            replay_group(packages[i:min(i+3, len(packages)-1)], dest, bin_dir, env, objects,
                         manifest, index)
        replay_group([packages[-1]], dest, bin_dir, env, objects, manifest, index)
    targets = [m for m in order if m.split(".")[0] in GROUPS[group]]
    require(sorted(targets) == sorted(manifest), "incomplete kernel check")
    save(dest / "Index.json", dict(identity=ident, build=file_hash(out / "Index.json"),
                                   group=group, checked=manifest))
    print("REPLAYED", group, len(targets), file_hash(dest / "Index.json"), flush=True)

def replay_group(names, dest, bin_dir, env, objects, manifest, index):
    require(1 <= len(names) <= 3 and not set(manifest).intersection(names), "repeated group")
    tag = "Native_" + hashlib.sha256("|".join(names).encode()).hexdigest()[:24]
    out = dest / (tag + ".kernel.log")
    result = run_native(bin_dir / "leanchecker.exe", ["-v", *names], objects, env, out)
    seen = re.findall(r"(?m)^replaying (\S+)", out.read_text("utf8"))
    require(sorted(seen) == sorted(names), "checker did not visit exactly the requested modules")
    receipt = dest / (tag + ".kernel.json")
    save(receipt, dict(origin=index["identity"], strict={n: index["strict"][n] for n in names},
                       sysroot=env["LEAN_SYSROOT"], lean_path=env["LEAN_PATH"], **result))
    for n in names:
        manifest[n] = [tag, file_hash(receipt)]
    print(f"replayed {names} {result['elapsed']}s", flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("operation", choices=["build", "replay", "inspect"])
    p.add_argument("group", choices=sorted(GROUPS))
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if args.operation == "inspect":
        import extract
        q = extract.check(ROOT, ",".join(GROUPS[args.group]))
        print("SOURCE ONLY", args.group, len(q["order"]))
        return
    require(os.name == "nt" and sys.version_info >= (3, 11), "Windows and Python 3.11 or later required")
    require(args.output and args.output.is_absolute(), "use an absolute output path")
    root = args.output.resolve()
    require(not root.is_relative_to(ROOT), "choose a location outside the repository")
    require(os.environ.get("LEAN_SYSROOT") and os.environ.get("LEAN_PATH"), "use lake env")
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    bin_dir = Path(os.environ["LEAN_SYSROOT"]).resolve() / "bin"
    ident = identity(bin_dir)
    action = build if args.operation == "build" else replay
    action(root, args.group, bin_dir, ident, paths)


if __name__ == "__main__":
    main()
