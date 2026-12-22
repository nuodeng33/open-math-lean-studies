"""Rebuild the legacy port and replay its declarations under Lean 4.37.1."""
from __future__ import annotations

import argparse
from contextlib import nullcontext
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "084c682fdabdd61b3dacb44b6bfecb195a22f322"
TREE = "6e996dd0fe31e449994d1fc7e078f471beb252dc"
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
LOCK = "73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4"
LAKE = "5bad4b9888452e6d9d671e1ea7a928d256b19f33acd3d37642004c2d85faf0bf"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe|extern|"
    r"debug\.skipKernelTC|ofReduceBool|ofReduceNat|trustCompiler)\b|decide\s+\+native")
NAMED = re.compile(r"^(?:@\[.*?\]\s*)?(?:private |protected )?(?:lemma|theorem)\s+([^\s(:{]+)")
PRINTED = re.compile(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
ENV = dict(os.environ, LEAN_NUM_THREADS="2")
ROOT_MOD = "Legacy4371"
AUDIT_MOD = "LegacyAxioms"
NEW = {
    "MatrixCertificates.Degree30Manuscript",
    "MatrixCertificates.Degree32RankWitness",
    "MatrixCertificates.RationalSixCharts",
    "MatrixCertificates.RationalHighObstruction",
    "MatrixCertificates.DegreeSixAlgebraic",
    "MatrixCertificates.ClosureModels",
}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def read(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def source_hash(path):
    return hashlib.sha256(read(path)).hexdigest()


def git_blob(path):
    b = read(path)
    return hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()


def run(cwd, args, *, env=ENV):
    p = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding="utf-8", env=env)
    require(p.returncode == 0, f"{args} returned {p.returncode}\n{p.stdout[-5500:]}")
    diag = re.search(r"(^|\s)(?:warning|error)(?:\([^)]*\))?:|\bPANIC\b", p.stdout)
    require(diag is None, f"{args} diagnostics\n" + (p.stdout[diag.start():][:1500] if diag else ""))
    return p.stdout


def sources():
    files = [*ROOT.glob("*.lean"), *(ROOT / "MatrixCertificates").rglob("*.lean")]
    modules = {".".join(f.relative_to(ROOT).with_suffix("").parts): f.relative_to(ROOT) for f in files}
    for f in files:
        text = read(f).decode()
        bad = FORBIDDEN.search(text)
        require(bad is None, f"{f} forbidden construction {bad}")
    require(source_hash(ROOT / "lake-manifest.json") == LOCK, "unexpected dependency lock")
    require(source_hash(ROOT / "lakefile.toml") == LAKE, "unexpected build flags")
    require(read(ROOT / "lean-toolchain").strip() == b"leanprover/lean4:v4.37.1", "toolchain")
    audit = (ROOT / modules[AUDIT_MOD]).read_text(encoding="utf-8")
    imports = re.findall(r"^import all ([\w.]+)$", audit, re.M)
    require(sorted(imports) == sorted(set(modules) - {AUDIT_MOD}), "audit imports incomplete")
    return modules


def check_pins(work):
    manifest = json.loads(read(work / "lake-manifest.json"))
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(pins["mathlib"] == MATHLIB, "mathlib revision")
    for package, rev in pins.items():
        pkg = work / ".lake/packages" / package
        require(run(pkg, ["git", "rev-parse", "HEAD"]).strip() == rev, f"{package} revision")
        require(not run(pkg, ["git", "status", "--porcelain", "--untracked-files=no"]).strip(),
                f"tracked changes in {package}")


def named(path):
    pairs = []
    for i, line in enumerate(read(path).decode().splitlines(), 1):
        m = NAMED.match(line)
        if m:
            pairs.append((i, m.group(1)))
    return pairs


def proof_header(lines, start):
    """Text audit for these ports only. Does not infer implicit parameters or compare Lean types."""
    chars = []
    depth = 0
    for line in lines[start - 1:]:
        for pos, char in enumerate(line):
            if line.startswith("--", pos):
                break
            if not depth and line.startswith(":=", pos):
                return " ".join("".join(chars).split())
            depth += int(char in "([{⟨⦃") - int(char in ")]}⟩⦄")
            chars.append(char)
        chars.append(" ")
    raise RuntimeError(f"unterminated proof header on line {start}")


def check_headers(source, port, pairs):
    if not pairs:
        return
    left = read(source).decode().splitlines()
    right = read(port).decode().splitlines()
    for new, old in pairs.items():
        a, b = proof_header(left, old), proof_header(right, new)
        # A private helper now serves two separate Taylor modules.
        if port.stem == "MultiplicationCubicTail" and a.startswith("private theorem affine_input "):
            a = a.removeprefix("private ")
        if port.stem == "MultiplicationSmallTrees":
            b = b.replace("(_size :", "(size :")
        if port.stem == "MultiplicationUpper" and a.startswith("private theorem recursive "):
            for binder in ("high", "comp", "cap", "prev", "budget"):
                b = b.replace(f"(_{binder} :", f"({binder} :")
        require(a == b, f"proof header changed: {port.name}:{new}")


def inspect_output(out, modules, originals):
    expected = {k: int(n) for k, n in re.findall(r"^MODULE (\S+) (\d+)$", out, re.M)}
    require(set(expected) == set(modules) - {AUDIT_MOD}, "incomplete module coverage")
    rows = [json.loads(l[5:]) for l in out.splitlines() if l.startswith("DECL ")]
    require(Counter(r["module"] for r in rows) == Counter(expected), "declaration count")
    prints = PRINTED.findall(out)
    require(len(prints) == len(rows) > 0, "incomplete #print axioms output")
    require(len({(r["module"], r["name"]) for r in rows}) == len(rows), "duplicate declaration")
    for r, (n, raw) in zip(rows, prints):
        axs = sorted(a.strip() for a in raw.split(",") if a.strip())
        require(n == r["name"] and axs == sorted(r["axioms"]) and set(axs) <= ALLOWED,
                f"bad dependencies for {r['name']}: {n} {axs}")
    catalog = []
    provenance = {}
    for mod, f in sorted(modules.items()):
        if mod in (AUDIT_MOD, ROOT_MOD):
            continue
        source = originals / f
        after = named(ROOT / f)
        if mod in NEW:
            before = []
        else:
            before = named(source)
            provenance[f.as_posix()] = {"git_blob": git_blob(source), "constants": expected[mod]}
        ported = [(line, name) for line, name in after
                  if not (mod in NEW
                          or re.fullmatch(r"manuscript_row(?:[0-9]|[12][0-9]|30)", name))]
        require([x[1] for x in before] == [x[1] for x in ported], f"named proof list changed: {f}")
        original_line = {new: old for (old, _), (new, _) in zip(before, ported)}
        check_headers(source, ROOT / f, original_line)
        for new, short in after:
            old = original_line.get(new, "-")
            hits = [r for r in rows if r["module"] == mod and r["line"] == new and r["theorem"]
                    and (r["name"] == short or r["name"].endswith("." + short))]
            require(len(hits) == 1, f"{f}:{new} {short}: {len(hits)} matches")
            r = hits[0]
            catalog.append([mod, str(old), str(new), r["name"], ",".join(r["axioms"]) or "-",
                            ",".join(r["uses"]) or "-"])
    return rows, provenance, catalog


def small_batches(modules):
    """Keep memory-heavy kernel certificates out of the regular parallel build."""
    ordered = sorted(modules)
    degree = "MatrixCertificates.MultiplicationDegree"
    if degree in modules:
        yield [degree]
    for pattern in (r"MultiplicationThirtyRows[.]R[0-9]+", r"MultiplicationThirtyBounds[0-3]",
                    r"Rank32Cert[0-9]+", r"BoundaryChecks[0-3]", r"CubicChecks[0-3]",
                    r"Taylor32Checks[0-3]"):
        paired = [m for m in ordered if re.search(pattern + "$", m)]
        for i in range(0, len(paired), 2):
            yield paired[i:i+2]


def verify(work, originals, modules, paths):
    initial = {f.as_posix(): source_hash(ROOT / f) for f in paths}
    for f in paths:
        (work / f).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / f, work / f)
    version = run(work, ["lean", "--version"])
    require("version 4.37.1," in version and LEAN in version, "compiler version")
    check_pins(work)
    for chunk in small_batches(modules):
        print("Building", *chunk, flush=True)
        run(work, ["lake", "build", *chunk])
    print(run(work, ["lake", "build"]).splitlines()[-1], flush=True)
    out = run(work, ["lake", "env", "lean", "--trust=0", "LegacyAxioms.lean",
                     "-o", ".lake/build/lib/lean/LegacyAxioms.olean"])
    rows, origins, named_rows = inspect_output(out, modules, originals)
    print(f"{len(rows)} declarations checked, {len(named_rows)} named proofs.", flush=True)
    # Limit the lifetime of each replay process, especially for large arithmetic proofs.
    actual = []
    for start in range(0, len(modules), 8):
        group = sorted(modules)[start:start + 8]
        print("Replaying", group[0], "through", group[-1], flush=True)
        replay = run(work, ["lake", "env", "leanchecker", "-v", *group])
        actual.extend(re.findall(r"^replaying (\S+)$", replay, re.M))
    actual.sort()
    require(actual == sorted(modules), f"replay mismatch {set(modules) ^ set(actual)}")
    print(f"Replayed {len(actual)} modules.", flush=True)
    check_pins(work)
    for f in paths:
        require(source_hash(work / f) == source_hash(ROOT / f) == initial[f.as_posix()],
                f"source changed during verification: {f}")
    payload = {
        "source_commit": PIN, "matrix_formal_tree": TREE,
        "legacy": origins, "additions": [r[3] for r in named_rows if r[1] == "-"],
        "lean": LEAN, "mathlib": MATHLIB, "trust": 0,
        "replayed": actual, "sha256": initial, "print_axioms": len(rows),
        "named_proofs": len(named_rows), "axioms": sorted({a for r in rows for a in r["axioms"]})}
    tsv = ["module\toriginal_line\tported_line\tdeclaration\taxioms\tdirect_local_constants"]
    tsv += ["\t".join(r) for r in named_rows]
    return {"AUDIT.json": json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
            "DECLARATIONS.tsv": "\n".join(tsv) + "\n"}, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages")
    parser.add_argument("--originals", type=Path, default=ROOT.parents[1] / "MatrixFormal")
    parser.add_argument("--build-dir", type=Path, help="keep artifacts in an empty directory")
    parser.add_argument("--report", type=Path, help="also save all generated constants and dependencies")
    parser.add_argument("--record", action="store_true", help="refresh audit files after a new port")
    args = parser.parse_args()
    modules = sources()
    paths = [*modules.values(), *(Path(f) for f in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py"))]
    if args.build_dir is not None:
        args.build_dir.mkdir(parents=True, exist_ok=True)
        require(not any(args.build_dir.iterdir()), "--build-dir must be empty")
    directory = (nullcontext(args.build_dir) if args.build_dir else
                 tempfile.TemporaryDirectory(prefix="legacy4371-"))
    with directory as tmp:
        work = Path(tmp).resolve()
        (work / ".lake").mkdir()
        (work / ".lake/packages").symlink_to(args.packages.resolve(strict=True), target_is_directory=True)
        result, rows = verify(work, args.originals.resolve(strict=True), modules, paths)
    for filename, data in result.items():
        path = ROOT / filename
        if args.record:
            path.write_bytes(data.encode())
        else:
            require(read(path) == data.encode(), f"audit file mismatch: {filename}")
    if args.report:
        args.report.write_text(json.dumps(rows, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
    print("Verified source provenance, lock, build, axioms and replay.", flush=True)


if __name__ == "__main__":
    main()
