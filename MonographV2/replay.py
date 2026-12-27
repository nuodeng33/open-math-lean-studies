"""Inspect a monograph checkpoint, or rebuild it in an empty output directory."""
from __future__ import annotations

from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LOCK = ROOT / "StructureCompetition/Lean"
VENDOR = ROOT / "Monograph/Legacy4371"
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-R", "."]
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)[ \t]*(?:--.*)?$", re.M)
IMPORT_BRIDGES = {"KhanBounds.NormalizeCore": "KhanBounds.Normalize",
                  "KhanBounds.TrackCore": "KhanBounds.Track",
                  "KhanSieve.RepeatBoundActualCore": "KhanSieve.RepeatBound"}
LOCAL = {"JetWords", "ActualClassification", "Ch6Upper", "WeightedDilation", "WeightedCoverage", "WeightedBoxes",
         "BoxFixedPoint", "JointBoxResidual", "SixNormalizedJoint", "SevenRectangles",
         "VolumeSections", "VolumeCDF", "SixRadius", "SixGammaLaw", "SixLayercake",
         "SixMomentPieces", "SixBadSection", "SixSmallMoment", "SixMomentIntegral",
         "SixOuterIntegral", "SixBadRegion", "SixLayercakeSplit", "SixOuterTotal",
         "SixTailSwap", "SixMomentAssembly", "SixFreeProbability",
         "SevenVolumeArithmetic", "SevenVolumeWeightedAbstract", "SevenVolumeSum24",
         "SevenVolumeLossBridge", "SevenVolumeWeightedGroup1", "SevenVolumeWeightedGroup2",
         "SevenVolumeWeightedGroup3", "SevenVolumeWeightedGroup4", "SevenVolumeTotalSplit",
         "VolumeGrid"}
LOCAL |= {p.stem for p in (HERE / "Lean").glob("*.lean")}
THIRD_PARTY = {"FixedPointTheorems"}
EXTERNAL = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Qq", "Aesop"}


def require(ok, where):
    if not ok:
        raise ValueError(str(where))


def contents(file):
    return file.read_bytes().replace(b"\r\n", b"\n")


def sha(buf):
    return hashlib.sha256(buf).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def file_for(mod):
    parts = mod.split(".")
    require(all(p.isidentifier() for p in parts), mod)
    return Path(*parts).with_suffix(".lean")


def source_for(module):
    family = module.split(".", 1)[0]
    if module in IMPORT_BRIDGES or family in LOCAL | THIRD_PARTY:
        return HERE / "Lean" / file_for(module)
    if family == "CutRanks" or family.startswith("Prefix"):
        return HERE / "Chapter05/PrefixEight/src" / file_for(module)
    base = {"StructureCompetition": LOCK, "LocalConvexity": ROOT / "Monograph/Lean",
            "MatrixCertificates": VENDOR, "Connections": VENDOR}.get(family, ROOT / "Monograph")
    return base / file_for(module)


def closure(starts):
    deps = {}
    buffers = {}

    def visit(m):
        if m in deps:
            return
        buf = contents(source_for(m))
        imports = IMPORT.findall(buf.decode("utf8"))
        children = [d for d in imports if d.split(".")[0] not in EXTERNAL]
        deps[m] = list(dict.fromkeys(children))
        buffers[m] = buf
        for child in deps[m]:
            visit(child)

    for top in starts:
        visit(top)
    order = list(TopologicalSorter(deps).static_order())
    return order, buffers


def validate_audit(text, expected):
    rows = re.findall(r"^V2MODULE (\S+) (\d+) (\d+)$", text, re.M)
    require(len(rows) == len(expected) and {n for n, _, _ in rows} == set(expected), rows)
    thms = re.findall(r"^V2THEOREM (\S+) (.*) \[([^\]\n]*)\]$", text, re.M)
    require(len(thms) == len({(m, n) for m, n, _ in thms}), "duplicate declarations")
    for m, count, proofs in rows:
        require(int(count) >= int(proofs) == sum(r[0] == m for r in thms), m)
    endpoints = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", text, re.M)
    for name, axioms in [*endpoints, *((n, ax) for _, n, ax in thms)]:
        require({x.strip() for x in axioms.split(",") if x.strip()} <= ALLOW, name)
    return ({m: [int(t), int(p)] for m, t, p in rows},
            {name: sorted(set(a.replace(" ", "").split(",")) - {""}) for name, a in endpoints})


def verify_prior_receipt(base, module, record):
    """Some original four-hash receipts predate the available raw logs."""
    filename = base / (module + ".receipt")
    data = contents(filename)
    require(sha(data) == record["receipt_sha256"], module + " receipt")
    pairs = [s.split() for s in data.decode().splitlines()]
    require(len(pairs) == 4 and all(len(p) == 2 for p in pairs), module + " receipt shape")
    stem = module.split(".")[-1]
    expected = {
        f"src/Ch6Upper/{stem}.lean": record["source"],
        f"objects/Ch6Upper/{stem}.olean": record["object"],
        f"logs/{stem}.log": record["archived_elaboration"],
        f"logs/{stem}.kernel.log": record["replay"],
    }
    if module in {"SevenVolumeWeightedAbstract", "SevenVolumeListFold", "SevenVolumeChunk", "SevenVolumeChunkBridge"}:
        expected = {
            f"{stem}.lean": record["source"],
            f"objects/{stem}.olean": record["object"],
            f"logs/{stem}.log": record["archived_elaboration"],
            f"logs/{stem}.kernel.log": record["replay"],
        }
    require({p: h for h, p in pairs} == expected, module + " four recorded hashes")
    require(all(re.fullmatch(r"[0-9a-f]{64}", h) for h, _ in pairs), module + " digest")


def verify_cross_chapter(pack, order, buffers):
    """Match every import to the exact sources of the two audited packets."""
    require(pack["roots"] == ["ActualClassification"], "classification root")
    _, _, common, _ = read_packet("Upper")
    prefix = HERE / "Chapter05/PrefixEight"
    require(sha(contents(prefix / "SHA256SUMS")) == pack["prefix_digest"], "prefix archive")
    require(sha(contents(HERE / "Evidence/Upper/manifest.json")) == pack["upper_digest"],
            "upper archive")
    shared = {}
    for m in order:
        if m == "ActualClassification":
            continue
        first = common.get(m)
        extra = prefix / "src" / file_for(m)
        require(first is not None or extra.is_file(), "unaccounted import " + m)
        if first is not None:
            require(first == buffers[m], "upper import " + m)
        if extra.is_file():
            require(contents(extra) == buffers[m], "prefix import " + m)
            if first is not None:
                shared[m] = sha(first)
    require(shared == pack["shared"], "shared source list")
    subprocess.run([sys.executable, "-B", str(prefix / "verify.py"),
                    "--check-only"], cwd=prefix, check=True)


GROUP_DRIVER = "3375f089aa5bb53147b3b254486a0e07ddfd42040f5517e25f3dc0b875fc7698"
GROUP_METHOD = "LeanChecker.replayFromImports sequential"
PARENTS = {"Central": (),
           "Central06": ("Central",),
           "LowPlane": ("Scales",),
           "Plane56": ("Upper", "LowPlane"),
           "Inverse56": ("Plane56", "Upper"),
           "Positive56": ("Inverse56",),
           "Pivots56": ("Plane56", "Scales"),
           "Box56": ("Positive56", "Inverse56", "LowPlane"),
           "Axis56": ("Upper",),
           "Regular56": ("Box56", "Pivots56", "Inverse56"),
           "RowBounds": ("Upper", "Sieve"),
           "Coverage32": ("SixProbability", "Scales", "Joint"),
           "Coverage44": ("Grid", "Scales", "Joint", "SixProbability", "Coverage32", "Central", "Central06", "RowChecks")}
EXACT_REPLAY = "75211b0b77a953167cb25da51c23599995954ba08a9ffceee1fc7d10fe7e6a70"


GRAPH_DRIVER = "8265c8f945773e397f131fb853531340625a6fa8fcc75d06821da30863fb8e8a"
GRAPH_METHOD = "Lean.Kernel.Environment.replay graph"


def validate_group(group, buffers):
    chosen = set(group)
    seen = set()
    external = set()
    for n in group:
        for m in IMPORT.findall(buffers[n].decode()):
            if m in chosen:
                require(m in seen, n + " graph order")
            elif m in buffers:
                external.add(m)
        seen.add(n)
    visited = set()
    while external:
        n = external.pop()
        if n in visited:
            continue
        visited.add(n)
        require(n not in chosen, n + " graph target imported")
        external.update(m for m in IMPORT.findall(buffers[n].decode()) if m in buffers)


def check_extension(tag, pack, order, buffers):
    """Splice only identical source and object hashes from verified parent packets."""
    shared = {}
    inherited = set()
    for parent in PARENTS[tag]:
        base = HERE / "Evidence" / parent
        if parent == "RowChecks":
            import row_receipts
            previous = row_receipts.checked_index()
            require(set(previous["objects"]) <= set(order), "unused case in closure")
        else:
            previous, _, _, _ = read_packet(parent)
        require(pack["parents"][parent] == sha(contents(base / "manifest.json")), parent + " manifest")
        for m, digest in previous["sources"].items():
            if m not in buffers:
                continue
            require(digest == pack["sources"][m], m + " source across packets")
            inherited.add(m)
            if m in previous["objects"]:
                other = previous["objects"][m]["object"]
            elif m in previous.get("upstream_objects", {}):
                other = previous["upstream_objects"][m]
            elif m in previous.get("linked", {}):
                other = previous["linked"][m]
            else:
                continue
            require(shared.setdefault(m, other) == other, m + " conflicting imports")
    require(set(pack["parents"]) == set(PARENTS[tag]), "parent packets")
    require(shared == pack["linked"], "linked object digests")
    active = set(order) - inherited
    driver = HERE / "Chapter03/Evidence/ExactReplay.lean"
    require(sha(contents(driver)) == pack["driver"] == EXACT_REPLAY, "checker driver")
    require(set(pack["objects"]) == active == set(pack["modules"]), "audit coverage")
    for m, r in pack["objects"].items():
        require(r["origin"] in {"leanchecker -v", "LeanChecker.replayFromImports",
                                 "matched four hashes", GROUP_METHOD, GRAPH_METHOD}, m + " replay method")
        require((r["origin"] == "matched four hashes") == ("receipt_sha256" in r),
                m + " archived replay")
        require((r["origin"] in {"LeanChecker.replayFromImports", GROUP_METHOD, GRAPH_METHOD}) == ("script" in r),
                m + " direct replay")
        if r["origin"] == "LeanChecker.replayFromImports":
            require(r["script"] == EXACT_REPLAY, m + " exact replay")
        require(("group" in r) == (r["origin"] in {GROUP_METHOD, GRAPH_METHOD}), m + " replay group")
        if r["origin"] in {GROUP_METHOD, GRAPH_METHOD}:
            graph = r["origin"] == GRAPH_METHOD
            expected_driver = GRAPH_DRIVER if graph else GROUP_DRIVER
            program = "GraphReplay.lean" if graph else "ExactReplayGroup.lean"
            require(sha(contents(HERE / "Evidence" / tag / program)) ==
                    r["script"] == expected_driver, m + " sequential replay")
            group = r["group"]
            require(isinstance(group, list) and 2 <= len(group) <= (64 if graph else 4) and len(set(group)) == len(group)
                    and m in group and set(group) <= active, m + " invalid replay group")
            if graph and m == group[0]:
                validate_group(group, buffers)
            for n in group:
                other = pack["objects"][n]
                require(other.get("group") == group and other["replay"] == r["replay"] and
                        other["origin"] == r["origin"], m + " inconsistent replay group")
    return shared


def read_packet(tag):
    base = HERE / "Evidence" / tag
    pack = read(base / "manifest.json")
    require(pack["lean"] == LEAN and pack["mathlib"] == MATHLIB, "wrong toolchain")
    require(pack["flags"] == FLAGS, "unsupported elaboration options")
    pins = {p["name"]: p["rev"] for p in read(LOCK / "lake-manifest.json")["packages"]}
    require(pins == pack["pins"] and pins["mathlib"] == MATHLIB, "wrong package lock")
    order, buffers = closure(pack["roots"])
    require(pack["sources"] == {m: sha(buf) for m, buf in buffers.items()}, "source closure")
    targets = {m for m in order if m.split(".")[0] in LOCAL}
    if any(m.split(".")[0] in THIRD_PARTY for m in order):
        license_file = HERE / "Lean/FixedPointTheorems/LICENSE"
        license_text = contents(license_file)
        require(sha(license_text) == pack["license_sha256"], "third-party license")
    wrappers = set(order) & IMPORT_BRIDGES.keys()
    for m in wrappers:
        expected_source = f"module\npublic import {IMPORT_BRIDGES[m]}\n".encode()
        require(buffers[m] == expected_source, "import bridge " + m)
    if tag == "Classification":
        verify_cross_chapter(pack, order, buffers)
        targets = {"ActualClassification"}
        wrappers = set()
    if tag in PARENTS:
        shared = check_extension(tag, pack, order, buffers)
        targets -= set(shared)
        wrappers -= set(shared)
    require((targets | wrappers) == set(pack["objects"]), "receipt coverage")
    for m, item in pack["objects"].items():
        require(item["source"] == pack["sources"][m], m)
        require(item["object"] == item["replayed_object"], m + " object mismatch")
        for key in ("source", "object", "elaboration", "replay"):
            require(re.fullmatch(r"[0-9a-f]{64}", item[key]), m + " " + key)
        for label, code in [("elaboration", "LEAN_EXIT=0"), ("replay", "CHECKER_EXIT=0")]:
            if label == "replay" and "receipt_sha256" in item:
                require((tag in {"Sieve", "Upper"} and m.startswith("Ch6Upper.")) or
                        (tag == "Grid" and m == "SevenVolumeWeightedAbstract") or
                        (tag == "Coverage44" and m in {"SevenVolumeListFold", "SevenVolumeChunk", "SevenVolumeChunkBridge"}), m)
                verify_prior_receipt(base, m, item)
                continue
            buf = contents(base / (m + "." + label + ".log"))
            require(sha(buf) == item[label], m + " " + label)
            text = buf.decode("utf8")
            require(text.strip().endswith(code), m + " " + code)
            require(not re.search(r"\b(?:warning|error|PANIC|sorryAx)\b", text), m)
            if label == "replay":
                group = re.fullmatch(r"VolumeGrid\.(?:Row|Slice)([0-9]{2})", m)
                want = [m]
                if group:
                    k = group[1]
                    want = ["VolumeGrid.Row" + k, "VolumeGrid.Slice" + k]
                    require(tag == "Grid" and 1 <= int(k) <= 24, m)
                    require(all(pack["objects"][n]["replay"] == item["replay"] for n in want),
                            "grid log pairing " + m)
                if item.get("origin") in {GROUP_METHOD, GRAPH_METHOD}:
                    expected = ["replaying " + x for x in item["group"]]
                    require([l for l in text.splitlines() if l] == expected + ["CHECKER_EXIT=0"],
                            "ordered kernel coverage " + m)
                else:
                    require(sorted(re.findall(r"^replaying (\S+)", text, re.M)) == want,
                            "kernel coverage " + m)
    probe = contents(base / "Inspect.lean")
    require(sha(probe) == pack["inspection"], "inspection source")
    evidence = contents(base / "Inspect.log")
    require(sha(evidence) == pack["log"] and evidence.strip().endswith(b"LEAN_EXIT=0"), "audit log")
    require(not re.search(rb"\b(?:PANIC|sorryAx|Lean\.ofReduce(?:Bool|Nat)|error:|warning:)", evidence),
            "audit diagnostic")
    table, axioms = validate_audit(evidence.decode("utf8"), targets)
    require(table == pack["modules"] and axioms == pack["endpoints"], "declarations")
    require(set(axioms) == set(re.findall(r"^#print axioms (\S+)", probe.decode(), re.M)), "reports")
    return pack, order, buffers, probe


def execute(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True)
    text = (p.stdout + p.stderr).decode("utf8", "replace").replace("\r\n", "\n")
    require(p.returncode == 0, (cmd, p.returncode, text[-2400:]))
    require(not re.search(r"\b(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx)\b", text), cmd)
    return text


def rebuild(tag, packages, target):
    pack, order, buffers, probe = read_packet(tag)
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    require(LEAN in execute(["lean", "--version"], LOCK, env), "wrong Lean")
    binary = Path(execute(["lean", "--print-prefix"], LOCK, env).strip()) / "bin"
    env["LEAN_SYSROOT"] = str(binary.parent)
    libs = [target]
    for name, rev in pack["pins"].items():
        checkout = packages / name
        require(execute(["git", "rev-parse", "HEAD"], checkout, env).strip() == rev, name)
        require(not execute(["git", "status", "--porcelain", "-uno"], checkout, env), name)
        lib = checkout / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    for i, mod in enumerate(order, 1):
        print(f"{i}/{len(order)} {mod}", flush=True)
        src = file_for(mod)
        (target / src).parent.mkdir(exist_ok=True, parents=True)
        (target / src).write_bytes(buffers[mod])
        execute([binary / "lean", *FLAGS, "-o", src.with_suffix(".olean"), src], target, env)
    (target / "Inspect.lean").write_bytes(probe)
    text = execute([binary / "lean", *FLAGS, "Inspect.lean"], target, env)
    table, axioms = validate_audit(text, pack["modules"])
    require(table == pack["modules"] and axioms == pack["endpoints"], "audit mismatch")
    # Windows resolves each search path while finding checker targets. Put
    # the large, disjoint dependency trees first to avoid redundant lookups.
    ordered = [(packages / "mathlib/.lake/build/lib/lean").resolve(),
               (binary.parent / "lib/lean").resolve(), *[p.resolve() for p in libs]]
    env["LEAN_PATH"] = os.pathsep.join(map(str, dict.fromkeys(ordered)))
    for family in sorted({m.split(".")[0] for m in order}):
        names = sorted(m for m in order if m.split(".")[0] == family)
        # A large prefix causes the tool to retain many replay environments.
        # Split large families into separate processes while keeping the exact
        # namespace coverage. A module can itself be a prefix of another one.
        queries = [family] if len(names) <= 4 else [
            m for m in names if not any(m.startswith(t + ".") for t in names)]
        replayed = []
        for name in queries:
            print(f"replaying {name}", flush=True)
            log = execute([binary / "leanchecker", "-v", name], target, env)
            replayed.extend(re.findall(r"^replaying (\S+)", log, re.M))
        require(sorted(replayed) == names, f"incomplete replay for {family}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", choices=["Typical", "Scales", "Joint", "Sieve", "Upper", "SixProbability", "Grid", "Classification", "Planar", "RowBounds", "Central", "Coverage32", "LowPlane", "Plane56", "Inverse56", "Positive56", "Pivots56", "Box56", "Axis56", "Regular56", "Central06", "Coverage44"], default="Typical", nargs="?")
    parser.add_argument("--build", action="store_true", help="rebuild sources and replay modules")
    parser.add_argument("--packages", type=Path, default=LOCK / ".lake/packages")
    opts = parser.parse_args()
    pack, order, _, _ = read_packet(opts.packet)
    print(f"Verified {len(order)} sources, {len(pack['modules'])} checked modules and "
          f"{len(pack['endpoints'])} endpoint reports.")
    if opts.build:
        with tempfile.TemporaryDirectory(prefix="mf25-") as directory:
            rebuild(opts.packet, opts.packages.resolve(), Path(directory).resolve())
        print("Full rebuild and independent kernel replay passed.")


if __name__ == "__main__":
    main()
