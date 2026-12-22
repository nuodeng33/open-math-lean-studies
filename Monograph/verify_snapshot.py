"""Read one Git tree and reconcile MF25's checked sources and package reports.

This is an offline consistency check. It does not compile or replay Lean.
An optional argument selects any local commit or tree. The default is HEAD.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
R = "084c682fdabdd61b3dacb44b6bfecb195a22f322"
REAL = "53f90cfff7cc298c0101556d4853dc8b110cabbc"
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
ALLOW = {"Classical.choice", "Quot.sound", "propext"}
MAIN = "StructureCompetition/Lean/"
BOOK = "Monograph/"
BASE = BOOK + "Legacy4371/"


def require(condition, detail):
    if not condition:
        raise ValueError(str(detail))


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data, cwd=ROOT)


def oid(rev):
    return git("rev-parse", "--verify", "--end-of-options", rev).decode().strip()


def files(tree, *roots):
    out = {}
    for line in git("ls-tree", "-r", "-z", tree, "--", *roots).split(b"\0"):
        if not line:
            continue
        head, path = line.split(b"\t", 1)
        mode, kind, obj = head.split()
        if kind == b"blob":
            out[path.decode()] = obj.decode()
    return out


def contents(objects):
    paths = [p for p in objects if p.endswith((".lean", ".json", ".py", ".toml", ".tsv", "lean-toolchain"))]
    raw = git("cat-file", "--batch", data="".join(objects[p] + "\n" for p in paths).encode())
    offset = 0
    result = {}
    for path in paths:
        idx = raw.index(b"\n", offset)
        blob, kind, size = raw[offset:idx].decode().split()
        require(kind == "blob" and blob == objects[path], path)
        end = idx + 1 + int(size)
        require(raw[end] == 10, path)
        result[path] = raw[idx+1:end]
        offset = end + 1
    require(offset == len(raw), "extra objects")
    return result


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def norm(raw):
    return sha(raw.replace(b"\r\n", b"\n"))


def fingerprint(values):
    return sha(json.dumps(values, sort_keys=True, separators=(",", ":")).encode())


def same(values, expected, label):
    left, right = list(values), list(expected)
    require(len(set(left)) == len(left) and len(set(right)) == len(right)
            and set(left) == set(right), (label, set(left) ^ set(right)))


def check_main(data):
    report = json.loads(data[BOOK+"lean-audit.json"])
    require(report["lean"] == LEAN, "compiler")
    pins = {pkg["name"]: pkg["rev"] for pkg in json.loads(data[MAIN+"lake-manifest.json"])["packages"]}
    require(pins == report["pins"] and pins["mathlib"] == MATHLIB, "dependency versions")
    unit = [p[len(MAIN):] for p in data if p.startswith(MAIN) and p.endswith(".lean")]
    same(unit, (r["source"] for r in report["checks"]), "main checks")
    same(unit, (s for s in report["sha256"] if s.endswith(".lean")), "main digests")
    modules = [s[:-5].replace("/", ".") for s in unit]
    same(modules, report["environment"], "main environment")
    same(modules, report["replay_from_imports"], "main replay")
    for p, digest in report["sha256"].items():
        require(sha(data[MAIN+p]) == digest, MAIN+p)
    for mod, info in report["environment"].items():
        require(set(info["axioms"]) <= ALLOW, mod)
    for row in report["checks"]:
        for name, axioms in row["axioms"].items():
            require(set(axioms) <= ALLOW, name)
    print("main", len(unit), sum(len(r["axioms"]) for r in report["checks"]),
          sum(r["constants"] for r in report["environment"].values()))


def check_original32(prefix, data, old):
    archive = {}
    for parent in ("Legacy4371", "Extensions", "Generic32", "Wires32"):
        manifest = json.loads(data[BOOK+parent+"/AUDIT.json"])
        for path, entry in manifest.get("legacy", manifest.get("original_blobs", {})).items():
            name = (path[:-5].replace("/", ".") if parent == "Legacy4371"
                    else parent+"."+Path(path).stem)
            blob = entry["git_blob"] if isinstance(entry, dict) else entry
            require(blob == old[path] and name not in archive, (parent, name))
            archive[name] = (path, blob)
    rows = ["module\toriginal\tgit_blob"] + [
        "\t".join((name, *archive[name])) for name in sorted(archive)]
    require(len(archive) == 157 and ("\n".join(rows)+"\n").encode() == data[prefix+"ORIGINALS.tsv"],
            prefix+"originals")
    expected = re.findall(r"^    `([\w.]+)[,\]]", data[prefix+"Audit.lean"].decode(), re.M)
    require(expected == sorted(archive), prefix+"environment check")
    renamed = {path[:-5].replace("/", "."): name for name, (path, _) in archive.items()}
    require(len(renamed) == len(archive), prefix+"duplicates")
    original = git("show", R+":MatrixFormal/MatrixFormal.lean").decode().splitlines()[3:33]
    roots = [line.removeprefix("import ") for line in original]
    actual = re.findall(r"^public import ([\w.]+)$", data[prefix+"Imports.lean"].decode(), re.M)
    require(len(roots) == 30 and actual == [renamed[name] for name in roots], prefix+"roots")
    graph = contents(dict(archive.values()))
    pending, reached = set(roots), set()
    while pending:
        name = pending.pop()
        reached.add(name)
        source = graph[archive[renamed[name]][0]].decode()
        children = re.findall(r"^import (MatrixCertificates\.[\w.]+)", source, re.M)
        pending.update(set(children) - reached)
    same(reached, renamed, prefix+"original closure")


def check_port(prefix, report, data, old):
    key = prefix.rstrip("/").split("/")[-1]
    for path, obj in report.get("original_blobs", {}).items():
        require(obj == old[path], path)
    checker = prefix+"check.py" if prefix+"check.py" in data else BOOK+"verify_package.py"
    require(report["check_script_sha256"] == norm(data[checker]), checker)
    if "package_checker_sha256" in report:
        require(report["package_checker_sha256"] == norm(data[BOOK+"verify_package.py"]), prefix)
    sources = {key+"."+p[len(prefix):-5].replace("/", "."): p
               for p in data if p.startswith(prefix) and p.endswith(".lean")}
    if key == "Connections":
        sources["LocalConvexity"] = BOOK+"Lean/LocalConvexity.lean"
    same(sources, report["replayed"], prefix+"replay")
    same(sources, report["sha256"], prefix+"modules")
    for name, path in sources.items():
        require(report["sha256"][name] == norm(data[path]), path)
    if "upstream_sha256" in report:
        same(report["upstream_replayed"], report["upstream_sha256"], prefix+"dependencies")
        for name, digest in report["upstream_sha256"].items():
            origin = BASE if name.startswith("Connections.") else BOOK
            path = origin+name.replace(".", "/")+".lean"
            if name == "LocalConvexity":
                path = BOOK+"Lean/LocalConvexity.lean"
                upstream = BASE+"Connections/"
            else:
                upstream = origin+name.split(".")[0]+"/"
            require(norm(data[path]) == digest, path)
            require(json.loads(data[upstream+"AUDIT.json"])["sha256"][name] == digest, name)
    if key == "Original32":
        check_original32(prefix, data, old)
    if key == "RealDegrees":
        require(data[prefix+"real67.json"] == git("show", REAL+":MultiplicationBudget/general-degree/real67.json"), key)
    if key == "Spectra":
        require(report["spectrum_commit"] == REAL, key)


def check_index(prefix, report, data):
    history = prefix == BOOK+"HistoryIndex/"
    link = "histories" if history else "extensions"
    for folder, pre in [(prefix, ""), (BOOK+link.capitalize()+"/", link+"_")]:
        source = {p[len(folder):]: norm(raw) for p, raw in data.items()
                  if p.startswith(folder) and p.endswith((".lean", ".py"))}
        require(report[pre+"sources"] == source, folder)
        require(report[pre+"source_sha256"] == fingerprint(source), folder+"source digest")
    key = prefix.rstrip("/").split("/")[-1]
    modules = [key+"."+p[:-5] for p in report["sources"] if p.endswith(".lean")]
    if history:
        same(modules, report["replayed"], prefix)
        for p, digest in report["histories_records"].items():
            require(norm(data[BOOK+"Histories/"+p]) == digest, p)
        require(len(data[prefix+"HISTORIES.tsv"].splitlines())-1 == report["histories"] == 89, key)
    else:
        same(modules, report["local_replayed"], prefix)
        same(modules+report["extensions_replayed"], report["replayed"], prefix)
        for p, blob in report["research_blobs"].items():
            require(oid(R+":MultiplicationBudget/"+p) == blob, p)
        require(report["recalculation"]["residues"] == {"sampled": 66, "coefficient": 53, "grid": 87}, key)


def inspect(tree):
    tracked = files(tree, MAIN, BOOK)
    data = contents(tracked)
    check_main(data)
    core = json.loads(data[BASE+"AUDIT.json"])
    require(core["matrix_formal_tree"] == oid(R+":MatrixFormal") and core["source_commit"] == R, "original tree")
    old = files(core["matrix_formal_tree"])
    for path, info in core["legacy"].items():
        require(info["git_blob"] == old[path], path)
    for path, digest in core["sha256"].items():
        require(norm(data[BASE+path]) == digest, BASE+path)
    modules = [p[len(BASE):-5].replace("/", ".") for p in data if p.startswith(BASE)
               and p.endswith(".lean") and not p.startswith(BASE+"Connections/")]
    same(modules, core["replayed"], BASE)
    same(modules, (p[:-5].replace("/", ".") for p in core["sha256"] if p.endswith(".lean")), "core hashes")
    reports = {p[:-len("AUDIT.json")]: json.loads(d) for p, d in data.items()
               if p.startswith(BOOK) and p.endswith("/AUDIT.json")}
    for p in data:
        if p.startswith(BOOK) and p.endswith(".lean") and p != BOOK+"Lean/LocalConvexity.lean":
            require(any(p.startswith(pr) for pr in reports), "no package report for "+p)
    for prefix, report in sorted(reports.items()):
        require(report["trust"] == 0 and set(report["axioms"]) <= ALLOW, prefix+"axioms")
        require(report["lean"] == LEAN and report["mathlib"] == MATHLIB, prefix+"pins")
        require(len(data[prefix+"DECLARATIONS.tsv"].splitlines())-1 == report["named_proofs"], prefix)
        if prefix != BASE:
            require(report["research_snapshot"] == R, prefix)
            require(report["core_source_sha256"] == fingerprint(core["sha256"]), prefix+"core digest")
            if prefix in (BOOK+"HistoryIndex/", BOOK+"Chart34Exact/"):
                check_index(prefix, report, data)
            else:
                check_port(prefix, report, data, old)
        print(prefix, len(report["replayed"]), report["named_proofs"], report["print_axioms"])
    print("Verified tree", tree)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", nargs="?", default="HEAD")
    inspect(oid(parser.parse_args().revision + "^{tree}"))
