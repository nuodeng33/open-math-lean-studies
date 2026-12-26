"""Offline checks of the two MF-01 releases. No generated objects are read."""
from collections import Counter
from pathlib import Path
import csv
import hashlib
import io
import json
import re

ROOT = Path(__file__).resolve().parent
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
PINS = {
    "FOUR": ("SHA256SUMS", "8ce04c3ca6b9b769f45a6ff877520b651089ee6248bc2b3501d0b46fe72a22fc",
             "Original-FOUR.md", "51122d0bf6c5ab68b1ef3d20230e19cfae8d10a12357e99106604cadbda6aa73"),
    "GENERAL": ("INDEPENDENT-SHA256SUMS", "e5e5c4a5185036e6ae0bfa888bd0b3e964648e0d348e37db83f34666ced34795",
                "provenance/GENERAL-original.md", "85dd666faa5c9dec1a3e8b2761c89a7c0e3afbe38c4e8cf792391a921c3a9b72"),
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
GEN_ROOTS = ["GeneralRawFinal", "GeneralRawRobustFinal", "GeneralSectionEight"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def manifest(buf):
    entries = {}
    for line in buf.decode().splitlines():
        digest, name = line.split(maxsplit=1)
        name = name.removeprefix("./")
        require(re.fullmatch("[a-f0-9]{64}", digest) and name not in entries, name)
        require(name and not name.startswith("/") and all(s not in ("", ".", "..") for s in name.split("/")) and
                ":" not in name and "\\" not in name, name)
        entries[name] = digest
    return entries


def load(label, directory=ROOT):
    name, digest, statement, git_digest = PINS[label]
    base = directory / label
    buf = (base / name).read_bytes()
    require(sha(buf) == digest, label + " manifest")
    entries = manifest(buf)
    data = {name: buf}
    for path, expected in entries.items():
        file = base / path
        require(file.resolve().is_relative_to(base.resolve()) and not file.is_symlink(), path)
        content = file.read_bytes()
        require(sha(content) == expected, path + " hash mismatch")
        data[path] = content
    require(len(data) == (200 if label == "FOUR" else 324), label)
    lean = {p.relative_to(base).as_posix() for p in base.rglob("*.lean")
            if not any(k.startswith(("replay-build.", ".lake")) for k in p.relative_to(base).parts)}
    require(lean == {n for n in data if n.endswith(".lean")}, label + " Lean files")
    require(data["lean-toolchain"].decode().strip() == "leanprover/lean4:v4.37.1", label)
    # Each archived statement has one extra terminal LF relative to the Git blob.
    require(data[statement].endswith(b"\n") and sha(data[statement][:-1]) == git_digest, statement)
    return data


def source(buf, mod, prefix):
    return buf[prefix + mod.replace(".", "/") + ".lean"]


def proof_graph(buf, order, prefix, roots):
    visited = set()
    used = set()
    for m in order:
        s = source(buf, m, prefix).decode()
        require(m not in visited, m + " duplicate")
        deps = re.findall(r"^(?:public )?import (?:all )?([\w.]+)", s, re.M)
        for dep in deps:
            if dep.startswith("Mathlib."):
                continue
            require(dep in visited, m + " dependency " + dep)
            used.add(dep)
        code = re.sub(r"(?s)/-.*?-/", "", s)
        code = re.sub(r"(?m)--[^\n]*", "", code)
        require(not re.search(r"\b(?:admit|sorry|sorryAx|native_decide|axiom|ofReduceBool|ofReduceNat)\b",
                              code), m + " proof escape")
        visited.add(m)
    require(visited - used == roots, "unexpected roots")


def check_log(b):
    text = b.decode()
    require(not re.search(r"\b(?:error:|warning:|sorryAx|Lean\.ofReduce\w+)", text), "diagnostic")
    names = []
    for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        require(set(map(str.strip, deps.split(","))) <= AXIOMS, name + " dependencies")
        names.append(name)
    require(text.count("depends on axioms:") == len(names), "unparsed report")
    return names


def tsv(b):
    return list(csv.DictReader(io.StringIO(b.decode()), delimiter="\t"))


def four(buf):
    rows = tsv(buf["receipts/source-object-manifest.tsv"])
    order = buf["module-order.txt"].decode().splitlines()
    require(len(order) == 59 and order == [r["module"] for r in rows], "FOUR order")
    proof_graph(buf, order, "src/", {"FourNormDistance"})
    counts = Counter(r["provenance"] for r in rows)
    require(counts == {"independent-foundation-and-norm": 33, "shared-exact-reuse": 14,
                       "independent-final-nine": 9, "independent-transport": 3}, "FOUR provenance")
    index = {}
    for r in rows:
        m = r["module"]
        require(sha(source(buf, m, "src/")) == r["source_sha256"], m)
        require(re.fullmatch("[0-9a-f]{64}", r["olean_sha256"]), m)
        index[m] = r["source_sha256"], r["olean_sha256"]
        if r["provenance"] == "shared-exact-reuse":
            continue
        prefix = "receipts/" + r["provenance"].removeprefix("independent-") + "/" + m
        check_log(buf[prefix + ".log"])
        log = buf[prefix + ".checker.log"]
        require(log == (b"" if r["provenance"] == "independent-transport"
                         else f"replaying {m}\n".encode()), m + " checker")
    prefix = "receipts/foundation-and-norm/"
    foundation = tsv(buf[prefix + "independent-receipt.tsv"])
    require(len(foundation) == 33, "foundation")
    for r in foundation:
        m = r["module"]
        require(index[m] == (r["source_sha256"], r["olean_sha256"]), m)
        require(sha(buf[prefix + m + ".log"]) == r["strict_log_sha256"], m)
        require(sha(buf[prefix + m + ".checker.log"]) == r["kernel_log_sha256"], m)
    shared = tsv(buf[prefix + "shared-source-object-reuse.tsv"])
    require(len(shared) == 28, "shared")
    for r in shared:
        mod, ext = r["module"].rsplit(".", 1)
        require(ext in ("lean", "olean") and r["sha256"] == index[mod][int(ext == "olean")], mod)
        for archive in r["accepted_manifest"].split(","):
            # These archived names can include a relative project prefix. Never open them.
            lines = buf["receipts/shared/" + archive].decode().splitlines()
            matches = [s.split(maxsplit=1)[1] for s in lines if s.startswith(r["sha256"] + " ")]
            suffix = mod.replace(".", "/") + "." + ext
            require(any(n == suffix or n.endswith("/" + suffix) for n in matches), archive + " " + mod)
    reports = [q for n, v in buf.items() if n.endswith(".log") for q in check_log(v)]
    require(len(reports) == 101, "FOUR reports")
    for n in ("original_FOUR_full", "power16_norm_distances"):
        require("MF01.FourBoundary." + n in reports, n)
    return index


def general(buf):
    for n, digest in manifest(buf["SHA256SUMS"]).items():
        require(sha(buf[n]) == digest, n)
    author = json.loads(buf["source-manifest.json"])
    result = json.loads(buf["independent-receipts/replay-result.json"])
    require(result["status"] == "PASS" and result["project_sources_rebuilt"] == 147, "GENERAL status")
    require(author["lean_commit"] == LEAN and author["mathlib_commit"] == MATHLIB and
            LEAN in result["toolchain"], "toolchain")
    require(author["roots"] == result["roots"] == GEN_ROOTS, "GENERAL roots")
    order = author["build_order"]
    require(len(order) == 147 and buf["build-order.txt"].decode().splitlines() ==
            [m.replace(".", "/") + ".lean" for m in order], "GENERAL order")
    proof_graph(buf, order + ["FinalScopeAudit"], "", {"FinalScopeAudit"})
    prefix = "independent-receipts/logs/"
    index = {}
    for m, a, r in zip(order, author["modules"], result["receipts"], strict=True):
        require(a["module"] == m == r["module"] and r["exit"] == 0, m)
        code = source(buf, m, "")
        require(len(code) == a["source_bytes"] and sha(code) == a["source_sha256"] ==
                r["source_sha256"], m + " source")
        require(a["object_sha256"] == r["new_object_sha256"], m + " object")
        check_log(buf[prefix + m + ".compile.txt"])
        index[m] = a["source_sha256"], a["object_sha256"]
    for root in [*GEN_ROOTS, "FinalScopeAudit"]:
        require(buf[prefix + root + ".leanchecker.txt"] == b"", root + " checker")
    audit = author["audit"]
    require(sha(buf["FinalScopeAudit.lean"]) == audit["sha256"], "audit")
    log = buf[prefix + "FinalScopeAudit.compile.txt"]
    require(sha(log) == audit["author_declaration_log_sha256"], "author audit")
    reported = check_log(log)
    require(reported == result["axiom_checks"] and len(set(reported)) == 9, "GENERAL reports")
    return index


def main():
    a = four(load("FOUR"))
    b = general(load("GENERAL"))
    shared = a.keys() & b.keys()
    distinct = {m for m in shared if a[m][0] != b[m][0]}
    require(len(shared) == 19 and distinct == {"Additional", "ErrorConsumer"}, "source overlap")
    require({m for m in shared if a[m] != b[m]} == distinct | {"RawCompiler"}, "object overlap")
    print("Chapter 10, MF-01: 524 archived files, FOUR 59 modules, GENERAL 147 + audit.")
    print("Checked saved evidence, including 9 GENERAL endpoints. No Lean invocation.")


if __name__ == "__main__":
    main()
