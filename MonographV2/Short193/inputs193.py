"""Prepare, run or verify one candidate finite-field certificate."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
from collections.abc import Mapping
import re
import subprocess
import base64
import time
import zlib

HERE = Path(__file__).resolve().parent
BASES = Path("Monograph/ABC/ReviewB/bases.json.xz")
LOCK = Path("StructureCompetition/Lean")
ORIGINAL = "cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425"
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
FLAGS = ["-j1", "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-R", "."]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:(?:public|private|meta) +)*import +(?:all +)?([\w.]+)\s*$",re.M)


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
    exact = f"Ideal.span {{g | ∃ raw ∈ Review193.orig, g = spolyToMvPoly {p} {n} (unpackSPoly {u} raw)}}"
    for variable, theorem in case["goals"].items():
        label = theorem.rsplit(".", 1)[-1]
        if variable == "1":
            expr = f"(1 : MvPolynomial (Fin {n}) (ZMod {p}))"
        else:
            pos = variables.index(variable)
            expr = f"(MvPolynomial.X (⟨{pos}, by decide⟩ : Fin {n}) : MvPolynomial (Fin {n}) (ZMod {p}))"
        statement = f"theorem {label} : {expr} ∈ {exact} :="
        require(statement in endpoint and f"#print axioms {label}" in endpoint, label)


PIN = "afb206201835f6cbaa832f74dd2098ff1f5ebdb9780ce4a88febf5954b4a62af"
SLICE = 12000
CASES = ('193',)


class Files(Mapping):
    """Decode one source at a time and validate both normalized and exact bytes."""
    def __init__(self, repo, plan):
        self.repo = repo
        self.plan = plan
        self.order = {}

    def __len__(self):
        return len(self.order)

    def __iter__(self):
        return iter(self.order)

    def __contains__(self, key):
        return key in self.order

    def __getitem__(self, key):
        if key not in self.order:
            raise KeyError(key)
        return self.read(key)

    def read(self, key):
        item = self.plan["sources"][key]
        root = item["root"]
        f = file_for(key)
        if root == "proof":
            blob = normalized(HERE / "Proofs" / f.with_suffix(".lean.txt"))
            require(digest(blob) == item["archive"], key + " encoded proof")
            packed = base64.b64decode(b"".join(blob.split()), validate=True)
            d = zlib.decompressobj()
            data = d.decompress(packed, item["size"] + 1)
            require(d.eof and not d.unused_data and not d.unconsumed_tail, key + " compressed source")
        else:
            require(root in ("here", "Finite", "Chapter03"), key + " source root")
            origin = HERE if root == "here" else self.repo / "MonographV2" / root
            data = normalized(origin / "Lean" / f)
        require(len(data) == item["size"] and digest(data) == item["source"], key + " source")
        if item["last_crlf"]:
            require(data.endswith(b"\n"), key + " newline")
            data = data[:-1] + b"\r\n"
        require(digest(data) == item["compiled"], key + " exact source")
        return data


def inputs(repo, tag):
    blob = normalized(HERE / "Plan.json")
    require(digest(blob) == PIN, "candidate plan")
    plan = json.loads(blob)
    require(plan["lean"] == LEAN and plan["mathlib"] == MATHLIB and plan["flags"] == FLAGS, "toolchain")
    require(set(plan["jobs"]) == set(CASES) and tag in CASES, "case")
    case = plan["jobs"][tag]
    family = "NW193T"
    expected = {"177": "afsnm", "193": "bwgr"}.get(tag, "1")
    require(case["index"] == int(tag) and list(case["goals"]) == list(expected), "case index or goals")
    require(case["word_bits"] == (64 if family.startswith("CF") else 80), "word width")
    lock = loads(repo / LOCK / "lake-manifest.json")
    require({s["name"]: s["rev"] for s in lock["packages"]} == plan["pins"], "package lock")
    require((repo / LOCK / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1", "release")
    archive = (repo / BASES).read_bytes()
    require(digest(archive) == plan["archive"] == ORIGINAL, "original ReviewB archive")
    records = json.loads(lzma.decompress(archive))
    require(len(records) == 335, "input inventory")
    files = Files(repo, plan)
    for m in case["order"]:
        require(m not in files and m.split(".")[0] in ("BReflection","Packet16","FirstResidue193","FirstResidueDirections","S193",family), m)
        item = plan["sources"][m]
        data = files.read(m)
        text = data.decode("utf8")
        require(text.startswith("module\n") and not re.search(
            r"(?m)^\s*(?:(?:public|private)\s+)*(?:axiom|sorry|admit|unsafe)\b|\bnative_decide\b", text), m)
        imports = IMPORT.findall(text)
        require(imports == item["imports"], m + " imports")
        for d in imports:
            require(d in files or d == "Lean" or d.startswith("Mathlib."), m + " precedes " + d)
        files.order[m] = None
    require(list(files)[-1] == case["endpoint_module"] == family + ".Final", "endpoint")
    used = set()
    pending = [case["endpoint_module"]]
    while pending:
        m = pending.pop()
        if m not in used:
            used.add(m)
            pending.extend(d for d in plan["sources"][m]["imports"] if d != "Lean" and not d.startswith("Mathlib."))
    require(used == set(files), "exact dependency closure")
    compare_equations(case, records, files[case["original_module"]].decode(), files[case["endpoint_module"]].decode())
    require(set(plan["sources"])==set(files) and len(files)==98, "complete inventory")
    require((case["fuel"],case["generators"],case["word_bits"])==(2502,21,80),"original generators")
    for m in ["S193.Model","FirstResidue193"]:
        compare_equations(case, records, files[m].decode(), files[case["endpoint_module"]].decode())
    terminal = files["NW193T.Final"].decode()
    require("theorem coefficients_preserved : Review193.orig = orig := rfl" in terminal, "coefficient bridge")
    require("four_original completeRows" in terminal and "original_vanishing completeRows" in terminal, "eleven rows")
    require("theorem completeRows : FourRows := by" in files["S193.Four"].decode(), "four targets")
    require("theorem four_original (h : FourRows)" in files["S193.FirstEleven"].decode(), "first eleven")
    require("orig.take 11" in terminal, "all eleven")
    return plan, case, files


def inspection(files, goal):
    prefix = "module\n" + "".join("import all " + m + "\n" for m in files)
    names = ",".join(chr(96) + m for m in files)
    body = """import Lean
open Lean
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[TARGETS]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless selected.contains m do continue
    let mut codes := ""
    let mut total := 0
    let mut proofs := 0
    for ci in data.constants do
      let name := ci.name
      if let .axiomInfo _ := ci then
        throwError "new axiom {name}"
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {name}"
      let a : Nat := if axs.contains `propext then 1 else 0
      let b : Nat := if axs.contains `Classical.choice then 2 else 0
      let c : Nat := if axs.contains `Quot.sound then 4 else 0
      let d : Nat := if ci.isTheorem then 8 else 0
      if ci.isTheorem then
        proofs := proofs + 1
      codes := codes.push (Char.ofNat (65+a+b+c+d))
      total := total + 1
    logInfo s!"AUDIT {m} {total} {proofs} {codes}"
"""
    return (prefix + body.replace("TARGETS", names) + "\n" +
            "".join("#print axioms " + g + "\n" for g in goal)).encode()


def clean(text, label):
    require(not re.search(r"(?im)(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx|Lean\.ofReduce\w+)\b", text), label)


def single_axioms(text, goal):
    mt = re.fullmatch(r"'" + re.escape(goal) + r"' depends on axioms:\s*\[([^\]]*)\]", text.strip())
    require(mt, "endpoint axiom output")
    result = [a.strip() for a in mt[1].split(",") if a.strip()]
    require(len(result) == len(set(result)) and set(result) <= ALLOWED, "endpoint axioms")
    return sorted(result)


def axioms(text, goals):
    parts = re.split(r"(?m)(?=^'[^'\n]+' depends on axioms:)", text.strip())
    require(not parts[0] and len(parts) == len(goals) + 1, "missing or extra endpoint")
    return {g: single_axioms(log, g) for g,log in zip(goals, parts[1:])}


def read_audit(text, files, goal):
    clean(text, "inspection")
    rows = {}
    lines = text.splitlines()
    while lines and lines[0].startswith("AUDIT "):
        mt = re.fullmatch(r"AUDIT (\S+) (\d+) (\d+) ([A-P]+)", lines.pop(0))
        require(mt and mt[1] not in rows, "malformed declaration table")
        m, n, proofs, codes = mt.groups()
        require(len(codes) == int(n) and sum(c >= "I" for c in codes) == int(proofs), m)
        rows[m] = [int(n), int(proofs)]
    require(set(rows) == set(files), "audit coverage")
    return rows, axioms("\n".join(lines), goal)


def check_kernel(text, files):
    clean(text, "kernel")
    names = [s.removeprefix("replaying ") for s in text.splitlines()]
    require(all(s.startswith("replaying ") for s in text.splitlines()), "kernel output")
    require(sorted(names) == sorted(files), "kernel coverage")
    return names


def encode(data):
    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode()
    return base64.b64encode(zlib.compress(raw, level=9))


def unpack(raw):
    require(len(raw) <= 8_000_000, "report size")
    d = zlib.decompressobj()
    data = d.decompress(base64.b64decode(raw, validate=True), 32_000_000)
    require(d.eof and not d.unused_data and not d.unconsumed_tail, "compressed record")
    return json.loads(data)


def run(argv, out, env):
    require(os.name=="posix", "Linux verification worker required")
    start = time.monotonic()
    p = subprocess.run(list(map(str, argv)), cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = p.stdout.decode("utf8")
    if p.returncode:
        raise RuntimeError((str(argv[-1]), p.returncode, text[-2500:]))
    clean(text, str(argv[-1]))
    return text, round(time.monotonic()-start, 3)

