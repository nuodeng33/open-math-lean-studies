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


PIN = "fa9bd8704c5908ad9b39ed478777a0f26d2e81881893a6efa24234016b00fad4"
SLICE = 12000
CASES = ('041', '226', '020', '238', '177', '028')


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
    family = ("CF" if tag == "003" else "NW") + tag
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
        require(m not in files and m.split(".")[0] in ("BReflection", family), m)
        item = plan["sources"][m]
        data = files.read(m)
        text = data.decode("utf8")
        require(text.startswith("module\n") and not re.search(
            r"(?m)^\s*(?:(?:public|private)\s+)*(?:axiom|sorry|admit|unsafe)\b|\bnative_decide\b", text), m)
        imports = IMPORT.findall(text)
        require(imports == item["imports"], m + " imports")
        for d in imports:
            require(d in files or d.startswith("Mathlib."), m + " precedes " + d)
        files.order[m] = None
    require(list(files)[-1] == case["endpoint_module"] == family + ".Final", "endpoint")
    used = set()
    pending = [case["endpoint_module"]]
    while pending:
        m = pending.pop()
        if m not in used:
            used.add(m)
            pending.extend(d for d in plan["sources"][m]["imports"] if not d.startswith("Mathlib."))
    require(used == set(files), "exact dependency closure")
    compare_equations(case, records, files[case["original_module"]].decode(), files[case["endpoint_module"]].decode())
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


def verify(report, tag, plan, case, files):
    require(report["plan"] == PIN and report["case"] == tag, "report identity")
    require(report["flags"] == FLAGS and report["pins"] == plan["pins"], "version lock")
    require(LEAN in report["lean"] and "4.37.1" in report["lean"], "Lean version")
    require(report["order"] == list(files) and set(report["objects"]) == set(files), "object inventory")
    require(report["script"] == digest(normalized(Path(__file__))), "driver")
    goal = list(case["goals"].values())
    logs = report["logs"]
    require(set(logs) == {m+".strict.log" for m in files} | {"Inspect.log", "Kernel.log"}, "logs")
    require(report["hashes"] == {n:digest(s.encode()) for n,s in logs.items()}, "transcript hashes")
    require(report["exit"] == dict.fromkeys(logs, 0), "nonzero exit")
    for m, src in files.items():
        entry = report["objects"][m]
        require(entry["source"] == entry["source_after"] == digest(src), m + " source")
        require(entry["object"] == entry["object_after"] and re.fullmatch("[a-f0-9]{64}", entry["object"]), m)
        require(entry["imports"] == {x:report["objects"][x]["object"] for x in plan["sources"][m]["imports"] if x in files}, m + " dependencies")
        text = logs[m+".strict.log"]
        clean(text, m)
    require(report["inspection"] == digest(inspection(files, goal)), "inspection source")
    rows, deps = read_audit(logs["Inspect.log"], files, goal)
    require(deps == axioms(logs[case["endpoint_module"]+".strict.log"], goal), "endpoint mismatch")
    require(report["goal"] == goal and report["axioms"] == deps and report["table"] == rows, "audit summary")
    check_kernel(logs["Kernel.log"], files)
    return sum(x[0] for x in rows.values()), sum(x[1] for x in rows.values())


def run(argv, out, env):
    start = time.monotonic()
    p = subprocess.run(list(map(str, argv)), cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = p.stdout.decode("utf8")
    if p.returncode:
        raise RuntimeError((str(argv[-1]), p.returncode, text[-2500:]))
    clean(text, str(argv[-1]))
    return text, round(time.monotonic()-start, 3)


def build(tag, plan, case, files, out, packages, bindir):
    require(os.name == "posix" and all(x and x.is_absolute() for x in (out, packages, bindir)), "absolute paths")
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_SYSROOT=str(bindir.parent), LEAN_NUM_THREADS="1")
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_PATH", None)
    libs = [out]
    for k, rev in plan["pins"].items():
        pkg = packages / k
        header = run(["git", "rev-parse", "HEAD"], pkg, env)[0].strip()
        dirty = run(["git", "status", "--porcelain", "-uno"], pkg, env)[0].strip()
        require(header == rev and not dirty, "dependency " + k)
        lib = pkg / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    lean, checker = bindir/"lean", bindir/"leanchecker"
    version = run([lean, "--version"], out, env)[0].strip()
    require(LEAN in version and "4.37.1" in version, "Lean version")
    goal = list(case["goals"].values())
    probe = inspection(files, goal)
    objects, logs, durations = {}, {}, {}
    def capture(name, command):
        text, seconds = run(command, out, env)
        (out / name).write_bytes(text.encode())
        logs[name] = text
        durations[name] = seconds
        print(name, seconds, flush=True)
        return text
    for m, src in files.items():
        f = file_for(m)
        (out/f).parent.mkdir(exist_ok=True, parents=True)
        (out/f).write_bytes(src)
        obj = f.with_suffix(".olean")
        capture(m+".strict.log", [lean, *FLAGS, "-o", obj, f])
        require(digest((out/f).read_bytes()) == digest(src), m)
        objects[m] = {"source":digest(src), "object":digest((out/obj).read_bytes()),
                      "imports":{d:objects[d]["object"] for d in plan["sources"][m]["imports"] if d in files}}
    (out/"Inspect.lean").write_bytes(probe)
    table, deps = read_audit(capture("Inspect.log", [lean, *FLAGS, "Inspect.lean"]), files, goal)
    check_kernel(capture("Kernel.log", [checker, "-v", "BReflection", case["endpoint_module"].split(".")[0]]), files)
    require((out/"Inspect.lean").read_bytes() == probe, "changed inspection")
    for m in files:
        f = out/file_for(m)
        objects[m]["source_after"] = digest(f.read_bytes())
        objects[m]["object_after"] = digest(f.with_suffix(".olean").read_bytes())
    for name in logs:
        require((out/name).read_bytes() == logs[name].encode(), name + " changed")
    report = dict(case=tag, plan=PIN, flags=FLAGS, pins=plan["pins"], lean=version, order=list(files), logs=logs,
                  objects=objects, goal=goal, axioms=deps, table=table, inspection=digest(probe), seconds=durations,
                  exit=dict.fromkeys(logs, 0), hashes={n:digest(s.encode()) for n,s in logs.items()},
                  script=digest(normalized(Path(__file__))))
    raw = encode(report)
    total, proofs = verify(unpack(raw), tag, plan, case, files)
    (out/"Verified.json").write_bytes((json.dumps(report, ensure_ascii=False, indent=2)+"\n").encode())
    (out/"Receipt.b64").write_bytes(raw)
    print("ACCEPTED", tag, total, proofs, "characters", len(raw), "pieces", (len(raw)+SLICE-1)//SLICE, "SHA256", digest(raw))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=HERE.parent.parent)
    ap.add_argument("--case", type=lambda x:str(int(x)).zfill(3), choices=CASES)
    ap.add_argument("--bin", type=Path)
    ap.add_argument("--packages", type=Path)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--materialize", type=Path)
    ap.add_argument("--verify", type=Path)
    ap.add_argument("--sha")
    ap.add_argument("--read", type=Path)
    ap.add_argument("--part", type=int, default=0)
    args = ap.parse_args()
    if args.read:
        raw = (args.read/"Receipt.b64").read_bytes()
        num = (len(raw)+SLICE-1)//SLICE
        require(0 <= args.part <= num, "piece index")
        if not args.part:
            print("pieces", num, "characters", len(raw), "SHA256", digest(raw))
        else:
            print(raw[(args.part-1)*SLICE:args.part*SLICE].decode("ascii"))
        return
    require(sum(bool(t) for t in (args.materialize,args.verify,args.output)) <= 1, "select only one action")
    require(args.case or not (args.verify or args.output or args.materialize), "select one case")
    for tag in [args.case] if args.case else CASES:
        plan, case, files = inputs(args.repo, tag)
        if args.verify:
            raw = b"".join(args.verify.read_bytes().split())
            require(digest(raw) == args.sha, "joined base64 SHA256")
            totals = verify(unpack(raw), tag, plan, case, files)
            print("RECEIPT VERIFIED", tag, len(files), totals)
        elif args.materialize:
            args.materialize.mkdir(parents=True, exist_ok=False)
            for m, data in files.items():
                dest = args.materialize/file_for(m)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
            probe = inspection(files, list(case["goals"].values()))
            (args.materialize/"Inspect.lean").write_bytes(probe)
            print("SOURCE ONLY", tag, len(files), "restored modules")
        elif args.output:
            build(tag, plan, case, files, args.output, args.packages, args.bin)
        else:
            print("SOURCE ONLY", tag, len(files), "modules,", sum(plan["sources"][m]["size"] for m in files), "bytes", flush=True)


if __name__ == "__main__":
    main()
