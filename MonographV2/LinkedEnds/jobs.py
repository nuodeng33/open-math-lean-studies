"""Link a fresh Chapter 3 square-zero proof to a completed SplitJobs directory."""
from __future__ import annotations
import argparse
import base64
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import zlib

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SPLIT = "117e2df7f28015e98d40ba4fe0bda0fef5c53b8e2328079bee7f953f5f550431"
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
FLAGS = ["-j1", "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-R", ".", "-DElab.async=false"]
SOURCES = {
    "FirstResidueDirections": "fbb2fda92f751833dabb9472139f87b02301051411ad903ad3c426c15bf42d18",
    "FirstResidue177": "3383cc69063efda2d555f1133abd740a2b9d4125898a05ff0bfcd9b85e0e87dd",
    "FirstResidue177End": "3d3d95162d9cad5e574e6f8ccf001cad099e0b2ee25c5709e5aa95601a73d5e7",
    "FirstResidue193": "5ac355b0c9c79e760af3d6507aa191f2b50aae55842458a29927a94ca8528692",
    "FirstResidue193End": "9dac5be9a2972e31ee6f8f07624ff2ff13e21888fcc90eba3688d35022148763",
}
CASES = {
    "177": (10007, "afsnm", [0, 1, 7, 9, 10], 39,
            "533ef1c17678bc46d0cb75a54b4cce259430b2eac94b371aedc299899462c35e"),
    "193": (31, "bwgr", [10, 9, 8, 7], 322,
            "a7bf77101090eff910b7c4e6602ba5f53b9fffc1feff120ec38168fee6aa31e2"),
}
PIN177 = "801afbc5332bf02f18efc4dcd24499bdaa465240479b328e85585cbbb76ee896"
BASE = "MultiplicationBudget.BReflection.TransferWide"
SOUND = "BReflection.TransferWideSoundness"
DIRECTIONS = "FirstResidueDirections"
PARTS = (".olean", ".olean.server", ".olean.private")
OTHER = (".ir", ".ir.sig")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SLICE = 12000


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def h64(s):
    return type(s) is str and bool(re.fullmatch("[0-9a-f]{64}", s))


def hashfile(path):
    with path.open("rb") as f:
        h = hashlib.sha256()
        for b in iter(lambda: f.read(1024*1024), b""):
            h.update(b)
        return h.hexdigest()


def encoded(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"),
                      allow_nan=False).encode()


def unique(items):
    d = dict(items)
    require(len(d) == len(items), "duplicate JSON key")
    return d


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda s: (_ for _ in ()).throw(ValueError(s)))


def same(left, right):
    return encoded(left) == encoded(right)


def clean(s):
    require(type(s) is str and not re.search(
        r"(?im)(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:panic|sorryAx|Lean\.ofReduce\w+)\b"
        r"|(?:^|\s)(?:[A-Za-z]:[\\/]|/(?:home|root|mnt|tmp|workspace|Users)/)", s),
        "unclean log")


def packed(raw):
    return base64.b64encode(zlib.compress(raw, level=9))


def unpack(data, maximum=32_000_000):
    require(len(data) <= 8_000_000, "oversized packet")
    d = zlib.decompressobj()
    raw = d.decompress(base64.b64decode(data, validate=True), maximum+1)
    require(len(raw) <= maximum and d.eof and not d.unused_data and not d.unconsumed_tail,
            "packet boundary")
    val = parse(raw)
    require(encoded(val) == raw, "noncanonical JSON")
    return val


def read_file(f):
    require(f.is_file() and f.resolve() == f, "nonregular input " + f.name)
    return f.read_bytes()


def atomic(f, data):
    if f.exists():
        require(read_file(f) == data, "changed " + f.name)
        return
    temp = f.with_name(f.name + ".partial-" + str(time.time_ns()))
    with temp.open("xb") as stream:
        stream.write(data)
    temp.replace(f)


def normalized(f):
    return f.read_bytes().replace(b"\r\n", b"\n")


def split_driver(repo):
    p = repo / "MonographV2/SplitJobs/replay.py"
    require(digest(normalized(p)) == SPLIT, "SplitJobs driver")
    spec = importlib.util.spec_from_file_location("linked_split", p)
    d = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(d)
    return d


def local_sources(tag, case, old, importer, folder=HERE / "Lean"):
    prime, letters, slots, count, row = CASES[tag]
    nw = "NW"+tag+".Final"
    require(len(old) == count and case["endpoint_module"] == nw and list(old)[-1] == nw,
            "case closure")
    require(case["row_sha256"] == row and case["prime"] == prime and case["fuel"] == 2502
            and case["word_bits"] == 80 and len(case["variables"]) == 11
            and case["original_module"] == "NW"+tag+".Prepare", "case origin")
    require("".join(case["goals"]) == letters and
            [case["variables"].index(v) for v in letters] == slots, "coordinate order")
    ns = BASE+".Reduction.Case"+tag
    system = BASE+".System"+tag
    require(all(v.startswith(system+".") for v in case["goals"].values()), "goal namespace")
    stem = "FirstResidue"+tag
    order = [DIRECTIONS, stem, stem+"End"]
    deps = {
        DIRECTIONS: [SOUND, "Mathlib.Algebra.DualNumber", "Mathlib.Tactic.Ring"],
        stem: [DIRECTIONS], stem+"End": [stem, nw],
    }
    files = {}
    for m in order:
        buf = normalized(folder/(m+".lean"))
        require(digest(buf) == SOURCES[m], m+" source")
        require(importer.findall(buf.decode()) == deps[m], m+" direct imports")
        require(m not in old and all(k in files or k in old or k.startswith("Mathlib.")
                                     for k in deps[m]), m+" dependency order")
        files[m] = buf
    orig = re.compile(r"^def orig : List ℕ := \[.*\]$", re.M)
    rows = orig.findall(old[case["original_module"]].decode())
    require(len(rows) == 1 and rows == orig.findall(files[stem].decode())
            and len(re.findall("0x[0-9a-fA-F]+", rows[0])) == case["generators"]
            == 11+len(slots)*(len(slots)+1)//2, "packed generator identity")
    target = ns+".original_obstruction"
    direct = [ns+".no_direction", *case["goals"].values()]
    end = files[order[-1]].decode()
    require("namespace "+ns+"\n" in end and "open "+system+"\n" in end and
            "∀ u∈orig.take 11, evalSPoly 11 x (unpackSPoly 2502 u)=0" in end and
            " ∧ ".join(f"x {i}=0" for i in slots)+" :=" in end and
            end.split("  no_direction x hrows\n", 1)[1].split("#print", 1)[0].split()
            == [g.rsplit(".", 1)[1] for g in direct[1:]], "endpoint proof")
    printed = {DIRECTIONS: [BASE+".Reduction."+v for v in
                            ("directions", "homogeneous_jet", "unit_exclusion", "direction_zero")],
               stem: [ns+"."+v for v in ("top", "quadratics", "no_direction")],
               order[-1]: [target]}
    for m in order:
        require(re.findall(r"^#print axioms (\w+)$", files[m].decode(), re.M) ==
                [x.rsplit(".", 1)[1] for x in printed[m]], m+" goal prints")
    return dict(tag=tag, order=order, imports=deps, target=target, needed=direct,
                printed=printed, system=system, ns=ns, prime=prime, slots=slots, final=nw), files


def audit(p):
    # Separate namespace-qualified examples check both the original row list and the
    # literal statement over SystemNNN.orig. No substitute ideal-membership assumptions.
    imports = "".join("import all "+m+"\n" for m in p["order"])
    result = " ∧ ".join(f"x {i} = 0" for i in p["slots"])
    body = """module
IMPORTSimport Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 38000
set_option format.width 1000000

example : CASE_NS.orig = SYS_NS.orig := rfl

example {K : Type} [CommRing K] [Algebra (ZMod PRIME) K] (x : ℕ → K)
    (h : ∀ u ∈ SYS_NS.orig.take 11,
      BASE_NS.evalSPoly 11 x (BASE_NS.unpackSPoly 2502 u) = 0) :
    RESULT := GOAL x h

run_cmd do
  let env ← getEnv
  let selected : Array Name := #[MODULES]
  let expected : Array Name := #[REQUIRED]
  let mut found := 0
  let mut linked := false
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless selected.contains m do continue
    found := found + 1
    logInfo m!"MODULE {m} {data.constants.size}"
    for ci in data.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then
        throwError "new axiom {n}"
      let axs ← collectAxioms n
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms for {n}"
      let row := Json.mkObj [
        ("module", toJson m.toString), ("name", toJson n.toString),
        ("theorem", toJson ci.isTheorem), ("axioms", toJson (axs.map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent n)))
      if n == `GOAL then
        unless m == `END_NAME && ci.isTheorem do throwError "wrong endpoint"
        unless ci.type.getUsedConstants.contains `CASE_NS.orig do
          throwError "wrong original rows"
        let some v := ci.value? (allowOpaque := true) | throwError "missing proof term"
        for dep in expected do
          unless v.getUsedConstants.contains dep do throwError "missing proof dependency {dep}"
          logInfo m!"USES {n} {dep}"
        linked := true
  unless found == selected.size && linked do throwError "missing module or endpoint"

#print axioms GOAL
"""
    names = lambda items: ", ".join("`"+x for x in items)
    for k, v in {"IMPORTS": imports, "RESULT": result, "PRIME": str(p["prime"]),
                 "CASE_NS": p["ns"], "SYS_NS": p["system"], "BASE_NS": BASE,
                 "GOAL": p["target"], "REQUIRED": names(p["needed"]),
                 "MODULES": names(p["order"]), "END_NAME": p["order"][-1]}.items():
        body = body.replace(k, v)
    return body.encode()


def source_input(repo, tag):
    d = split_driver(repo)
    j, plan, case, files = d.load(repo, tag)
    require(j.LEAN == LEAN and [*j.FLAGS, "-DElab.async=false"] == FLAGS, "Lean settings")
    p, extra = local_sources(tag, case, files, j.IMPORT)
    shared = repo/"MonographV2/Chapter03/Lean/FirstResidueDirections.lean"
    if shared.exists():
        require(digest(normalized(shared)) == SOURCES[DIRECTIONS], "shared square-zero source")
    return d, j, plan, case, files, p, extra


def unpack_parent(inputs, raw, pin):
    d, j, plan, case, files, p, _ = inputs
    tag = p["tag"]
    require(h64(pin) and digest(raw) == pin and (tag != "177" or pin == PIN177), "prior receipt digest")
    rec = unpack(raw)
    require(same(rec, j.unpack(raw)), "prior packet decoder")
    total, proofs = d.verify(j, tag, plan, case, files, rec)
    require(all(type(v) is int and v == 0 for v in rec["exit"].values()), "prior nonzero exit")
    require(not set(p["order"]).intersection(rec["objects"]), "old delta collision")
    summary = dict(receipt=pin, plan=j.PIN, inputs=case["row_sha256"], original_modules=len(files),
                   modules=len(rec["order"]), declarations=total, theorems=proofs, claims=rec["goals"],
                   axioms=rec["axioms"], batches=len(list(d.groups(rec["order"], d.KERNEL_BATCH))))
    return rec, summary


def accepted_parent(inputs, registry, pin=None):
    # Reproduce SplitReceipts.verify for this complete case, regardless of its neighbors.
    index = parse(read_file(registry/"Index.json"))
    tag = inputs[5]["tag"]
    require(index["driver"] == SPLIT and tag in index["jobs"], "missing accepted parent "+tag)
    entry = index["jobs"][tag]
    raw = read_file(registry/"Evidence"/(tag+".b64")).strip()
    rec, summary = unpack_parent(inputs, raw, pin or entry["receipt"])
    require(same(summary, entry), "prior receipt summary")
    return rec, summary


def artifacts(root, path):
    require(path.suffix == ".lean", "Lean path")
    answer = {}
    for suffix in PARTS+OTHER:
        f = (root/path).with_suffix(suffix)
        if suffix in OTHER and not f.exists() and not f.is_symlink():
            continue
        require(f.resolve() == f and f.is_file() and f.stat().st_size > 0, path.stem+suffix)
        answer[suffix] = hashfile(f)
    require(".ir.sig" not in answer or ".ir" in answer, "unpaired IR signature")
    return answer


def valid_bundle(entry, main):
    return (type(entry) is dict and set(PARTS) <= set(entry) <= set(PARTS+OTHER)
            and all(h64(v) for v in entry.values()) and entry[".olean"] == main
            and (".ir.sig" not in entry or ".ir" in entry))


def inspect_parent_disk(inputs, rec, summary, old):
    """Read only. No subprocess, resume marker or file in the old directory is created."""
    d, j, _, _, _, p, _ = inputs
    require(digest(read_file(old/"Receipt.b64")) == summary["receipt"], "changed prior packet")
    require(same(parse(read_file(old/"Verified.json")), rec), "changed prior receipt")
    require(read_file(old/"Identity.json") == json.dumps(rec["identity"], sort_keys=True).encode(),
            "prior identity")
    for root in ("Mathlib", "Lean", "Init", "Std", *p["order"]):
        for suffix in ("", ".olean", ".lean"):
            require(not os.path.lexists(old/(root+suffix)), "parent module shadow "+root)
    cps = old/"Checkpoints"
    expected = set()
    for mod, ends in rec["cuts"].items():
        start = 0
        for stop in ends:
            name = f"{mod}.{start}.end"
            require(read_file(cps/name) == str(stop).encode(), "partition marker "+name)
            expected.add(name)
            start = stop

    def verify_step(log, request, output=None):
        require(read_file(old/log) == rec["logs"][log].encode(), "prior log "+log)
        expected.add(log+".json")
        cp = dict(request=request, exit=0, seconds=rec["seconds"][log],
                  hash=rec["hashes"][log], output=output)
        require(read_file(cps/(log+".json")) == json.dumps(cp, sort_keys=True).encode(),
                "prior checkpoint "+log)

    inventory = {}
    for name in rec["order"]:
        path = j.file_for(name)
        entry = rec["objects"][name]
        src = old/path
        require(src.is_file() and src.resolve() == src and hashfile(src) == entry["src"],
                "prior source "+name)
        bundle = artifacts(old, path)
        require(valid_bundle(bundle, entry["obj"]), "prior object "+name)
        for dep, obj in entry["imports"].items():
            require(dep in inventory and inventory[dep][".olean"] == obj, name+" prior imports")
        verify_step(name+".strict.log", [entry["src"], entry["imports"]],
                    {s: bundle[s] for s in PARTS})
        inventory[name] = bundle
    for key, batch, buf in d.audits(j, rec["order"], rec["goals"]):
        require(read_file(old/(key+".lean")) == buf, "prior audit "+key)
        verify_step(key+".log", [digest(buf), [inventory[n][".olean"] for n in batch]])
    for i, batch in enumerate(d.groups(rec["order"], d.KERNEL_BATCH)):
        verify_step(f"Kernel{i:04d}.log", [[m, inventory[m][".olean"]] for m in batch])
    require({f.name for f in cps.iterdir() if not f.name.endswith(".part")} == expected,
            "prior checkpoint inventory")
    return inventory


def snapshot(p, rec, inventory):
    require(set(inventory) == set(rec["objects"]), "companion coverage")
    for m, row in rec["objects"].items():
        require(valid_bundle(inventory[m], row["obj"]), "companion inventory "+m)
    return dict(inventory_sha=digest(encoded(inventory)), modules=len(inventory),
                direct={m: inventory[m] for m in (SOUND, p["final"])})


def check_snapshot(p, rec, stamp):
    require(set(stamp) == {"inventory_sha", "modules", "direct"}
            and h64(stamp["inventory_sha"]) and stamp["modules"] == len(rec["order"])
            and set(stamp["direct"]) == {SOUND, p["final"]}, "prior inventory record")
    for m, row in stamp["direct"].items():
        require(valid_bundle(row, rec["objects"][m]["obj"]), "prior direct import "+m)


def identity(p, rec, summary):
    return dict(format=1, driver=digest(normalized(Path(__file__))), profile=p,
                sources={m: SOURCES[m] for m in p["order"]}, audit=digest(audit(p)),
                parent=summary, parent_identity=rec["identity"],
                prior_graph=digest(encoded(rec["objects"])), prior_logs=digest(encoded(rec["hashes"])),
                flags=FLAGS, checker=["leanchecker", "-v"])


def dependencies(p, rec, rows, m):
    result = {}
    for dep in p["imports"][m]:
        if dep.startswith("Mathlib."):
            continue
        result[dep] = (rows[dep]["files"][".olean"] if dep in rows else rec["objects"][dep]["obj"])
    return result


def inspection_print(line, lines, name):
    """Read a single Lean print, including indented continuations of its axiom list."""
    if line.startswith("'"+name+"' depends on axioms: ["):
        while line.endswith((",", "[")):
            part = next(lines, "")
            require(re.fullmatch(r" +[A-Za-z.]+(?:, +[A-Za-z.]+)*(?:,|\])", part),
                    "invalid axiom continuation "+name)
            line += part
    return printed(line, name)


def check_inspection(p, log, strict):
    """Enforce one named declaration record and one independent print per constant."""
    clean(log)
    results = {}
    seen, uses, modules = set(), [], []
    lines = iter(log.splitlines())
    current = None
    final = False
    for line in lines:
        require(not final, "text after endpoint")
        if line.startswith("MODULE "):
            head = re.fullmatch(r"MODULE (\S+) ([1-9]\d*)", line)
            require(head and head[1] in p["order"] and head[1] not in modules, "inspection scope")
            current = head[1]
            modules.append(current)
            results[current] = [int(head[2]), 0, 0]
        elif line.startswith("DECL "):
            item = parse(line[5:])
            require(current and set(item) == {"module", "name", "theorem", "axioms"}
                    and item["module"] == current and type(item["theorem"]) is bool, "declaration owner")
            n, axs = item["name"], item["axioms"]
            require(type(n) is str and n and n not in seen and type(axs) is list
                    and len(set(axs)) == len(axs) and set(axs) <= ALLOWED, "declaration "+str(n))
            seen.add(n)
            result = results[current]
            result[1] += 1
            result[2] += int(item["theorem"])
            ax = inspection_print(next(lines, ""), lines, n)
            require(ax == sorted(axs), "declaration axiom mismatch "+n)
            if n in strict:
                require(n in p["printed"][current] and item["theorem"] and strict[n] == ax,
                        "wrong required theorem "+n)
        elif line.startswith("USES "):
            require(current == p["order"][-1] and p["target"] in seen, "unexpected dependency")
            uses.append(line)
        else:
            require(inspection_print(line, lines, p["target"]) == strict[p["target"]], "endpoint print")
            final = True
    require(final and set(modules) == set(p["order"]) and set(strict) <= seen, "missing audit or claim")
    require(uses == ["USES "+p["target"]+" "+g for g in p["needed"]], "membership proof linkage")
    require(all(total == found and 0 < proofs <= total for total, found, proofs in results.values()),
            "declaration counts")
    return {m: [v[0], v[2]] for m, v in results.items()}


def printed(line, name):
    if line == "'"+name+"' does not depend on any axioms":
        return []
    hit = re.fullmatch("'"+re.escape(name)+r"' depends on axioms: \[([^]]*)\]", line)
    require(hit, "printed name "+name)
    ax = [s.strip() for s in hit[1].split(",")]
    require(set(ax) <= ALLOWED and len(ax) == len(set(ax)), "printed axioms "+name)
    return sorted(ax)


def strict_prints(text, names):
    lines = re.split(r"(?m)(?=^'[^\n]*?' (?:depends on axioms:|does not depend on any axioms))",
                     text.strip())
    require(lines[0] == "" and len(lines) == 1+len(names), "missing or extra axiom prints")
    return {n: printed(re.sub(r"\s+", " ", item.strip()), n) for n, item in zip(names, lines[1:])}


def check_logs(inputs, logs):
    p = inputs[5]
    required = {"Inspect.log"} | {m+s for m in p["order"] for s in (".strict.log", ".kernel.log")}
    require(set(logs) == required, "new log coverage")
    strict = {}
    for key, entry in logs.items():
        require(set(entry) == {"text", "exit", "seconds", "sha256"}
                and type(entry["exit"]) is int and entry["exit"] == 0
                and type(entry["seconds"]) in (int, float) and math.isfinite(entry["seconds"])
                and 0 <= entry["seconds"] < 10**7, "process status "+key)
        clean(entry["text"])
        require(entry["sha256"] == digest(entry["text"].encode()), "transcript hash "+key)
    for m in p["order"]:
        strict.update(strict_prints(logs[m+".strict.log"]["text"], p["printed"][m]))
        require(logs[m+".kernel.log"]["text"].splitlines() == ["replaying "+m], "replay "+m)
    tally = check_inspection(p, logs["Inspect.log"]["text"], strict)
    return dict(counts=tally, axioms=strict)


def verify(inputs, rec, summary, report, inventory=None):
    p = inputs[5]
    require(set(report) == {"identity", "before", "after", "objects", "logs", "inspection"},
            "receipt fields")
    require(same(report["identity"], identity(p, rec, summary)), "identity")
    check_snapshot(p, rec, report["before"])
    require(same(report["before"], report["after"]), "changed prior artifacts")
    if inventory is not None:
        require(same(report["before"], snapshot(p, rec, inventory)), "companion archive mismatch")
    rows = {}
    require(set(report["objects"]) == set(p["order"]), "new modules")
    for m in p["order"]:
        r = report["objects"][m]
        require(set(r) == {"source", "source_after", "files", "files_after", "imports"}
                and SOURCES[m] == r["source"] == r["source_after"] and r["files"] == r["files_after"]
                and valid_bundle(r["files"], r["files"][".olean"])
                and same(r["imports"], dependencies(p, rec, rows, m)), "new object linkage "+m)
        rows[m] = r
    require(same(report["inspection"], check_logs(inputs, report["logs"])), "inspection summary")
    return dict(case=p["tag"], parent=summary["receipt"], prior=summary["modules"], new=len(rows),
                theorem=p["target"], axioms=report["inspection"]["axioms"][p["target"]],
                uses=p["needed"], declarations=sum(r[0] for r in report["inspection"]["counts"].values()))



def run(cmd, cwd, env):
    start = time.monotonic()
    proc = subprocess.run(list(map(str, cmd)), cwd=cwd, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout.decode()
    elapsed = round(time.monotonic()-start, 3)
    if proc.returncode:
        raise RuntimeError((Path(cmd[0]).name, proc.returncode, text[-1600:]))
    clean(text)
    return dict(text=text, seconds=elapsed, exit=0, sha256=digest(proc.stdout))


def setup(args, rec, work, old):
    b, packages = args.bin.resolve(), args.packages.resolve()
    env = dict(os.environ, LEAN_SYSROOT=str(b.parent), LEAN_NUM_THREADS="1",
               GIT_OPTIONAL_LOCKS="0")
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_PLUGIN_PATH"):
        env.pop(k, None)
    libs = [work, old]
    for name, rev in rec["identity"]["pins"].items():
        pkg = packages/name
        require(run(["git", "rev-parse", "HEAD"], pkg, env)["text"].strip() == rev, name+" revision")
        require(not run(["git", "status", "--porcelain", "-uno"], pkg, env)["text"].strip(),
                name+" modified")
        lib = pkg/".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    require(all(os.pathsep not in str(path) for path in libs), "search path separator")
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    version = run([b/"lean", "--version"], work, env)["text"].strip()
    require(version == rec["identity"]["lean"] and LEAN in version, "parent toolchain mismatch")
    return b, env


def check_work(work, p):
    allowed = {m+s for m in p["order"] for s in (".lean", *PARTS, *OTHER)}
    allowed.add("Inspect.lean")
    for f in work.iterdir():
        require(f.name in allowed and f.is_file() and f.resolve() == f, "unexpected work file "+f.name)


def build(inputs, args):
    require(os.name == "posix", "build on the original Linux worker")
    require(all(f and f.is_absolute() for f in (args.prior, args.output, args.bin, args.packages)),
            "absolute --prior --output --bin --packages required")
    old, out = args.prior.resolve(), args.output.resolve()
    require(not out.is_relative_to(old) and not old.is_relative_to(out), "disjoint output required")
    require(not out.is_relative_to(args.packages.resolve()) and not out.is_relative_to(args.bin.resolve()),
            "separate work tree")
    rec, summary = unpack_parent(inputs, read_file(old/"Receipt.b64"), args.pin)
    p, sources = inputs[5:]
    ident = identity(p, rec, summary)
    original = inspect_parent_disk(inputs, rec, summary, old)
    before = snapshot(p, rec, original)
    print("CHECKED PRIOR", p["tag"], len(original), "modules", summary["receipt"], flush=True)
    job = encoded(dict(identity=ident, prior=before))
    if args.resume:
        require(read_file(out/"Job.json") == job, "resume identity")
    else:
        out.mkdir(parents=True, exist_ok=False)
        atomic(out/"Job.json", job)
    work, cps = out/"Lean", out/"Checks"
    for folder in (work, cps):
        folder.mkdir(exist_ok=True)
        require(folder.resolve() == folder and folder.is_dir(), "working directory")
    check_work(work, p)
    b, env = setup(args, rec, work, old)
    logs, rows = {}, {}

    def capture(key, cmd, request, observe=None):
        path = cps/(key+".json")
        if path.exists():
            result = parse(read_file(path))
            require(same(result["input"], request) and result["log"]["exit"] == 0,
                    "checkpoint inputs "+key)
            log = result["log"]
            require(log["sha256"] == digest(log["text"].encode()), "checkpoint transcript "+key)
            clean(log["text"])
            require(result["output"] == (observe() if observe else None), "checkpoint object "+key)
        else:
            log = run(cmd, work, env)
            result = dict(input=request, log=log, output=observe() if observe else None)
            atomic(path, encoded(result))
        logs[key] = log
        print(key, "seconds", log["seconds"], "exit", log["exit"], flush=True)
        return result["output"]

    for m in p["order"]:
        src = Path(m+".lean")
        atomic(work/src, sources[m])
        imports = dependencies(p, rec, rows, m)
        require(hashfile(work/src) == SOURCES[m], "new source "+m)
        files = capture(m+".strict.log", [b/"lean", *FLAGS, "-o", src.with_suffix(".olean"), src],
                        [SOURCES[m], imports], lambda: artifacts(work, src))
        rows[m] = dict(source=SOURCES[m], imports=imports, files=files)
        capture(m+".kernel.log", [b/"leanchecker", "-v", m], [m, files, imports])
        require(logs[m+".kernel.log"]["text"].splitlines() == ["replaying "+m], "kernel scope "+m)
    probe = audit(p)
    atomic(work/"Inspect.lean", probe)
    capture("Inspect.log", [b/"lean", *FLAGS, "Inspect.lean"],
            [digest(probe), {m: rows[m]["files"] for m in p["order"]}])
    require(read_file(work/"Inspect.lean") == probe, "changed probe")
    check_work(work, p)
    for m in p["order"]:
        rows[m].update(source_after=hashfile(work/(m+".lean")), files_after=artifacts(work, Path(m+".lean")))
    inspected = check_logs(inputs, logs)
    current = inspect_parent_disk(inputs, rec, summary, old)
    require(same(current, original), "prior files changed")
    report = dict(identity=ident, before=before, after=snapshot(p, rec, current),
                  objects=rows, logs=logs, inspection=inspected)
    raw = encoded(report)
    packet = packed(raw)
    result = verify(inputs, rec, summary, unpack(packet), original)
    atomic(out/"Inventory.b64", packed(encoded(original)))
    atomic(out/"Receipt.json", raw)
    atomic(out/"Receipt.b64", packet)
    print("LINK VERIFIED", encoded(result).decode())
    print("receipt", digest(raw), "packet", digest(packet), "parts", (len(packet)+SLICE-1)//SLICE)
    print("inventory", before["inventory_sha"], "inventory packet", hashfile(out/"Inventory.b64"))


def transfer(root, part, inventory=False):
    raw = read_file(root/("Inventory.b64" if inventory else "Receipt.b64"))
    n = (len(raw)+SLICE-1)//SLICE
    require(type(part) is int and 0 <= part <= n, "part number")
    if part:
        print(raw[(part-1)*SLICE:part*SLICE].decode("ascii"))
    else:
        print("parts", n, "characters", len(raw), "packet", digest(raw),
              "content", digest(encoded(unpack(raw))))


def joined(src):
    """One base64 file or zero-based NNN.part files from numbered transport."""
    if src.is_file():
        return b"".join(src.read_bytes().split())
    pieces = sorted(src.glob("*.part"))
    require(pieces and [f.name for f in pieces] == [f"{i:03d}.part" for i in range(len(pieces))],
            "missing or unordered fragments")
    blocks = [b"".join(f.read_bytes().split()) for f in pieces]
    require(0 < len(blocks[-1]) <= SLICE and all(len(x) == SLICE for x in blocks[:-1]),
            "invalid fragment lengths")
    return b"".join(blocks)


def receive(inputs, rec, summary, packet, sha, receipt, inventory=None, save=None):
    require(h64(sha) and digest(packet) == sha, "transfer checksum")
    report = unpack(packet)
    raw = encoded(report)
    require(h64(receipt) and digest(raw) == receipt, "receipt checksum")
    inv = unpack(inventory) if inventory is not None else None
    result = verify(inputs, rec, summary, report, inv)
    if save:
        save.mkdir(parents=True, exist_ok=False)
        (save/"Logs").mkdir()
        atomic(save/"Receipt.b64", packet)
        atomic(save/"Receipt.json", raw)
        atomic(save/"Inspect.lean", audit(inputs[5]))
        atomic(save/"Summary.json", encoded(dict(result, packet=sha, receipt=receipt)) + b"\n")
        for k, item in report["logs"].items():
            atomic(save/"Logs"/(k+".txt"), item["text"].encode())
        if inventory is not None:
            atomic(save/"Inventory.b64", inventory)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=HERE.parent.parent)
    ap.add_argument("--case", choices=CASES)
    ap.add_argument("--receipts", type=Path, help="existing complete SplitReceipts archive")
    ap.add_argument("--pin", help="previous SplitJobs Receipt.b64 SHA256")
    ap.add_argument("--prior", type=Path, help="read-only SplitJobs output on the original worker")
    ap.add_argument("--bin", type=Path)
    ap.add_argument("--packages", type=Path)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--part", type=int, default=0)
    ap.add_argument("--inventory", type=Path, help="also verify a full Inventory.b64")
    ap.add_argument("--sha", help="new packet SHA256")
    ap.add_argument("--receipt", help="new uncompressed receipt SHA256")
    ap.add_argument("--save", type=Path, help="new verification output directory")
    ap.add_argument("--probe", type=Path, help="write audit source to a new directory in input mode")
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--output", type=Path)
    group.add_argument("--read", type=Path)
    group.add_argument("--read-inventory", type=Path)
    group.add_argument("--verify", type=Path)
    group.add_argument("--check-parent", action="store_true")
    args = ap.parse_args()
    if args.read or args.read_inventory:
        return transfer((args.read or args.read_inventory).resolve(), args.part, bool(args.read_inventory))
    require(args.case in CASES, "choose --case 177 or --case 193")
    require(not args.resume or args.output, "--resume requires --output")
    require(not args.prior or args.output, "--prior requires --output")
    repo = args.repo.resolve()
    inputs = source_input(repo, args.case)
    if args.output:
        require(h64(args.pin), "prior receipt pin required")
        return build(inputs, args)
    if args.verify or args.check_parent:
        registry = (args.receipts or repo/"MonographV2/SplitReceipts").resolve()
        rec, summary = accepted_parent(inputs, registry, args.pin)
        if args.verify:
            raw = joined(args.verify)
            inventory = joined(args.inventory) if args.inventory else None
            result = receive(inputs, rec, summary, raw, args.sha, args.receipt, inventory, args.save)
            print("VERIFIED LINK", encoded(result).decode())
        else:
            print("VERIFIED PRIOR ONLY", args.case, summary["modules"], summary["receipt"])
        return
    p = inputs[5]
    if args.probe:
        args.probe.mkdir(parents=True, exist_ok=False)
        atomic(args.probe/"Inspect.lean", audit(p))
    print("SOURCE ONLY", args.case, len(inputs[4]), "original modules,", len(p["order"]),
          "incremental modules,", p["target"], "audit", digest(audit(p)))


if __name__ == "__main__":
    main()
