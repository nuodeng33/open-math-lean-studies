"""Validate the assembled Lean sources and paired kernel evidence."""
from graphlib import TopologicalSorter
import importlib.util
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
MAIN = HERE.parent
BASE = HERE / "History"
FIRST = MAIN / "Chapter05" / "PrefixBase"


def module(name, source):
    spec = importlib.util.spec_from_file_location(name, source)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


ed = module("archive_checks", MAIN / "EditionOne/replay.py")
audit = module("monograph_checks", MAIN / "replay.py")
check, raw, digest = ed.check, ed.raw, ed.digest
SINGLE = "75211b0b77a953167cb25da51c23599995954ba08a9ffceee1fc7d10fe7e6a70"
GROUP = "3375f089aa5bb53147b3b254486a0e07ddfd42040f5517e25f3dc0b875fc7698"
PIN = "f44a66690bb4bcaf2e978a727fcdec0d700f9dfef0f378835109ed506ca98b6a"


def source(name):
    f = ed.filename(name)
    if name.startswith("StructureCompetition."):
        return ed.SC / f
    candidates = [folder / "src" / f for folder in (FIRST, HERE / "Open32", HERE / "Eight", BASE)]
    match = [p for p in candidates if p.is_file()]
    check(len(match) == 1, "ambiguous or absent source " + name)
    return match[0]


def imports(buf):
    txt = buf.decode()
    statements = re.findall(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", txt, re.M)
    return list(dict.fromkeys(statements))


def ensure_lean(buf, name):
    clean = re.sub(r"(?m)--[^\n]*", "", re.sub(r"(?s)/-.*?-/", "", buf.decode()))
    check(not ed.UNSUPPORTED.search(clean), "unsupported proof " + name)


def check_graph(sources, roots, order=None):
    graph = {}
    for m, buf in sources.items():
        ensure_lean(buf, m)
        deps = [d for d in imports(buf) if d.split(".")[0] not in ed.EXTERNAL]
        check(set(deps) <= sources.keys(), m + " imports")
        graph[m] = deps
    topo = list(TopologicalSorter(graph).static_order())
    if order is not None:
        check(len(order) == len(set(order)) and set(order) <= sources.keys(), "order")
        seen = sources.keys() - set(order)
        for m in order:
            check(set(graph[m]) <= seen, m + " unavailable dependency")
            seen.add(m)
    seen = set()
    stack = list(roots)
    while stack:
        m = stack.pop()
        if m not in seen:
            seen.add(m)
            stack.extend(graph[m])
    check(seen == sources.keys(), "unreachable files")
    return topo


def assemble(pack, originals):
    """Recreate sections from the exact text. Only top-level imports move."""
    result = {}
    assigned = {}
    blocks, order = pack["blocks"], pack["order"]
    check(set(order) == blocks.keys() and len(order) == len(blocks), "block set")
    for name in order:
        item = blocks[name]
        parts, deps = [], []
        for m in item["ingredients"]:
            check(m not in assigned and m in originals, "repeated ingredient " + m)
            assigned[m] = name
            b = originals[m]
            if m == "ForwardDiffOriginal":
                check(digest(b) == "c6070a7ecc18994584575238fce9476f5762be5bbaf21fba8918c951cd6e3a96",
                      "Mathlib forward difference source")
                b = (b"import Mathlib.Algebra.Group.ForwardDiff\n"
                     b"-- The source agrees byte for byte with pinned Mathlib.\n")
            for parent in imports(b):
                origin = assigned.get(parent, parent)
                if origin != name and origin not in deps:
                    deps.append(origin)
            text = re.sub(r"(?m)^import [\w.]+[ \t]*\n", "", b.decode()).rstrip()
            check(not re.search(r"^(?:module|(?:public )?(?:meta )?import)\b", text, re.M), m + " format")
            parts.append("-- " + m + ".lean\nsection\n" + text + "\nend\n")
        check(deps == item["direct"], name + " ordered imports")
        buf = ("".join("import " + m + "\n" for m in deps) + "\n" + "\n".join(parts)).encode()
        check(digest(buf) == item["source"], name + " assembled source")
        result[name] = buf
    check(assigned.keys() == originals.keys(), "unassigned source")
    return result


def verify_replay(name, blocks, evidence):
    item = blocks[name]
    check(re.fullmatch("[a-f0-9]{64}", item["object"]) and item["object"] == item["replayed"],
          name + " replay object")
    for field in ("strict", "kernel"):
        buf = raw(evidence / (name + "." + field + ".log"))
        check(digest(buf) == item[field], name + " " + field + " log")
        ed.reports(buf)
        if field == "strict":
            check(buf.rstrip().endswith(b"LEAN_EXIT=0"), name + " elaboration status")
        else:
            group = item["targets"]
            check(1 <= len(group) <= 4 and len(set(group)) == len(group) and
                  name in group and set(group) <= blocks.keys(), name + " group")
            for m in group:
                check(blocks[m]["targets"] == group and blocks[m]["kernel"] == item["kernel"],
                      m + " replay group")
            script = evidence / ("ExactReplay.lean" if len(group) == 1 else "ExactReplayGroup.lean")
            check(digest(raw(script)) == item["driver"] == (SINGLE if len(group) == 1 else GROUP),
                  name + " replay driver")
            expected = ["replaying " + m for m in group] + ["CHECKER_EXIT=0"]
            check([l for l in buf.decode().splitlines() if l] == expected, name + " ordered replay")


def verify_history():
    ledger = BASE / "manifest.json"
    check(digest(raw(ledger)) == PIN, "history manifest")
    pack = ed.read(ledger)
    check(pack["lean"] == ed.LEAN and pack["mathlib"] == ed.MATHLIB and pack["flags"] == audit.FLAGS,
          "history settings")
    check(pack["pins"] == {x["name"]: x["rev"] for x in ed.read(ed.SC / "lake-manifest.json")["packages"]},
          "history lock")
    full = {m: raw(source(m)) for m in pack["sources"]}
    for m, b in full.items():
        check(digest(b) == pack["sources"][m], m + " source")
    check_graph(full, pack["original_roots"])
    shared = pack["shared"]
    check(set(shared) <= full.keys(), "unidentified imports")
    prior = ed.read(FIRST / "manifest.json")["modules"]
    for m, digest_obj in shared.items():
        check(re.fullmatch(r"[0-9a-f]{64}", digest_obj), m + " object")
        if not m.startswith("StructureCompetition."):
            check(prior[m]["source_sha256"] == pack["sources"][m] and
                  prior[m]["object_sha256"] == digest_obj, "prefix import " + m)
    blocks = pack["blocks"]
    assembled = assemble(pack, {m: b for m, b in full.items() if m not in shared})
    active = {m: full[m] for m in shared} | assembled
    order = check_graph(active, pack["roots"], pack["order"])
    e = BASE / "Evidence"
    for m in blocks:
        verify_replay(m, blocks, e)
    probe, output = raw(e / "Inspect.lean"), raw(e / "Inspect.log")
    check(digest(probe) == pack["inspection"] and digest(output) == pack["log"], "inspection")
    check(imports(probe) == ["Lean", *pack["roots"]], "inspection roots")
    check(output.rstrip().endswith(b"LEAN_EXIT=0") and not re.search(
        rb"\b(?:PANIC|error:|warning:|sorryAx|Lean\.ofReduce\w+)", output), "inspection status")
    table, declarations = audit.validate_audit(output.decode(), list(blocks))
    check(table == pack["counts"] and declarations == pack["endpoints"], "declaration set")
    check(set(declarations) == set(re.findall(r"^#print axioms (\S+)", probe.decode(), re.M)), "public names")
    print(f"Checked {len(full)} history sources, {len(blocks)} assembled modules, "
          f"{sum(k[0] for k in table.values())} declarations and {len(declarations)} named reports.")
    active["InspectHistories"] = probe
    return active, order + ["InspectHistories"]
