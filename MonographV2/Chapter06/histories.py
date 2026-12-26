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
GRAPH = "8265c8f945773e397f131fb853531340625a6fa8fcc75d06821da30863fb8e8a"
PIN = "00467ba7f58c66f888315c07c2822ea7d34326252cf28c801245e2884b2e4ccf"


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


def adjust_boundary(body):
    old = "  have all : ∀ l ∈ listed32, total l + ((gatePivots l).filter (fun i => i ≤ 56)).card = 57 := by\n    decide +kernel\n  exact all l hl"
    replacement = "  refine (budget32 hl).antisymm ?_\n  obtain ⟨U,hU,⟨x,hx⟩,inside⟩ := all_strict_open l hl\n  obtain ⟨y,hy,hm⟩ := ((mem_closure_iff_frequently.mp\n    (Measure.dense_of_ae (independent_vectors 56) x)).and_eventually (hU.mem_nhds hx)).exists\n  obtain ⟨hn,V,hw,hp⟩ := inside hm\n  have hd : (make y).natDegree = 56 :=\n    natDegree_eq_of_le_of_coeff_ne_zero (make_height y) hn\n  have hi : AlgebraicIndependent ℚ (fun i : Fin 57 => (make y).coeff i.val) :=\n    (show (fun i : Fin 57 => (make y).coeff i.val) = y from funext (make_get y)).symm ▸ hy\n  exact (actual_end_test (exact_budget hw).1 hp hd (by decide) hi).2"
    order = "/- The budget upper bound is elementary. The lower bound uses an\nalgebraically independent point in the open image of the same word. -/\nset_option maxRecDepth 65536\n"
    start = "set_option maxHeartbeats 0 in"
    if body.count(old)!=1 or body.count(start)!=1:
        raise ValueError("unexpected price argument")
    return body.replace(old,replacement).replace(start,order+start).replace('Directly check the running scalar price of each of the 32 original words.', 'Recover the exact running price using the open image and the finite upper bound.')


def assemble(pack, originals):
    """Recreate the ordered sections with explicit compatibility proofs."""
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
            if m == "DeclaredCharts":
                # In 4.37.1 rewriting 56 backwards also changes the type
                # of the input vector. Rewrite the known degree forward in
                # the nonzero-leading-coefficient proof instead.
                old = "by rw [← deg, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ne".encode()
                new = "by have ht := leadingCoeff_ne_zero.mpr ne; rw [← coeff_natDegree, deg] at ht; exact ht".encode()
                check(digest(b) == "c0346c466d1eb4e6132d3afbcce471805b357b1b11e90b6658a4f68d3e4b0df6" and b.count(old)==1,
                      "declared chart proof")
                b = b.replace(old, new)
            if m == "CanonicalBoundary":
                check(digest(b) == "4668220da90b72767274ffcba5d00bcb3e0e484d8e66c4b63fb16cb57bfbaeff", "price proof source")
                b = adjust_boundary(b.decode()).encode()
            for parent in imports(b):
                origin = assigned.get(parent, parent)
                if origin != name and origin not in deps:
                    deps.append(origin)
            text = re.sub(r"(?m)^import [\w.]+[ \t]*\n", "", b.decode()).rstrip()
            check(not re.search(r"^(?:module|(?:public )?(?:meta )?import)\b", text, re.M), m + " format")
            parts.append("-- " + m + ".lean\nsection\n" + text + "\nend\n")
        # DeclaredCharts opens MF25.DoubleOrbit.Chart but omits its import.
        # Make that dependency explicit without changing the archived proof.
        if "DeclaredCharts" in item["ingredients"]:
            check(name == "Hist56.Declared" and
                  digest(originals["DeclaredCharts"]) == "c0346c466d1eb4e6132d3afbcce471805b357b1b11e90b6658a4f68d3e4b0df6",
                  "unexpected chart dependency")
            deps.append("DoubleChartKernel")
        if "CanonicalBoundary" in item["ingredients"]:
            check(name == "Hist56.Main56", "unexpected price location")
            deps.append("Hist56.OpenTable")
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
            graph = item["driver"] == GRAPH
            check((2 if graph else 1) <= len(group) <= (64 if graph else 4) and len(set(group)) == len(group) and
                  name in group and set(group) <= blocks.keys(), name + " group")
            for m in group:
                check(blocks[m]["targets"] == group and blocks[m]["kernel"] == item["kernel"] and
                      blocks[m]["driver"] == item["driver"],
                      m + " replay group")
            if graph:
                script = evidence / "GraphReplay.lean"
                expected_driver = GRAPH
            else:
                script = evidence / ("ExactReplay.lean" if len(group) == 1 else "ExactReplayGroup.lean")
                expected_driver = SINGLE if len(group) == 1 else GROUP
            check(digest(raw(script)) == item["driver"] == expected_driver, name + " replay driver")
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
        item = blocks[m]
        if item["driver"] == GRAPH and item["targets"][0] == m:
            audit.validate_group(item["targets"], active)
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
