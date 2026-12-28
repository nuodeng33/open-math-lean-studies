"""Join proof families using a single Lean path, retaining all original proof obligations."""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
from functools import cache
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path[:0] = [str(MONO / n) for n in
                ("PencilKernel", "PlaneKernel", "DirectionChecks", "PoleChecks", "TiedConclusion", "TiedConclusionReceipts",
                 "EulerExtension", "Section47")]
import join as jt
import plane_replay as pl
import directions
import replay_kernel as pencil
import euler

cc, ch, stock = jt.cc, jt.ch, jt.stock
need, sha, canon = jt.require, jt.digest, jt.canon
spec = importlib.util.spec_from_file_location("tied_records", MONO / "TiedConclusionReceipts/replay.py")
tied = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tied)

PLAN = ch.loads(HERE / "Plan.json")
RULES = PLAN["roots"]
ENDPOINTS = PLAN["endpoints"]


def sources():
    data = jt.inputs()
    packet = tied.packet()
    tied.verify(*packet, data)
    endpoint = packet[2]
    identity = endpoint["identity"]
    libs = set(data[3]) | set(ch.loads(MONO / "Compact019/Plan.json")["imports"])
    parts = {"plane": pl.planes.inputs(), "direction": directions.inputs()}
    parts["poles"] = pencil.poles.inputs()
    parts["euler"] = euler.inputs()
    known = endpoint["sources"].copy()
    need(set(parts) == set(RULES), "project names")
    for project, (plan, pins, src, graph, external, flags) in parts.items():
        need(identity["pins"] == pins and set(src) == set(graph) == set(flags), project + " environment")
        need(set(plan["roots"]) == set(RULES[project]), project + " endpoints")
        libs.update(external)
        for n, b in src.items():
            need(known.setdefault(n, sha(b)) == sha(b), "different copies of " + n)
    extra = {}
    for entry in ENDPOINTS:
        n = entry["name"]
        b = (HERE / "Lean" / ch.file_for(n)).read_bytes()
        text = b.decode()
        need(n not in known and entry["sha"] == sha(b), "new input " + n)
        imports = ch.IMPORT.findall(text)
        need(imports == entry["imports"] and set(imports) <= set(known), n + " imports")
        need(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\b(?:native_decide|sorryAx)\b",
                           text), n + " unsupported proof")
        extra[n], known[n] = b, sha(b)
    need(len(known) == PLAN["modules"], "source count")
    need({f.relative_to(HERE / "Lean") for f in (HERE / "Lean").rglob("*.lean")} ==
         {ch.file_for(n) for n in extra}, "endpoint folder")
    return data, endpoint, parts, known, extra, sorted(libs)


def products_valid(row, n):
    need(".olean" in row and set(row) <= set(cc.FILETYPES) and
         all(re.fullmatch("[a-f0-9]{64}", x) for x in row.values()), n + " object hashes")


def inputs_for(parts, tables, identity):
    """Every parent product is covered by a recursively pinned endpoint."""
    need(set(tables) == set(parts), "product families")
    by_project = {}
    for kind, data in parts.items():
        _, _, src, graph, _, settings = data
        table = tables[kind]
        need(set(table) == set(src), kind + " missing products")
        order = list(TopologicalSorter(graph).static_order())
        refs = {}
        for n in order:
            products_valid(table[n], n)
            spec = dict(input=sha(src[n]), environment=sha(canon(identity)),
                        imports={k: refs[k] for k in graph[n]})
            if settings[n] != cc.FLAGS:
                spec["legacy_flags"] = settings[n]
            refs[n] = sha(canon([spec, table[n]]))
        for n, pin in RULES[kind].items():
            need(refs[n] == pin, n + " recursive input hash")
        by_project[kind] = order
    return by_project


def transfer_plan(endpoint, parts, tables, order, current):
    """Rebuild a consumer whenever any direct dependency has a changed product."""
    present = set(endpoint["products"])
    for kind, data in parts.items():
        _, _, src, graph, _, flags = data
        changed = set()
        for n in order[kind]:
            if n not in present:
                must_build = any(k in changed for k in graph[n])
                yield kind, n, flags[n] if must_build else None
                present.add(n)
            if current[n] != tables[kind][n]:
                changed.add(n)


def command(n, flags):
    path = ch.file_for(n)
    return [*flags, "-o", path.with_suffix(".olean").as_posix(), path.as_posix()]


def inspection():
    names = [entry["name"] for entry in ENDPOINTS]
    goals = [x for entry in ENDPOINTS for x in entry["goals"]]
    for row in PLAN["inspect"]:
        names.append(row["name"])
        goals.extend(row["goals"])
    need(len(names) == len(set(names)) and len(goals) == len(set(goals)), "distinct audits")
    probe = stock.inspection(names, goals).removeprefix(b"module\n").replace(b"import all ", b"import ")
    return names, goals, probe


def replay_targets(current, accepted):
    return sorted(n for n in current if accepted.get(n) != current[n])


def as_groups(names):
    # A leanchecker argument includes submodules of that name.
    chosen = set(names)
    return [m for m in names if not any(m.startswith(other + ".") for other in chosen)]


def expand(names, universe):
    return sorted(k for k in universe if any(k == m or k.startswith(m + ".") for m in names))


def groups(targets, universe):
    roots = as_groups(targets)
    g, count = [], 0
    for root in roots:
        size = len(expand([root], universe))
        if g and count + size > 26:
            yield g
            g, count = [], 0
        g.append(root)
        count += size
    if g:
        yield g


def validate_runs(universe, targets, runs):
    ready = as_groups(targets)
    covered = []
    for record in runs:
        names = record["command"][1:]
        need(names and names == ready[len(covered):len(covered)+len(names)], "replay order")
        output = tied.checked(record, ["-v", *names])
        stock.check_kernel(output, expand(names, universe))
        covered.extend(names)
    need(covered == ready, "incomplete kernel replay")


def read_checkpoint(name):
    spec = importlib.util.spec_from_file_location(name, MONO / name / "replay.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@cache
def reviewed():
    """Recover the exact products replayed separately before assembly."""
    m = read_checkpoint("SecondMassReceipts")
    mass_products, _, _ = m.validate(m.mass.inputs(), m.read())
    need(len(mass_products) == 2091, "second mass count")
    mass_products.pop("SecondActualEven")
    f = read_checkpoint("FirstKernelReceipts")
    first_products, _ = f.validate(f.first.inputs(), f.read())
    need(len(first_products) == 756 and first_products.keys().isdisjoint(mass_products),
         "first replay scope")
    return {**mass_products, **first_products}


@cache
def euler_objects():
    record = read_checkpoint("EulerReceipts")
    return record.validate(euler.inputs(), record.read())[0]


@cache
def second_assembly():
    # This is the prior joint replay. Its inputs include the original
    # tied and plane objects, including the common compiler identity.
    previous = read_checkpoint("SecondAssemblyReceipts")
    data = previous.inputs()
    previous.validate(*data)
    return data[-1]["sources"], data[-1]["products"]


def accepted_inputs(endpoint, tables, parts, current):
    accepted = endpoint["products"].copy()
    for n, products in tables["plane"].items():
        need(accepted.setdefault(n, products) == products, n + " plane object differs")
    earlier = euler_objects()
    need(earlier == tables["euler"], "index and pullback inputs")
    for n, products in earlier.items():
        need(accepted.setdefault(n, products) == products, n + " index object differs")
    # A matching object alone does not guarantee that all its transitive
    # imports still agree. Replay every consumer of a changed input.
    saved_sources, saved_objects = second_assembly()
    for n, product in endpoint["products"].items():
        need(saved_objects.get(n) == product and saved_sources[n] == endpoint["sources"][n],
             n + " tied input")
    for n, product in tables["plane"].items():
        need(saved_objects.get(n) == product and saved_sources[n] == sha(parts["plane"][2][n]),
             n + " plane input")
    for key in ("direction", "poles"):
        _, _, src, graph, _, _ = parts[key]
        # Require the complete imported graph to agree with the earlier
        # assembled version, not only the output of the current module.
        stable = set()
        for n in TopologicalSorter(graph).static_order():
            if (saved_sources.get(n) == sha(src[n]) and saved_objects.get(n) == current[n]
                    and set(graph[n]) <= stable):
                stable.add(n)
                need(accepted.setdefault(n, current[n]) == current[n], n + " joint input")
    parents = reviewed()
    for key in ("direction", "poles"):
        graph = parts[key][3]
        stable = set()
        for n in TopologicalSorter(graph).static_order():
            if tables[key][n] == current[n] and set(graph[n]) <= stable:
                stable.add(n)
                if parents.get(n) == current[n]:
                    need(accepted.setdefault(n, current[n]) == current[n], n + " conflict")
    for n, output in parents.items():
        origins = [k for k in ("direction", "poles") if n in tables[k]]
        need(origins and all(tables[k][n] == output for k in origins), n + " parent replay")
    return accepted


def verify(data, report, complete=True):
    _, endpoint, parts, source_map, extra, _ = data
    need(set(report) == {"identity", "checker", "plan", "tables", "sources", "products", "builds",
                         "probe", "audit", "kernel", "revision", "run"}, "receipt fields")
    need(report["identity"] == endpoint["identity"] and report["checker"] == jt.CHECKER, "toolchain")
    need(report["sources"] == source_map and report["plan"] == sha(canon(PLAN)), "all sources")
    need(re.fullmatch("[0-9a-f]{40}", report["revision"]) and report["run"].isdigit(), "provenance")
    tables, current = report["tables"], report["products"]
    order = inputs_for(parts, tables, report["identity"])
    need(set(current) == set(source_map), "assembled inventory")
    for n, files in current.items():
        products_valid(files, n)
    accepted = accepted_inputs(endpoint, tables, parts, current)
    for n, files in accepted.items():
        need(current[n] == files, n + " parent product changed")
    expected, claims = {}, {}
    for kind, n, flags in transfer_plan(endpoint, parts, tables, order, current):
        if flags is None:
            need(current[n] == tables[kind][n], n + " unexplained output")
        else:
            expected[n] = flags
    expected.update({n: cc.FLAGS for n in extra})
    need(set(report["builds"]) == set(expected), "strict rebuilds")
    for n, flags in expected.items():
        out = tied.checked(report["builds"][n], command(n, flags))
        if n in extra:
            goals = next(entry["goals"] for entry in ENDPOINTS if entry["name"] == n)
            claims.update(stock.axioms(out, goals))
    names, goals, probe = inspection()
    need(report["probe"] == sha(probe), "audit input")
    out = tied.checked(report["audit"], [*cc.FLAGS, "InspectAssembly.lean"])
    rows, audit = stock.read_audit(out.strip(), names, goals)
    for entry in [*ENDPOINTS, *PLAN["inspect"]]:
        need(rows[entry["name"]][1] >= len(entry["goals"]), "missing theorem")
    need(all(audit[n] == axs for n, axs in claims.items()), "inconsistent axiom reports")
    targets = replay_targets(current, accepted)
    need(set(extra) <= set(targets), "new endpoints missed")
    if complete:
        validate_runs(current, targets, report["kernel"])
    return dict(modules=len(current), imports=len(accepted), replayed=len(targets) if complete else 0,
                batches=len(report["kernel"]), rebuilt=len(expected), goals=audit, rows=rows)


def run(args, data):
    tied_data, endpoint, parts, source_map, extra, _ = data
    root = args.work
    logs = root / "Reports"
    logs.mkdir(parents=True, exist_ok=False)
    # Recreate the original tied calculation before adding any other object.
    jt.stage(argparse.Namespace(bin=args.bin, packages=args.packages, work=root / "Tied",
                                cache=args.cache, compact=args.compact, tied=args.tied, all=False), tied_data)
    obj = root / "Tied" / "Joined"
    found = ch.loads(root / "Tied/Reports/Endpoint.json")
    for field in ("products", "sources", "identity", "claims", "checker"):
        need(found[field] == endpoint[field], "tied calculations differ in " + field)

    env, identity = cc.environment(args.bin, args.packages, obj, tied_data[0])
    need(identity == endpoint["identity"], "joint environment")
    tables = {}
    for kind, inputs in parts.items():
        parent = getattr(args, kind) / "Objects"
        tables[kind] = {}
        for n, b in inputs[2].items():
            rel = ch.file_for(n)
            p = parent / rel
            need(p.read_bytes() == b, "cached source " + n)
            tables[kind][n] = cc.products(p)
    order = inputs_for(parts, tables, identity)
    current, builds = endpoint["products"].copy(), {}

    def compile_module(n, raw, flags):
        p = obj / ch.file_for(n)
        p.parent.mkdir(exist_ok=True, parents=True)
        need(not p.exists() and not cc.products(p), n + " in use")
        p.write_bytes(raw)
        builds[n] = jt.checked([args.bin / "lean", *command(n, flags)], obj, env, "strict " + n)
        current[n] = cc.products(p)
        products_valid(current[n], n)

    for kind, n, flags in transfer_plan(endpoint, parts, tables, order, current):
        rel = ch.file_for(n)
        if flags is None:
            jt.transfer(getattr(args, kind) / "Objects" / rel, obj / rel, tables[kind][n])
            current[n] = tables[kind][n]
        else:
            compile_module(n, parts[kind][2][n], flags)
    print("Recompiled consumers", len(builds), flush=True)
    for n, b in extra.items():
        compile_module(n, b, cc.FLAGS)
        print(builds[n]["output"], flush=True)

    def unchanged():
        need({p.relative_to(obj) for p in obj.rglob("*.olean")} ==
             {ch.file_for(n).with_suffix(".olean") for n in source_map}, "unexpected objects")
        for n, h in source_map.items():
            p = obj / ch.file_for(n)
            need(cc.file_hash(p) == h and cc.products(p) == current[n], "modified " + n)

    unchanged()
    names, goals, probe = inspection()
    probe_file = obj / "InspectAssembly.lean"
    need(not probe_file.exists(), "probe name")
    probe_file.write_bytes(probe)
    audit = jt.checked([args.bin / "lean", *cc.FLAGS, probe_file.name], obj, env, "audit")
    need(probe_file.read_bytes() == probe, "modified probe")
    batches = []
    report = dict(identity=identity, checker=jt.CHECKER, plan=sha(canon(PLAN)), tables=tables,
                  sources=source_map, products=current, builds=builds, probe=sha(probe),
                  audit=audit, kernel=batches, revision=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"])
    print("Joint endpoint check", verify(data, report, complete=False), flush=True)
    cc.save(logs / "Endpoints.b64", stock.encode(report))
    accepted = accepted_inputs(endpoint, tables, parts, current)
    targets = replay_targets(current, accepted)
    print("Stock replay", len(targets), flush=True)

    def replay(group):
        try:
            record = jt.checked([args.bin / "leanchecker", "-v", *group], obj, env,
                                "replay " + group[0], 1200)
            stock.check_kernel(record["output"], expand(group, current))
        except (ValueError, subprocess.TimeoutExpired):
            if len(group) < 2:
                raise
            split = len(group) // 2
            replay(group[:split])
            replay(group[split:])
            return
        batches.append(record)
        cc.save(logs / "Progress.json", canon(batches))
    for group in groups(targets, current):
        replay(group)
    unchanged()
    receipt = stock.encode(report)
    done = verify(data, stock.unpack(receipt))
    done.update(sha256=sha(receipt))
    cc.save(logs / "Receipt.b64", receipt)
    cc.save(logs / "Accepted.json", canon(done))
    print("COMPLETE", done, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    paths = ["work", "bin", "packages", "compact", "tied", "cache", *RULES]
    for k in paths:
        parser.add_argument("--" + k, type=Path)
    parser.add_argument("--imports", action="store_true")
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--sha")
    args = parser.parse_args()
    data = sources()
    if args.imports:
        for name in data[-1]:
            if name.startswith("Mathlib."):
                need(all(v.isidentifier() for v in name.split(".")), "import")
                print(name)
    elif args.verify:
        b = args.verify.read_bytes()
        need(sha(b) == args.sha, "receipt hash")
        print(verify(data, stock.unpack(b)))
    elif args.work:
        need(all(getattr(args, k) and getattr(args, k).is_absolute() for k in paths), "absolute paths")
        need(sys.platform == "linux" and not args.work.resolve().is_relative_to(MONO.parent),
             "separate Linux work area")
        run(args, data)
    else:
        print("Assembly sources", len(data[3]), "inspected modules", len(inspection()[0]))


if __name__ == "__main__":
    main()
