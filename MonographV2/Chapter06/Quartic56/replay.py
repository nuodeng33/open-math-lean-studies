"""Trace the degree-56 statements to their histories and the original coefficient metric."""
from pathlib import Path
import argparse
import importlib.util
import json
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SIX = HERE.parent
ROOT = SIX.parent
CONE = "Ch4.PolynomialAvoid"
PREFIX = "Ch6Upper.Plane56"
PIN = "e7448d9af2e015dd8967e6c7ed941399a6087e28c38256f202c5c425b127285b"
PLAN = {
    "Readouts":["Record","LargeReadout"],
    "Avoidance":["Thin"],
    "Histories":["Cone","Comparison"],
    "Closure":["Horizontal","BaseData","SemiDistances","SemiErrors"],
    "Transforms":["AxisScale","AxisTranslate","DominantTranslate"],
    "Programs":["AxisAccess","RestoreRows","AxisSeed","AxisRatio"],
    "Metrics":["MetricRows","JointValue","Conditional","FullDensity","FullSphere"],
    "Bounds":["AxisNormalize","ScaleEstimate","RowLipschitz","BoxCoordinates","AxisDecode","LowerCompare","DominantError","CanonicalLift"],
    "Axis":["AxisBoundary"],
    "Sections":["SectionChart","SectionModel","SectionTails","SectionOriginal","SectionEndpoints","SectionBounds"],
    "Transfer":["ExteriorWord","Tips"],
    "Comparison":["UpperCompare","JointEstimate"]
}


def module(name, f):
    spec = importlib.util.spec_from_file_location(name, f)
    instance = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(instance)
    return instance


h = module("assembled_histories",SIX/"histories.py")
c,ed = h.audit,h.ed
check, raw, digest = ed.check, ed.raw, ed.digest


def checked_avoidance():
    directory = ROOT/"Chapter04"
    sys.path.insert(0,str(directory))
    try:
        reader = module("coefficient_error", directory/"replay.py")
        meta,_,files = reader.load_packet(ROOT.parent)
    finally:
        sys.path.pop(0)
    entry = meta["local_replays"][CONE]
    check(entry["object"]==meta["objects"][CONE] and
          entry["source"]==digest(files[CONE]), "exceptional polynomial")
    return files[CONE],entry["object"]


def catalogue(names):
    active,_ = h.verify_history()
    meta = ed.read(h.BASE/"manifest.json")
    src = {m:b for m,b in active.items() if m!="InspectHistories"}
    objects = dict(meta["shared"])
    objects.update({m:q["object"] for m,q in meta["blocks"].items()})
    if "Thin" in names:
        src[CONE],objects[CONE] = checked_avoidance()
    tags = []
    if "Record" in names:
        tags.append("Pivots56")
    if "ExteriorWord" in names or "SectionBounds" in names:
        tags.append("Regular56")
    if "AxisAccess" in names:
        tags.append("Upper")
    if "AxisBoundary" in names:
        tags.append("Axis56")
    for tag in tags:
        row,_,contents,_ = c.read_packet(tag)
        for m,b in contents.items():
            check(src.setdefault(m,b)==b, m+" different parent sources")
        for m,v in row["objects"].items():
            check(objects.setdefault(m,v["object"])==v["object"],m+" parent object")
        if tag=="Upper":
            check("parents" not in row and "linked" not in row, "base packet")
            continue
        for m,obj in row["linked"].items():
            check(objects.setdefault(m,obj)==obj,m+" earlier object")
    return src,objects


def modules(labels):
    check(len(set(labels))==len(labels)>0 and set(labels)<=PLAN.keys(),"part names")
    names = [s for part,group in PLAN.items() if part in labels for s in group]
    check("Comparison" not in names or "Thin" in names,"missing avoidance argument")
    check("ExteriorWord" not in names or "Record" in names,"missing reconstruction")
    require = {
        "Transforms":{"Avoidance"},
        "Programs":{"Transforms"},
        "Metrics":{"Programs","Histories"},
        "Bounds":{"Metrics","Readouts"},
        "Axis":{"Programs"},
        "Sections":{"Closure","Bounds","Histories"},
        "Transfer":{"Bounds"},
        "Comparison":{"Axis","Bounds","Transfer"}
    }
    for tag, earlier in require.items():
        check(tag not in labels or earlier<=set(labels), "dependency of "+tag)
    return names


def graph(labels, local):
    names = modules(labels)
    check(set(local)=={PREFIX+n for n in names}, "local sources")
    imported,objects = catalogue(names)
    check(not imported.keys() & local.keys(), "source collision")
    taken,links = {},{}
    def visit(m):
        if m in taken:
            return
        data = local[m] if m in local else imported[m]
        taken[m] = data
        for parent in h.imports(data):
            if parent.split(".")[0] in ed.EXTERNAL:
                continue
            if m in local and parent not in local:
                links[parent] = objects[parent]
            visit(parent)
    for m in sorted(local):
        visit(m)
    used = {s for m,b in local.items() for s in h.imports(b) if s in local}
    roots = sorted(local.keys()-used)
    order = h.check_graph(taken,roots,[PREFIX+n for n in names])
    return roots,order,taken,links


def inventory(pack):
    names = modules(pack["parts"])
    local = {PREFIX+n:raw(HERE/"src"/ed.filename(PREFIX+n)) for n in names}
    actual = {p.relative_to(HERE/"src") for p in (HERE/"src").rglob("*.lean")}
    check(actual=={ed.filename(m) for m in local},"source inventory")
    roots,order,data,links = graph(pack["parts"],local)
    check(roots==pack["roots"] and order==pack["order"], "dependency graph")
    check({m:digest(b) for m,b in data.items()}==pack["sources"],"closure digests")
    check(links==pack["linked"],"external objects")
    return local,data,order


def verify_local(pack,local):
    e = HERE/"Evidence"
    check(digest(raw(e/"ExactReplay.lean"))==h.SINGLE,"replay driver")
    check(local.keys()==pack["objects"].keys(),"object inventory")
    expected = {"ExactReplay.lean","Inspect.lean","Inspect.log"}
    for m,b in local.items():
        record = pack["objects"][m]
        check(record["source"]==digest(b) and record["targets"]==[m] and
              record["driver"]==h.SINGLE, m+" binding")
        h.verify_replay(m,pack["objects"],e)
        expected.update([m+".strict.log",m+".kernel.log"])
    check({f.name for f in e.iterdir()}==expected,"log inventory")
    probe,log = raw(e/"Inspect.lean"),raw(e/"Inspect.log")
    check(digest(probe)==pack["inspection"] and digest(log)==pack["log"], "inspection")
    check(h.imports(probe)==["Lean",*pack["roots"]],"inspection roots")
    check(log.rstrip().endswith(b"LEAN_EXIT=0") and not re.search(
        rb"(?:\b(?:error|warning)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx|Lean\.ofReduce\w+)\b)",log),
        "inspection status")
    counts,ax = c.validate_audit(log.decode(),list(local))
    expected_names = re.findall(r"^#print axioms (\S+)",probe.decode(),re.M)
    printed = []
    for m in sorted(local):
        text = raw(e/(m+".strict.log")).decode()
        printed.extend(re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)",text,re.M))
    check(sorted(printed)==sorted(expected_names)==sorted(ax), "report inventory")
    check(counts==pack["counts"] and ax==pack["endpoints"], "audit table")
    return probe


def inspect():
    buf = raw(HERE/"manifest.json")
    check(digest(buf)==PIN,"manifest hash")
    pack = json.loads(buf)
    pins = {x["name"]:x["rev"] for x in ed.read(ed.SC/"lake-manifest.json")["packages"]}
    check(pack["pins"]==pins and pins["mathlib"]==ed.MATHLIB,"dependencies")
    check(pack["lean"]==ed.LEAN and pack["flags"]==c.FLAGS,"Lean build")
    local,data,order = inventory(pack)
    audit = verify_local(pack,local)
    print("Verified",len(data),"reachable sources,",len(local),"new modules,",
          sum(q[0] for q in pack["counts"].values()),"declarations,",len(pack["endpoints"]),"named reports.")
    data["InspectQuartic"] = audit
    return data,order+["InspectQuartic"]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build",action="store_true",help="compile and replay the complete graph from source")
    p.add_argument("--packages",type=Path,default=ed.SC/".lake/packages")
    opts = p.parse_args()
    data,order = inspect()
    if opts.build:
        with tempfile.TemporaryDirectory(prefix="quartic-") as path:
            ed.build_graph("Quartic56",opts.packages.resolve(),Path(path).resolve(),data,order)
        print("Full rebuild and kernel replay succeeded.")
