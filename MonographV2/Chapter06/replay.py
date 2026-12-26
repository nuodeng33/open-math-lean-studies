"""Verify exact-degree, real-open images in Chapter 6."""
from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import ast
import importlib.util
import re
import tempfile

from exact import rank

HERE = Path(__file__).resolve().parent
TOP = HERE.parent
spec = importlib.util.spec_from_file_location("edition", TOP / "EditionOne/replay.py")
ed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ed)
check, raw, digest = ed.check, ed.raw, ed.digest

OPEN = HERE / "Open32"
AUDIT = "ab08bf2062659bd7ab394b32d498a158560d80141cf20856a70304c18040996a"
PIN = "7a1cb851ac8425abd75e390062c482522ade8a7f44d86ef780215bfe86bb919d"
AGGREGATE = "MF25.ChapterSix.OpenRanks."
FRESH = ("PackedCert", "PackedRank", "Sec5All32")


def inventory(base, expected, pin):
    entries = []
    for p in base.rglob("*"):
        check(not p.is_symlink() and p.resolve().is_relative_to(base), p)
        if p.is_file():
            entries.append((p.relative_to(base).as_posix(), digest(raw(p))))
    data = "".join(h + "  " + n + "\n" for n, h in sorted(entries))
    check(len(entries) == expected and digest(data.encode()) == pin, "file inventory")


def closure(order, data, roots):
    seen = set()
    graph = {}
    for m in order:
        code = data[m].decode()
        clean = re.sub(r"(?m)--[^\n]*", "", re.sub(r"(?s)/-.*?-/", "", code))
        check(not ed.UNSUPPORTED.search(clean), m + " unsupported proof")
        graph[m] = {d for d in ed.IMPORT.findall(code) if d.split(".")[0] not in ed.EXTERNAL}
        check(m not in seen and graph[m] <= seen, m + " dependency order")
        seen.add(m)
    check(seen == data.keys(), "source coverage")
    todo = list(roots)
    needed = set()
    while todo:
        m = todo.pop()
        if m not in needed:
            needed.add(m)
            todo.extend(graph[m])
    check(needed == seen, "reachable graph")


def load_open():
    inventory(OPEN, 428, PIN)
    e = OPEN / "Evidence"
    check(digest(raw(e / "AUDIT.SHA256SUMS")) == AUDIT, "independent manifest")
    independent = ed.hashes(e / "AUDIT.SHA256SUMS")
    for p in e.rglob("*"):
        if p.is_file() and p.name != "AUDIT.SHA256SUMS":
            check(independent[p.relative_to(e).as_posix()] == digest(raw(p)), p)
    original = ed.hashes(e / "SHA256SUMS")
    check(len(independent) == 28 and len(original) == 424, "manifests")
    check(original["order.txt"] == independent["order.txt"], "source order")
    check(raw(e / "manifest-check.log").decode().splitlines() == [n + ": OK" for n in original], "producer")
    order = raw(e / "order.txt").decode().splitlines()
    data = {}
    shares = 0
    for m in order:
        f = ed.filename(m)
        src = OPEN / "src" / f
        if not src.is_file():
            shares += 1
            src = (ed.SC if m.startswith("StructureCompetition.") else TOP / "Chapter05/PrefixBase/src") / f
        data[m] = raw(src)
        check(original["src/" + f.as_posix()] == digest(data[m]), m)
    check(len(data) == 147 and shares == 11, "147 sources")
    check(digest(data["ForwardDiffOriginal"]) == "c6070a7ecc18994584575238fce9476f5762be5bbaf21fba8918c951cd6e3a96",
          "original Mathlib source")
    check(digest(raw(HERE / "Mathlib-LICENSE")) ==
          "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1", "Mathlib license")
    closure(order, data, ["Sec5All32"])
    return e, original, independent, order, data


def receipts(e, original, independent, data):
    common, saved = set(), set()
    for s in raw(e / "common-check.log").decode().splitlines():
        fn, status = s.split()
        check(status == "EXACT" and "src/" + fn in original, fn)
        common.add(fn[:-5].replace("/", "."))
    for row in raw(e / "producer-object-check.log").decode().splitlines():
        m, src, obj, log = row.split()
        check(m not in saved and re.fullmatch("[0-9a-f]{64}", obj), m)
        saved.add(m)
        check(src == digest(data[m]), m + " source")
        for ext in ("log", "exit"):
            name = "receipts/" + m + "." + ext
            b = raw(OPEN / name)
            check(original[name] == digest(b), name)
            if ext == "log":
                check(digest(b) == log, m + " log")
                ed.reports(b)
            else:
                check(b == b"0\n", m + " exit")
    check(len(common) == 18 and len(saved) == 137 and saved | common == data.keys(), "prior coverage")
    replay = raw(e / "replay.log").split(b"\n", 1)
    check(ed.LEAN.encode() in replay[0], "Lean")
    logs = []
    for m in FRESH:
        rows = ed.hashes(e / "logs" / (m + ".sha"))
        check(rows["source/src/" + m + ".lean"] == independent["verified-new/" + m + ".lean"]
              == digest(data[m]), m + " independent source")
        check(re.fullmatch(r"[0-9a-f]{64}", rows["objects/" + m + ".olean"]), m + " object")
        fn = "logs/" + m + ".log"
        check(rows[fn] == independent[fn], fn)
        logs.append(raw(e / fn))
    check(b"".join(logs) == replay[1] and len(ed.reports(replay[1])) == 5, "five reports")
    check(ed.reports(logs[-1]) == [AGGREGATE + s + "_exact_history_open" for s in ("horizontal", "tilted")],
          "real open images")
    check(raw(e / "recheck.log").decode().splitlines() == ["replaying " + m for m in FRESH], "kernel roots")


def validate_ranks(e, data):
    tags = sorted(m[3:] for m in data if m.startswith("End"))
    check(len(tags) == 32 and sum(t.startswith("Path") for t in tags) == 21 and
          sum(t.startswith("Tilt") for t in tags) == 11, "21 + 11")
    check(sum("Cert" + t in data for t in tags) == 29, "packed count")
    probes = raw(e / "AllEndpointAudit.lean").decode()
    expected = [AGGREGATE + t + ".guarded_physical_open" for t in tags]
    check(re.findall(r"^#print axioms (\S+)", probes, re.M) == expected and
          ed.reports(raw(e / "logs/AllEndpointAudit.log")) == expected, "32 openness reports")
    history = raw(e / "label-guard-check.log").decode()
    labels = {int(n): ast.literal_eval(d) for n, d in re.findall(r"^(\d+) (\[.*\]) PASS$", history, re.M)}
    check(len(labels) == 32, "32 original labels")
    check(raw(e / "exact-check.log").decode().splitlines() ==
          [t + " 57x57 exact derivative/inverse certificate and 9 degree guards PASS" for t in tags],
          "prior arithmetic")
    for t in tags:
        check(rank(data, t) == labels[int(t[4:])], t + " degree sequence")


def open32():
    e, ledger, independent, order, data = load_open()
    receipts(e, ledger, independent, data)
    validate_ranks(e, data)
    print("Open32 verified 147 sources, 137 producer logs, three kernel records and 37 axiom reports.")
    print("Recomputed all 32 Jacobians, inverses and 288 pivot or output degrees using exact integers.")
    data["AllEndpointAudit"] = raw(e / "AllEndpointAudit.lean")
    order.append("AllEndpointAudit")
    closure(order, data, ["AllEndpointAudit"])
    return data, order


EIGHT = HERE / "Eight"
EIGHT_PIN = "3ba3cdf345508f262b545147410f5fbd3b0a12bf157ebc961abfde6ae6d11a75"


def eight_sources(earlier):
    inventory(EIGHT, 384, EIGHT_PIN)
    table = ed.read(EIGHT / "sources.json")
    data, graph = {}, {}
    for m, h in table["sources"].items():
        fn = ed.filename(m)
        if m in earlier:
            b = earlier[m]
        elif m.startswith("StructureCompetition."):
            b = raw(ed.SC / fn)
        else:
            b = raw(EIGHT / "src" / fn)
        check(digest(b) == h, m + " source")
        data[m] = b
        graph[m] = [d for d in ed.IMPORT.findall(b.decode()) if d.split(".")[0] not in ed.EXTERNAL]
    check(len(data) == 587 and len(table["roots"]) == 28 and len(data.keys() & earlier.keys()) == 147,
          "history source inventory")
    order = list(TopologicalSorter(graph).static_order())
    closure(order, data, table["roots"])
    return data, order


def pairs(directory, data, count, ledger=None):
    exits = {p.stem for p in directory.glob("*.exit")}
    check(len(exits) == count and {p.stem for p in directory.glob("*.log")} == exits, directory)
    names = []
    for m in sorted(exits):
        check(m in data, m)
        for ext in ("exit", "log"):
            p = directory / (m + "." + ext)
            b = raw(p)
            if ledger is not None:
                check(ledger["receipts/" + p.name] == digest(b), p.name)
            if ext == "exit":
                check(b == b"0\n", m + " exit")
            else:
                names.extend(ed.reports(b))
    return names


def roster(data, e):
    r = e / "Roster"
    ledger = ed.hashes(r / "SHA256SUMS")
    check(len(ledger) == 520, "roster ledger")
    for name in ("mathlib-pin.txt", "order.txt", "kernel-object-hashes.json"):
        check(digest(raw(r / name)) == ledger[name], name)
    check(raw(r / "mathlib-pin.txt").decode().strip() == ed.MATHLIB, "Mathlib pin")
    seq = raw(r / "order.txt").decode().splitlines()
    check(len(seq) == sum(n.startswith("src/") and n.endswith(".lean") for n in ledger) == 384,
          "roster import count")
    for m in seq:
        check(ledger["src/" + ed.filename(m).as_posix()] == digest(data[m]), m)
    closure(seq, {m: data[m] for m in seq}, ["FinalSieve"])
    records = ed.read(r / "kernel-object-hashes.json")
    check(len(records) == 51 and "FinalSieve" in records, "roster object list")
    for m, h in records.items():
        check(m in seq and re.fullmatch(r"[0-9a-f]{64}", h) and
              (r / "receipts" / (m + ".exit")).is_file(), m)
    for i in range(22, 32):
        n = f"receipts/SieveRow{i:03}.batch-covered"
        b = raw(r / n)
        check(ledger[n] == digest(b) and b.decode().split() ==
              ["SieveRow021", digest(data["SieveRow021"]), records["SieveRow021"]], n)
    names = pairs(r / "receipts", data, 51, ledger)
    for leaf in ("row0_0", "all_actual_generic_eight_programs"):
        check("MF25.ChapterSix.Table56." + leaf in names, leaf)


def flag_evidence(data, e):
    r = e / "General"
    original = ed.hashes(r / "LEAN.SHA256SUMS")
    check(len(original) == 25, "general flags")
    expected, prior = [], []
    for n, h in original.items():
        m = Path(n).stem
        check(n == f"source/{m}.lean" and digest(data[m]) == h, n)
        if m == "OriginalHistory56":
            continue
        rows = ed.hashes(r / "logs" / (m + ".sha"))
        log = f"logs/{m}.log"
        obj = f"objects/{m}.olean"
        check(rows[n] == h and re.fullmatch(r"[0-9a-f]{64}", rows[obj]), n)
        check(rows[log] == digest(raw(r / log)), log)
        expected.extend([q + ": OK" for q in [n, obj, log]])
        prior.extend(ed.reports(raw(r / log)))
    check(sorted(expected) == sorted(raw(r / "compiled-manifest.log").decode().splitlines()), "flag objects")
    replay = raw(r / "replay.log")
    names = ed.reports(replay)
    check(ed.LEAN.encode() in replay and sorted(prior) == sorted(names) and len(names) == 49, "flag reports")
    for endpoint in ("FlagFiber.thirty_two_finite", "UpperComplete.unlisted_word_thin",
                     "UpperComplete.original_density_iff_words"):
        check("MF25.ChapterSix." + endpoint in names, endpoint)


def reverse_evidence(data, e):
    r = e / "Nine"
    hashes = ed.hashes(r / "SHA256SUMS")
    check(len(hashes) == 89, "inverse list")
    count = 0
    for n, h in hashes.items():
        if not n.endswith(".lean"):
            continue
        m = ("StructureCompetition." + n.split("StructureCompetition/")[-1][:-5].replace("/", ".")
             if "StructureCompetition/" in n else Path(n).stem)
        check(digest(data[m]) == h, n)
        count += 1
    check(count == 56, "inverse graph")
    pairs(r / "receipts", data, 13, hashes)
    probes = ed.reports(raw(r / "receipts/ReverseAllNine.log"))
    check(len(set(probes)) == 18, "nine paired targets")
    remaining = pairs(e / "Reverse", data, 22)
    check(len(set(remaining)) == 22, "further inverse targets")
    suffix = ".any_realization_exact"
    solved = [s.removeprefix("MF25.ChapterSix.HistoryJets.").removesuffix(suffix)
              for s in probes + remaining if s.endswith(suffix)]
    full = {m.removeprefix("End") for m in data if re.fullmatch(r"End(?:Path|Tilt)\d+", m)}
    check(len(solved) == 31 and set(solved) == full - {"Path25"}, "inverse coverage")
    names = []
    for f in sorted((e / "Words").glob("*.log")):
        check(f.stem in data, f)
        names.extend(ed.reports(raw(f)))
    check("MF25.ChapterSix.PhysicalWord.all_strict_open" in names and
          "MF25.ChapterSix.UpperComplete.dense_iff_fixed_word_approximation" in names, "exact words")
    check(sum(s.endswith(".exact_gate_history") for s in names) == 32, "strict histories")


def eight(data32):
    data, order = eight_sources(data32)
    e = EIGHT / "Evidence"
    roster(data, e)
    flag_evidence(data, e)
    reverse_evidence(data, e)
    print("Eight verified 587 source identities and the finite sieve, flags and 31 saved inverse reports.")
    return data, order


def main():
    from histories import verify_history
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", choices=["Open32", "Eight", "History"])
    parser.add_argument("--packages", type=Path, default=ed.SC / ".lake/packages")
    args = parser.parse_args()
    opened = open32()
    packets = {"Open32": opened, "Eight": eight(opened[0]), "History": verify_history()}
    if args.build:
        data, order = packets[args.build]
        with tempfile.TemporaryDirectory(prefix="chapter-six-") as directory:
            ed.build_graph(args.build, args.packages.resolve(), Path(directory).resolve(), data, order)
        print("Fresh compilation and kernel replay passed.")
    else:
        print("Archive and arithmetic checks only. No Lean invocation.")


if __name__ == "__main__":
    main()
