"""Verify agreement on proof objects and recover the chapter and statement index."""

from pathlib import Path
from graphlib import TopologicalSorter
import json
import hashlib
import base64
import zlib
import re

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
ROOT = MONO.parent
GIT = "https://github.com/nuodeng33/open-math-lean-studies/blob/"
SOURCES = {
    "NineKernel": "NineCharts",
    "PrefixKernel": "AffinePrefix",
    "OrbitKernel": "InputOrbits",
    "MarkKernel": "ChapterTenMarks",
    "ClosingKernel": "ClosingSections",
    "OriginalTenKernel": "OriginalTen",
    "SignKernel": "SignDetails",
    "FiberKernel": "FiberDetails",
    "OrdinaryKernel": "OrdinaryFold",
    "PhysicalKernel": "PhysicalFive",
    "PhysicalConclusion": "PhysicalFive",
    "PhysicalSupplement": "PhysicalFive",
    "FamilyKernel": "FamilyBound",
    "GuardKernel": "SeedGuards",
    "AlternateKernel": "MarkAlternate",
}
HOMES = {
    "orbit": MONO / "InputOrbits/Lean",
    "lower": MONO / "Chapter05/PrefixFull/src",
    "physical": MONO / "PhysicalFive/Lean",
    "prefix": MONO / "AffinePrefix/Lean",
    "old": ROOT / "StructureCompetition/Lean",
    "handoff": ROOT
    / "StructureCompetition/Handoff/Chapter10/StructureCompetition/Lean",
    "marks": MONO / "ChapterTenMarks/Lean",
    "closing": MONO / "ClosingSections/Lean",
    "fiber": MONO / "FiberDetails/Lean",
}
LIBS = {"Lean", "Init", "Mathlib", "Std", "Batteries", "Qq", "Aesop"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M
)
PINS = "0d99bcad3c6934162ece0aa6edc92b10003f27c9a86d06523784928b163cfd45"


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def agree(d, k, v, label):
    if k in d:
        need(d[k] == v, label + " " + k)
    else:
        d[k] = v


def book_section(chart, n, q):
    if chart == "FamilyBound":
        return "10.5.2"
    if chart == "SeedGuards":
        return "10.8.1"
    if chart == "MarkAlternate":
        return "10.6.1"
    if chart == "NineCharts":
        return "3.1" if n.startswith("Nine") else "3.5"
    if chart == "AffinePrefix":
        return "6.6" if n.startswith("Root") else "10.5.1"
    if chart == "InputOrbits":
        return "10.5.1" if n == "PrefixWitness" else "10.5.2"
    if chart == "ChapterTenMarks":
        if n.startswith("SevenEquality"):
            return "10.6"
        if n.startswith(
            (
                "SevenSection",
                "SevenMark",
                "Weak",
                "PertColumn",
                "PertPivot",
                "PertActual",
                "PertNormal",
                "PertStack",
                "ActualWeak",
                "AllPert",
                "AllWeak",
                "PertSample",
            )
        ):
            return "10.6.1"
        return "10.6.2"
    if chart == "OriginalTen":
        return {
            "PencilSelection": "10.8.1",
            "SharedReadout": "10.9",
            "MomentComparison": "10.10",
            "TranslatedMatrices": "10.10.1",
            "IsolatedGaps": "10.11",
        }[n.split(".")[1]]
    if chart == "SignDetails":
        if q.endswith("endpoint_unique"):
            return "10.4"
        return {
            "ExactMirror": "10.3",
            "OddLag": "10.3.2",
            "FourRecurrence": "10.4.1",
            "SpectrumBridge": "10.4.3",
        }[n]
    if chart == "ClosingSections":
        if "FirstFactor" in n:
            return "10.8.1"
        if "Pair" in n:
            return "10.8.2"
        if n.split(".")[-1].startswith(
            ("OD", "Dyadic", "SignedTail", "SevenWindow", "RationalInterval")
        ):
            return "10.8.1"
        return "10.11"
    if chart == "FiberDetails":
        if n.startswith("Fold"):
            return "10.11"
        if n.startswith("Seven"):
            return "10.6.1"
        return "10.8.1"
    if chart == "OrdinaryFold":
        return "10.11"
    if chart == "PhysicalFive":
        return "10.7"
    raise ValueError(chart)


def line_number(raw, q):
    text = raw.decode("utf8").splitlines()
    suffix = q.split(".")
    for start in range(len(suffix)):
        pattern = re.compile(
            r"\b(?:def|theorem|lemma|abbrev)\s+(?:[\w.]+\.)?"
            + re.escape(".".join(suffix[start:]))
            + r"(?![\w.])"
        )
        hits = [i for i, l in enumerate(text, 1) if pattern.search(l)]
        if len(hits) == 1:
            return hits[0]
        declarations = [
            i for i in hits if re.search(r"\b(?:theorem|lemma)\s+", text[i - 1])
        ]
        if len(declarations) == 1:
            return declarations[0]
    raise ValueError("ambiguous location " + q)


def source(chart, n, origin, digest, chapter):
    need(all(s.isidentifier() for s in n.split(".")), "module name")
    f = Path(*n.split(".")).with_suffix(".lean")
    if origin == "chapter":
        info = chapter[n]
        home = {
            "here": MONO / "Chapter03/Lean",
            "legacy": ROOT / "Monograph/Legacy4371",
        }[info["root"]]
    elif origin == "source":
        home = MONO / chart / "Lean"
    else:
        home = HOMES[origin]
    raw = (home / f).read_bytes().replace(b"\r\n", b"\n")
    if origin == "chapter":
        need(sha(raw) == info["source"], "unprepared source")
        if info.get("all_crlf"):
            raw = raw.replace(b"\n", b"\r\n")
        elif info.get("final_crlf"):
            raw = raw[:-1] + b"\r\n"
    need(sha(raw) == digest, n + " source hash")
    return (home / f).relative_to(ROOT).as_posix(), raw


def outputs(blob):
    data = base64.b64decode(blob, validate=True)
    z = zlib.decompressobj()
    b = z.decompress(data, 110_000_000)
    need(
        z.eof and not z.unused_data and not z.unconsumed_tail, "compressed proof record"
    )
    return json.loads(b)


def validate(results, products, goals, files):
    need(set(results) == set(products) == set(files), "module coverage")
    need(len(files) == 3227 and len(goals) == 1626, "scope totals")
    for n, (a, b) in results.items():
        need(a >= b >= 0, n + " declaration count")
        need(
            ".olean" in products[n]
            and all(re.fullmatch("[0-9a-f]{64}", v) for v in products[n].values()),
            n + " proof objects",
        )
    for q, ax in goals.items():
        need(
            isinstance(ax, list) and sorted(set(ax)) == ax and set(ax) <= AXIOMS,
            q + " axiom set",
        )


def tsv(columns, rows):
    lines = ["\t".join(columns)]
    for row in rows:
        need(len(row) == len(columns), "row shape")
        v = list(map(str, row))
        need(not any(re.search(r"[\t\r\n]", s) for s in v), "unexpected separator")
        lines.append("\t".join(v))
    return ("\n".join(lines) + "\n").encode("utf8")


def check_ordered(objects, sources, identities):
    path = MONO / "OrderedConclusionReceipts"
    index = (path / "Index.json").read_bytes()
    need(
        sha(index)
        == "30a7b38df45b88390358a8c8e40685fa7e21e0657aa243836e750387aab841f1",
        "ordered index",
    )
    blob = (path / "Receipt.b64").read_bytes()
    need(
        sha(blob) == json.loads(index)["packages"][0]["files"]["Receipt.b64"],
        "ordered record",
    )
    r = outputs(blob)
    need(
        (r["checker"], json.dumps(r["identity"], sort_keys=True)) in identities,
        "ordered checker",
    )
    common = sorted(objects.keys() & r["products"].keys())
    need(len(common) == 295, "intersection")
    for n in common:
        need(sources[n] == r["sources"][n], n + " parent source")
        need(objects[n] == r["products"][n], n + " parent proof objects")
    need(len(r["products"]) == 5946, "ordered scope")
    return common


def collect(pins):
    chapter = load(MONO / "Chapter03/Evidence/manifest.json")["modules"]
    plans = {
        folder: load(MONO / folder / "Plan.json")["modules"]
        for folder in set(SOURCES.values())
    }
    objects, rows, goals, sources = {}, {}, {}, {}
    graph, by_module, matches = {}, {}, {}
    endpoints = []
    counts = []
    identities = set()
    for k, chart in SOURCES.items():
        path = MONO / (k + "Receipts")
        index = (path / "Index.json").read_bytes()
        scope = (MONO / k / "Scope.json").read_bytes()
        need([sha(index), sha(scope)] == pins[k], k + " manifests")
        spec = json.loads(scope)
        selected = spec["checks"]
        where = {q: n for n, qs in selected.items() for q in qs}
        need(len(where) == sum(map(len, selected.values())), k + " duplicate goal")
        modules = spec["files"]
        need(
            len(set(modules)) == len(modules) and set(modules) <= plans[chart].keys(),
            k + " plan",
        )
        locations = {}
        for n in modules:
            origin, digest = plans[chart][n]
            sourcepath, b = source(chart, n, origin, digest, chapter)
            agree(sources, n, digest, "source disagreement")
            direct = sorted(
                {
                    dep
                    for dep in IMPORT.findall(b.decode("utf8"))
                    if dep.partition(".")[0] not in LIBS
                }
            )
            agree(graph, n, direct, "import disagreement")
            if n in selected:
                for q in selected[n]:
                    locations[q] = (sourcepath, line_number(b, q))
            by_module.setdefault(n, set()).add(k)
        covered = set()
        audited = set()
        total = 0
        parts = json.loads(index)["packages"]
        for item in parts:
            d = path / item["part"]
            need(
                set(item["files"]) == {"Receipt.b64", "Kernel.json", "Accepted.json"},
                "packet files",
            )
            bb = {p: (d / p).read_bytes() for p in item["files"]}
            need(
                {p: sha(b) for p, b in bb.items()} == item["files"], k + " content hash"
            )
            r = outputs(bb["Receipt.b64"])
            accepted = json.loads(bb["Accepted.json"])
            need(
                r["base"] == spec["revision"]
                and sorted(r["products"]) == sorted(modules),
                k + " scope",
            )
            need(r["part"] == item["part"] == accepted["part"], k + " worker")
            need(accepted["sha256"] == item["files"]["Receipt.b64"], "record digest")
            need(
                r["kernel"] == json.loads(bb["Kernel.json"])
                and len(r["kernel"]) == accepted["batches"],
                "log agreement",
            )
            identities.add((r["checker"], json.dumps(r["identity"], sort_keys=True)))
            for n, v in r["products"].items():
                agree(objects, n, v, "object disagreement")
            total += accepted["batches"]
            for n, row in accepted["rows"].items():
                need(n in modules and n not in covered, k + " module repetition")
                covered.add(n)
                agree(rows, n, row, "declaration disagreement")
                matches.setdefault(n, []).append(k + "/" + item["part"])
            for q, ax in accepted["goals"].items():
                need(
                    q in where and q not in audited and q not in goals,
                    k + " unexpected goal",
                )
                n = where[q]
                need(
                    n in accepted["rows"],
                    "declaration and audit belong to different workers",
                )
                audited.add(q)
                goals[q] = ax
                filename, lineno = locations[q]
                target = GIT + r["base"] + "/" + filename + "#L" + str(lineno)
                sec = book_section(chart, n, q)
                ident = "SC-" + sha((n + "\n" + q).encode())[:16]
                endpoints.append(
                    (
                        ident,
                        sec,
                        q,
                        n,
                        target,
                        " ".join(ax),
                        k,
                        item["part"],
                        item["run"],
                    )
                )
        need(audited == set(where), k + " named results")
        counts.append(
            (
                k,
                chart,
                len(modules),
                len(covered),
                total,
                len(audited),
                spec["revision"],
            )
        )
    need(len(identities) == 1, "checker or compiler mismatch")
    common = check_ordered(objects, sources, identities)
    validate(rows, objects, goals, sources)
    names = list(TopologicalSorter(graph).static_order())
    need(sorted(names) == sorted(sources), "missing import")
    need(len(set(row[0] for row in endpoints)) == len(goals), "statement ID collision")

    def ordered(row):
        return (tuple(map(int, row[1].split("."))), row[2], row[3])

    return {
        "SharedOrdered.tsv": tsv(
            ["module", "source_sha256", "olean_sha256"],
            [(n, sources[n], objects[n][".olean"]) for n in common],
        ),
        "Statements.tsv": tsv(
            [
                "id",
                "section",
                "declaration",
                "module",
                "lean_statement",
                "axioms",
                "scope",
                "worker",
                "run",
            ],
            sorted(endpoints, key=ordered),
        ),
        "Modules.tsv": tsv(
            [
                "module",
                "source_sha256",
                "olean_sha256",
                "declarations",
                "theorems",
                "imports",
                "graphs",
                "kernel_workers",
            ],
            [
                (
                    n,
                    sources[n],
                    objects[n][".olean"],
                    *rows[n],
                    " ".join(graph[n]),
                    " ".join(sorted(by_module[n])),
                    " ".join(sorted(matches[n])),
                )
                for n in sorted(names)
            ],
        ),
        "Scopes.tsv": tsv(
            [
                "scope",
                "project",
                "build_modules",
                "kernel_modules",
                "batches",
                "selected_declarations",
                "source_commit",
            ],
            counts,
        ),
    }


def main():
    data = (HERE / "Pins.json").read_bytes()
    need(sha(data) == PINS, "manifest pins")
    expected = collect(json.loads(data))
    for path, b in expected.items():
        need(b == (HERE / path).read_bytes(), path + " mismatch")
    print(
        "Integrated statement index",
        len(expected["Statements.tsv"].splitlines()) - 1,
        "records,",
        len(expected["Modules.tsv"].splitlines()) - 1,
        "distinct modules",
    )


if __name__ == "__main__":
    main()
