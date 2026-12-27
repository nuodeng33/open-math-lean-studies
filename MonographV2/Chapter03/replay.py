"""Validate the recorded Chapter 3 graph and optionally rebuild the entire closure."""
from __future__ import annotations

import argparse
from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LOCK = Path("StructureCompetition/Lean")
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
FLAGS = ["-j1", "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-R", "."]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = {"Lean", "Init", "Mathlib", "Std", "Batteries", "Qq", "Aesop"}
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)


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


def source(repo, name, info):
    roots = {"here": HERE / "Lean", "legacy": repo / "Monograph/Legacy4371",
             "shift": repo / "MonographV2/Shift/Lean",
             "finite": repo / "MonographV2/Finite/Lean", "core": repo / LOCK}
    key = info["root"]
    require(key in roots, key)
    data = normalized(roots[key] / file_for(name))
    require(digest(data) == info["source"], name + " source")
    if info.get("all_crlf"):
        require(info.get("final_crlf") and data.endswith(b"\n"), name + " line endings")
        data = data.replace(b"\n", b"\r\n")
    elif info.get("final_crlf"):
        data = data[:-1]+b"\r\n"
    require(digest(data) == info["compiled_source"], name + " compiled source")
    return data


def clean(text, name):
    require(not re.search(r"(?im)(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx)\b",
                          text), name)


# Both row files unfold the same definition in QuarterRankModel. The shared
# client QuarterRankHead imports both. Keep both generated equation records.
# Both shape proofs use the same Laurent coefficient function.
ACTUAL = "MF25.ReflectionSixthPacket.Source.Calc.actual.eq_1"
ACTUAL_DIGEST = "f1caec63586740d162903b967d38e8cbc132b880d2e40d90112f55b906179bfa"
ELL = "MF25.ReflectionSixthPacket.RatJet.Sixth.ell.eq_1"
ELL_DIGEST = "bbf33471c92568114081453cf467e324094468bf3ab94d06eee28b1e017ec39a"
DIVISION_FIELDS = ({"MF25.ReflectionSixthPacket.Source.Division." + field + ".eq_1"
                    for field in ("k", "N", "projected", "l", "J", "Q", "D", "Remainder")} |
                   {"MultiplicationBudget.BRowBridge.shiftR" + str(i) + ".eq_1" for i in (1, 2, 3)})
DIVISION_DIGEST = "4fbccacca4d73f480d53c3f5e3a50bbe60152ffb2bd9e3ad4d2be3d7445fdc8f"
SEVENTH = "MultiplicationBudget.BReflection.QuarterRank.seventh.eq_1"
SEVENTH_DIGEST = "81e760207d13092a8bd7b229750545f617e85ce127e813abaf3d0711a5b1e923"


def validate_audit(text, counts):
    clean(text, "audit")
    labels = re.findall(r"^MODULE (\S+) (\d+)$", text, re.M)
    require(len(labels) == len(counts) and {k: int(v) for k, v in labels} == counts,
            "audit module list")
    entries = [json.loads(s[5:]) for s in text.splitlines() if s.startswith("DECL ")]
    require(Counter(d["module"] for d in entries) == Counter(counts), "declaration count")
    require(all(d["module"] in counts for d in entries), "extra module")
    named = Counter(x["name"] for x in entries)
    require(len({(x["module"], x["name"]) for x in entries}) == len(entries),
            "duplicate declaration in one module")
    # Some imports synthesize an equation theorem for a common definition
    # independently. Only unnamed source locations on these rows may recur.
    repeated = {n for n,c in named.items() if c > 1}
    if SEVENTH in named or {"QuarterRankRowsM", "QuarterRankRowsH"} <= counts.keys():
        pair = [x for x in entries if x["name"] == SEVENTH]
        require(digest(text.encode()) == SEVENTH_DIGEST and len(pair) == 2 and
                {x["module"] for x in pair} == {"QuarterRankRowsM", "QuarterRankRowsH"} and
                all(x.get("theorem") is True and "line" in x and x["line"] is None
                    and x["axioms"] == ["propext"] for x in pair), "seventh equation")
    if ELL in named or {"SixthPacketFirstShape", "SixthPacketDeepShape"} <= counts.keys():
        pair = [x for x in entries if x["name"] == ELL]
        require(digest(text.encode()) == ELL_DIGEST and len(pair) == 2 and
                {x["module"] for x in pair} == {"SixthPacketFirstShape", "SixthPacketDeepShape"} and
                all(x.get("theorem") is True and "line" in x and x["line"] is None
                    and x["axioms"] == ["propext", "Classical.choice", "Quot.sound"] for x in pair), "shared jet equation")
    divisions = {"SixthBranchTransform", "SixthBranchNatural"}
    if not DIVISION_FIELDS.isdisjoint(named) or divisions <= counts.keys():
        require(digest(text.encode()) == DIVISION_DIGEST, "division transcript")
        for field in DIVISION_FIELDS:
            pair = [x for x in entries if x["name"] == field]
            require(len(pair) == 2 and {x["module"] for x in pair} == divisions and
                    all(x.get("theorem") is True and "line" in x and x["line"] is None and
                        x["axioms"] == ["propext", "Classical.choice", "Quot.sound"] for x in pair),
                    "shared division equation")
    inputs = {"SixthBranchSpecialize", "SixthBranchCandidates"}
    if ACTUAL in repeated or inputs <= counts.keys():
        pair = [x for x in entries if x["name"] == ACTUAL]
        require(digest(text.encode()) == ACTUAL_DIGEST and len(pair) == 2 and
                {x["module"] for x in pair} == inputs and
                all(x.get("theorem") is True and "line" in x and x["line"] is None and
                    x["axioms"] == ["propext", "Classical.choice", "Quot.sound"] for x in pair),
                "shared evaluation equation")
    others = repeated - DIVISION_FIELDS - {SEVENTH, ELL, ACTUAL}
    for d in entries:
        if d["name"] in others:
            require(d["module"].startswith("FirstRank.") and d["theorem"] is True
                    and "line" in d and d["line"] is None and d["axioms"] == ["propext"]
                    and re.fullmatch(r"MultiplicationBudget\.BReflection\.FirstRank\.row(?:[0-9]|1[0-3])\.eq_1",
                                     d["name"]), "conflicting declaration")
    declared = [(x["name"], sorted(x["axioms"])) for x in entries]
    lines = re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                       text, re.M)
    printed = [(name, sorted(a.strip() for a in axioms.split(",") if a.strip())) for name, axioms in lines]
    require(printed == declared, "incomplete or misordered axiom report")
    require(all(set(v) <= ALLOWED and len(set(v)) == len(v) for _,v in printed), "unexpected axiom")
    # Shared generated names are never eligible as named claims.
    return {x["name"]: (x["module"], set(x["axioms"])) for x in entries
            if x["theorem"] and x["name"] not in repeated}


def spells_claim(text, name):
    # A namespace prefix may be supplied by the surrounding section.
    parts = name.split(".")
    suffixes = {".".join(parts[i:]) for i in range(len(parts))}
    return any(label in suffixes for label in
               re.findall(r"\b(?:lemma|theorem)\s+([^\s(:]+)(?=\s|\(|:)", text))


def validate_kernel(text, modules):
    clean(text, "kernel")
    names = re.findall(r"^replaying (\S+)$", text, re.M)
    require(sorted(names) == sorted(modules), "kernel target list")


def graph_order(graph, targets):
    indeps = set(targets)
    done = set()
    outside = set()
    for mod in targets:
        require(mod in graph and mod not in done, "graph module")
        for dep in graph[mod]:
            if dep in indeps:
                require(dep in done, "import order")
            else:
                outside.add(dep)
        done.add(mod)
    visited = set()
    while outside:
        mod = outside.pop()
        require(mod not in indeps, "graph target in exterior closure")
        if mod not in visited:
            visited.add(mod)
            outside.update(graph[mod])


def validate_method(evidence, name, info, raw):
    if info.get("method") == "Lean.Kernel.Environment.replay graph":
        order = info["modules"]
        require(2 <= len(order) <= 64 and len(order) == len(set(order)) and
                set(order) == set(info["objects"]), name + " graph targets")
        require(name == "Graph_" + digest("|".join(order).encode())[:24], name)
        require(raw.decode().splitlines() == ["replaying " + m for m in order], name)
        require(info["checker"] == digest(normalized(evidence / "GraphReplay.lean")) ==
                "8265c8f945773e397f131fb853531340625a6fa8fcc75d06821da30863fb8e8a", name)
        require(info["lean"] == "9f17e82cc15a9b041196ed12899cee65db0791847a3777fbe1953d1aebaf7c9c", name + " checker runtime")
        require(info["checker_object"] == "76ce36adce4033272a401fc6e316826b2ae1d7e48ea0d6213e85acf07b316118",
                name + " checker module")
    elif info.get("method") == "LeanChecker.replayFromImports sequential":
        order = info["modules"]
        require(2 <= len(order) <= 4 and len(order) == len(set(order)) and
                set(order) == set(info["objects"]), name + " independent group")
        require(name == "Sequential_" + digest("|".join(order).encode())[:24], name)
        require(raw.decode().splitlines() == ["replaying " + m for m in order], name)
        require(info["checker"] == digest(normalized(evidence / "ExactReplayGroup.lean")) ==
                "3375f089aa5bb53147b3b254486a0e07ddfd42040f5517e25f3dc0b875fc7698", name)
    elif info.get("method") == "LeanChecker.replayFromImports":
        require(len(info["objects"]) == 1, name + " independent target")
        require(raw.decode().splitlines() == ["replaying " + next(iter(info["objects"]))], name)
        require(info["checker"] == digest(normalized(evidence / "ExactReplay.lean")) ==
                "75211b0b77a953167cb25da51c23599995954ba08a9ffceee1fc7d10fe7e6a70", name)
    else:
        require(info["method"] == "leanchecker -v", name + " checker method")


def verify_history(repo, info, name, row):
    for k in ("receipt", "object", "source"):
        require(re.fullmatch(r"[0-9a-f]{64}", row[k]), name + " receipt")
    require(row["object"] == info["object"] and row["source"] == info["compiled_source"], name)
    if row["kind"] == "shift":
        shared = repo / "MonographV2/Shift/Evidence"
        group = loads(shared / "manifest.json")["checks"]["Shift"]
        old = normalized(shared / "Kernels/Shift.txt")
        require(digest(old) == row["receipt"] == group["log"], name + " shared replay")
        require(group["exit"] == 0 and group["objects"][name] == row["object"], name + " replay")
        validate_kernel(old.decode(), group["objects"])
    elif row["kind"] == "prior":
        transcript = normalized(HERE / "Evidence/Prior" / (name + ".txt"))
        require(digest(transcript) == row["log"], name + " prior transcript")
        clean(transcript.decode(), name + " prior")
        if row.get("paired"):
            header = normalized(HERE / "Evidence/Prior" / (name + ".receipt.txt"))
            output = normalized(HERE / "Evidence/Prior" / (name + ".compiler.txt"))
            require(row["receipt"] == digest(header) and row["compiler"] == digest(output),
                    name + " paired receipt")
            pairs = [line.split(None, 1) for line in header.decode().splitlines()]
            hashes = {v[0] for v in pairs if len(v) == 2}
            require({row[k] for k in ("source", "object", "compiler", "log")} <= hashes,
                    name + " historical source, object or log")
            require(transcript.decode().splitlines() in ([], ["replaying "+name]),
                    name + " original transcript")
            clean(output.decode(), name + " historical compiler")
        if row["verbose"]:
            validate_kernel(transcript.decode(), [name])
            require("CHECKER_EXIT=0" in transcript.decode(), name + " prior exit")
    else:
        require(row["kind"] in {"stage", "library"}, name + " unknown history")


def check_019(repo, text):
    import lzma
    blob = (repo / "Monograph/ABC/ReviewB/bases.json.xz").read_bytes()
    archive = digest(blob)
    require(archive == "cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425", "ReviewB source")
    group, name, buf = json.loads(lzma.decompress(blob))[19][:3]
    original = digest(buf.encode())
    require(original == "3d9d76f0c22854efd9f13b9361a724bb47fc8b5ae032acf3f13b9f7ec8c1accb", "system 19")
    require((group, name) == ("reflection_balanced_complete", "main"), "chart 19")
    names, p, polys = buf.split("\n", 2)
    require((names, p) == ("d,x,f,h,v,u,t,s,r,c", "31"), "variables 19")
    names = names.split(",")
    polys = [word.strip() for word in polys.split(",") if word.strip()]
    matches = re.findall(r"(?m)^def orig : List ℕ := \[([^\]]+)\]$", text)
    require(len(matches) == 1, "one designated list of originals")
    nums = [q.strip() for q in matches[0].split(",")]
    require(len(nums) == len(polys) == 11, "all eleven rows")
    lengths = []
    for literal, poly in zip(nums, polys):
        require(re.fullmatch(r"0x[0-9a-f]+", literal), "packed input")
        n = int(literal, 16)
        decoded = {}
        last = -1
        while n:
            n, term = divmod(n, 2**80)
            key, coeff = divmod(term, 2**14)
            require(0 < coeff < 31 and last < key < 2**50, "canonical wide term")
            last = key
            decoded[tuple(key >> (5*i) & 31 for i in range(10))] = coeff
        exact = {}
        for word in poly.split("+"):
            coeff = 1
            powers = [0]*10
            for atom in word.strip().split("*"):
                if atom.isdigit():
                    coeff *= int(atom)
                else:
                    var, _, exp = atom.partition("^")
                    require(var in names and (not exp or exp.isdigit()), "exponents 19")
                    powers[names.index(var)] += int(exp or 1)
            exps = tuple(powers)
            require(exps not in exact and 0 < coeff < 31, "canonical original")
            exact[exps] = coeff
        require(decoded == exact, "system 19 polynomial")
        lengths.append(len(decoded))
    require(sum(lengths) == 1305, "system 19 term count")
    return dict(archive=archive, original=original, lengths=lengths, id=19, variables=names, prime=31)


def check_boundary019(repo, upper, lower):
    def unpack(text, width, count):
        matches = re.findall(r"(?m)^def orig : List ℕ := \[([^\]]+)\]$", text)
        require(len(matches) == 1, "designated generator list")
        words = matches[0].split(",")
        require(len(words) == 11, "eleven boundary generators")
        out = []
        for word in words:
            word = word.strip()
            require(re.fullmatch(r"0x[0-9a-f]+", word), "packed boundary input")
            row = {}
            n = int(word, 16)
            prev = -1
            while n:
                n, term = divmod(n, 1 << width)
                key, coeff = divmod(term, 1 << 14)
                require(prev < key < (1 << (5*count)) and 0 < coeff < 31, "canonical boundary term")
                row[tuple((key >> (5*j)) & 31 for j in range(count))] = coeff
                prev = key
            out.append(row)
        return out

    data = loads(repo / "MonographV2/Finite/Evidence/manifest.json")
    cases = [row for row in data["cases"] if row["index"] == 0]
    require(len(cases) == 1, "source system 000")
    case = cases[0]
    require(case["row_sha256"] == "1835e16aebd6b3b02ed39cb06e9d1ae874e42481fb0e4fb58381d2776b49fc26",
            "system 000 source")
    require(case["variables"] == list("bdfgxtcsr") and case["word_bits"] == 64 and case["prime"] == 31
            and case["endpoint_module"] == "CF000.Final" and set(case["goals"]) == {"1"}, "boundary target")
    main = unpack(upper, 80, 10)
    old = unpack(lower, 64, 9)
    indices = [3, 0, 2, 4, 1, 6, 9, 7, 8]
    wide = []
    for row in old:
        temp = {}
        for exps, val in row.items():
            key = [0]*10
            for src, dst in enumerate(indices):
                key[dst] = exps[src]
            temp[tuple(key)] = val
        wide.append(temp)
    expected = [dict(p) for p in main]
    for i in (1, 2, 3):
        require(all(key[5] in (0, 1) for key in main[i]), "u must enter linearly")
        expected[i] = {key[:5]+(0,)+key[6:]: val for key, val in main[i].items() if key[5]}
    for i, j, factor, shift in [(7, 0, -1, 1), (10, 8, 3, 0), (10, 9, 3, 0)]:
        for expo, coeff in main[j].items():
            key = expo[:-1]+(expo[-1]+shift,)
            expected[i][key] = (expected[i].get(key, 0)+factor*coeff) % 31
            if not expected[i][key]:
                del expected[i][key]
    require(expected == wide, "boundary substitutions and row operations")
    require(sum(map(len, wide)) == 1220, "system 000 term count")
    return dict(system=0, rows=list(map(len, wide)), order=indices, source=case["row_sha256"])


# The two independent clients of FirstSliceMatrix019 both requested the
# equation lemmas of coeffH and restE. FirstSliceJoint019 imports both clients
# (the second via FirstSliceUnit019). Lean checked this joint environment.
# FirstRank.Point and SecondPoleLinkBase independently generated the
# equation for StagesB.src₁. It has no axiom dependencies. Require all
# original records of each client and disallow treating one as a claim.
# These two clients simplify under the same regularity predicate.
# The automatically generated congruence has no source declaration.
EQUATION_CLIENTS = {
    "SixthBranchNatural": ("SixthEquationsAudit8d4f7b10d899", DIVISION_DIGEST),
    "SixthBranchParity": ("SixthParityAudit1f5b353e5020",
        "58f72333f6f22abd5571fb9bcb532b972e3049e45e298decd402dfc4b328d98e"),
    "FirstPoleEscape": ("PoleEscapeAudit83c82252c970",
        "1f700a768000207c225701e0465fbb58759ee4704cca8283429e638c5240c736"),
    "FirstPoleFilter": ("PoleSeriesInspect2725f99f85bd",
        "aaa93fb82d89e2cd2f75d25c2e9a91d907153f24d3b3ed07679993dc50978d52"),
    "FirstRank.Point": ("FirstDVRPlain",
        "980a1b933663830b84512c889e27dcc0333e3b4488af74303415d7ea0ac9b94f"),
    "SecondPoleLinkBase": ("SecondPoleAudit34e8a3537b52b3",
        "767c5e492d9dd9bd74fb5cdf80e3c8e3cc4d130d478f8e231843693bb9b730b2"),
    "FirstSlicePair019": ("FirstSliceUnit019Group",
        "107b1d253f00f314c6b7720e923b5b2c04c520bd7e78217f4127c3b2292859eb"),
    "FirstSliceCover019": ("FirstSliceJoint019Group",
        "384df0a02175d920392e5b851f4e6091860d93827bf9950a7993d0df51ea94fc"),
}
CUT_EQUATIONS = {"MultiplicationBudget.BReflection.TransferWide.System019.Cut." + n + ".eq_1"
             for n in ("coeffH", "restE")}

SRC_EQUATIONS = {"MultiplicationBudget.StagesB.src₁.eq_1"}
REGULAR_CONGRUENCE = {"MultiplicationBudget.BReflection.GeometricMass.regular.congr_simp"}
VECTOR_CASES = {"MF25.ReflectionSixthPacket.Source.Division.vector.match_1.congr_eq_" + str(i)
                for i in range(1, 12)}
VECTOR_EQUATIONS = VECTOR_CASES | {"MF25.ReflectionSixthPacket.Source.Division." + name + ".eq_1"
                                   for name in ("A", "B", "vector")}
EQUATIONS = CUT_EQUATIONS | SRC_EQUATIONS | REGULAR_CONGRUENCE | VECTOR_EQUATIONS


def generated_equations(audit, raw, claims):
    items = [json.loads(s[5:]) for s in raw.decode().splitlines() if s.startswith("DECL ")]
    selected = [x for x in items if x["name"] in EQUATIONS]
    modules = {m for m,(k,_) in EQUATION_CLIENTS.items() if k == audit}
    if not selected and not modules:
        return set()
    require(len(modules) == 1, "unrecognized equation client")
    m = next(iter(modules))
    src = m in {"FirstRank.Point", "SecondPoleLinkBase"}
    congruence = m in {"FirstPoleEscape", "FirstPoleFilter"}
    equations = REGULAR_CONGRUENCE if congruence else (SRC_EQUATIONS if src else CUT_EQUATIONS)
    if m in {"SixthBranchNatural", "SixthBranchParity"}:
        equations = VECTOR_EQUATIONS
    allowed = [] if src else ["propext", "Classical.choice", "Quot.sound"]
    require(all(x["module"] == m and x.get("theorem") is True and "line" in x
                and x["line"] is None and x["axioms"] == ([] if x["name"] in VECTOR_CASES else allowed)
                for x in selected), "equation signature")
    require(len(selected) == len(equations) and {x["name"] for x in selected} == equations, "missing equation")
    require(EQUATIONS.isdisjoint(claims), "generated equation presented as a claim")
    require(digest(raw) == EQUATION_CLIENTS[m][1], "unexpected equation audit")
    return modules


def inspect(repo):
    evidence = HERE / "Evidence"
    data = loads(evidence / "manifest.json")
    require(data["lean"] == LEAN and data["mathlib"] == MATHLIB and data["flags"] == FLAGS,
            "toolchain")
    require((repo / LOCK / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1",
            "Lean release")
    pins = {x["name"]: x["rev"] for x in loads(repo / LOCK / "lake-manifest.json")["packages"]}
    require(pins == data["pins"] and pins["mathlib"] == MATHLIB, "Lake lock")
    modules, graph, sources = data["modules"], {}, {}
    for name, info in modules.items():
        text = source(repo, name, info).decode()
        sources[name] = text
        imports = list(dict.fromkeys(IMPORT.findall(text)))
        require(imports == info["imports"], name + " imports")
        require(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\bnative_decide\b", text), name)
        require(re.fullmatch(r"[0-9a-f]{64}", info["object"]), name + " object hash")
        if info["root"] in {"here", "finite", "shift"}:
            require(info["exit"] == 0 and digest(info["stdout"].encode()) == info["elaboration"],
                    name + " strict")
            clean(info["stdout"], name)
        graph[name] = [k for k in imports if k.split(".")[0] not in EXTERNAL]
        require(all(k in modules for k in graph[name]), name + " closure")
        require({k: modules[k]["object"] for k in graph[name]} == info["imports_checked"],
                name + " dependency object")
    order = list(TopologicalSorter(graph).static_order())
    visited = set()
    todo = list(data["roots"])
    while todo:
        n = todo.pop()
        if n not in visited:
            require(n in graph, n + " root")
            visited.add(n)
            todo.extend(graph[n])
    require(visited == set(modules), "module outside the closure")
    verified, audited, theorems = set(), {}, {}
    for name, info in data["checks"].items():
        require(name.isidentifier(), name)
        raw = normalized(evidence / "Kernels" / (name + ".txt"))
        require(digest(raw) == info["log"] and info["exit"] == 0, name)
        validate_kernel(raw.decode(), info["objects"])
        validate_method(evidence, name, info, raw)
        if info["method"] == "Lean.Kernel.Environment.replay graph":
            graph_order(graph, info["modules"])
            for m in info["modules"]:
                require(not source(repo, m, modules[m]).lstrip().startswith(b"module"), "multipart target")
        for m, h in info["objects"].items():
            require(m not in verified and modules[m]["object"] == h, m + " replayed object")
            verified.add(m)
    for m, info in data["reused"].items():
        require(m not in verified, m + " repeated replay")
        verify_history(repo, modules[m], m, info)
        verified.add(m)
    require(verified == set(modules), "unverified module")
    clients = set()
    for name, info in data["audits"].items():
        require(name.isidentifier(), name)
        raw = normalized(evidence / "Audits" / (name + ".lean"))
        out = normalized(evidence / "Audits" / (name + ".txt"))
        require(info["source"] == digest(raw) and info["log"] == digest(out) and info["exit"] == 0,
                name + " audit hashes")
        require(b"#print axioms" in raw, name + " print command")
        thms = validate_audit(out.decode(), info["counts"])
        for m, count in info["counts"].items():
            require(m not in audited or audited[m] == count, m + " conflicting audit")
            audited[m] = count
        clients.update(generated_equations(name, out, data["claims"]))
        for t, value in thms.items():
            if t in EQUATIONS:
                continue
            require(t not in theorems or theorems[t] == value, t + " conflicting axiom report")
            theorems[t] = value
    require(clients == set(modules).intersection(EQUATION_CLIENTS), "client equation coverage")
    require(set(audited) == {m for m, d in modules.items() if d["root"] in {"here", "finite", "shift"}},
            "uninspected module")
    require(sum(audited.values()) == data["declarations"], "declaration total")
    for name, info in data["claims"].items():
        require(theorems.get(name) == (info["module"], set(info["axioms"])), name)
        require(spells_claim(sources[info["module"]], name), name + " source")
    require(len(data["claims"]) > 0, "empty theorem map")
    if "baseline265" in data:
        table = repo / "MonographV2/TransferIndex/Evidence/Index.json"
        require(data["baseline265"] == digest(normalized(table)) ==
                "8e15f49bb5ebf672fe24c4f887b4ef1c97d4a67868c8aafc4f8d1f06a8725f1d", "transfer index")
        for row in loads(table)["systems"]:
            module, name = row["module"], row["theorem"]
            require(data["claims"][name]["module"] == module, name + " original endpoint")
            file = repo / "MonographV2/TransferIndex/Inputs/Batches" / (module.split(".")[-1]+".lean.txt")
            require(digest(normalized(file)) == modules[module]["source"], name + " batch input")
    if "NW019S.Prepare" in modules:
        key = "NW019S.Prepare"
        require(check_019(repo, source(repo, key, modules[key]).decode()) == data["input019"], "exact inputs")
    if "FirstBoundary019" in modules:
        require("CF000.Final" in modules and "CF000.Original" in modules, "old unit certificate")
        values = [source(repo, k, modules[k]).decode() for k in ("NW019S.Prepare", "CF000.Original")]
        require(check_boundary019(repo, *values) == data["boundary019"], "boundary reduction")
    if "FirstResidueAxes" in modules:
        row = data["axes"]
        require(row["rows"] == 37 and row["systems"] == list(range(211, 217)), "six projective systems")
        require(row["checker"] == digest(normalized(HERE / "axes_check.py")), "projective comparison")
        require(row["archive"] == digest((repo / "Monograph/ABC/ReviewB/bases.json.xz").read_bytes()) ==
                "cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425", "ReviewB archive")
    if "SixthPacketFirstShape" in modules and "SixthPacketDeepShape" in modules:
        columns = data["packet_columns"]
        require(columns["checker"] == digest(normalized(HERE / "packet_columns.py")), "initial rows")
        require(columns["generator"] == digest(normalized(repo / "MonographV2/Shift/derive_rows.py")),
                "packet generator")
        require(columns["tests"] == 4, "packet tests")
        for kind, count in (("First", 168), ("Deep", 82)):
            row = columns["charts"][kind]
            require(row["terms"] == count and row["stdout"].endswith(
                f"initial terms {count}\nTwo altered inputs rejected.\n"), kind)
    if "SecondOriginalTerminalLabels" in modules:
        columns = data["terminal_columns"]
        require(columns["terms"] == 34 and columns["tests"] == 4, "terminal coefficient scope")
        require(columns["checker"] == digest(normalized(HERE / "terminal_columns.py")), "terminal script")
        require(columns["generator"] == digest(normalized(repo / "MonographV2/Shift/derive_rows.py")),
                "division generator")
    return data, order


def execute(args, cwd, env):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = p.stdout.decode("utf8", "replace").replace("\r\n", "\n")
    require(p.returncode == 0, (args[0], p.returncode, text[-2000:]))
    clean(text, args[-1])
    return text


def build(repo, packages, data, order):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(name, None)
    lock = repo / LOCK
    require(LEAN in execute(["lean", "--version"], lock, env), "Lean commit")
    prefix = Path(execute(["lean", "--print-prefix"], lock, env).strip())
    binaries = prefix / "bin"
    with tempfile.TemporaryDirectory(prefix="chapter03-") as tmp:
        dest = Path(tmp)
        libs = [dest]
        for name, pin in data["pins"].items():
            checkout = packages / name
            require(execute(["git", "rev-parse", "HEAD"], checkout, env).strip() == pin, name)
            require(not execute(["git", "status", "--porcelain", "-uno"], checkout, env), name)
            path = checkout / ".lake/build/lib/lean"
            if path.is_dir():
                libs.append(path)
        env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
        for j, m in enumerate(order, 1):
            print(f"{j}/{len(order)} {m}", flush=True)
            src = file_for(m)
            (dest / src).parent.mkdir(exist_ok=True, parents=True)
            (dest / src).write_bytes(source(repo, m, data["modules"][m]))
            execute([binaries / "lean", *FLAGS, "-o", src.with_suffix(".olean"), src], dest, env)
        for name, info in data["audits"].items():
            probe = Path(name + "Inspection.lean")
            (dest / probe).write_bytes(normalized(HERE / "Evidence/Audits" / (name + ".lean")))
            text = execute([binaries / "lean", *FLAGS, probe], dest, env)
            fresh = validate_audit(text, info["counts"])
            for goal, claim in data["claims"].items():
                if claim["module"] in info["counts"]:
                    require(fresh.get(goal) == (claim["module"], set(claim["axioms"])), goal)
        ml = packages / "mathlib/.lake/build/lib/lean"
        env["LEAN_PATH"] = os.pathsep.join(map(str, [ml, prefix / "lib/lean", *[x for x in libs if x != ml]]))
        for family in sorted({m.split(".")[0] for m in order}):
            print(f"Replaying {family}", flush=True)
            text = execute([binaries / "leanchecker", "-v", family], dest, env)
            validate_kernel(text, [m for m in order if m.split(".")[0] == family])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parent.parent)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    root = args.repo.resolve()
    meta, ordered = inspect(root)
    print("Verified saved records for", len(ordered), "modules, including", len(meta["reused"]),
          "reused records,", meta["declarations"], "audited declarations and", len(meta["claims"]), "claims.")
    if args.build:
        build(root, (args.packages or root / LOCK / ".lake/packages").resolve(), meta, ordered)
        print("Rebuild and independent replay passed.")
