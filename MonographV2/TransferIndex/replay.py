"""Compare the 265 original systems with the archived Lean statements and their callers.
This verifier is a source and input comparison only. It never runs or trusts a solver.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ARCHIVE = "cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425"
HISTORICAL = "3083838f4e49fcc649cc31b5eca207a5a32388ff2d055d73205552a1f0c2960f"
SOURCES = "8b2db09524cc650e96fe747c5086e41915e6546a6dc97a78108c9e44eb78162a"
TRANSFER = "MultiplicationBudget.BReflection.TransferCerts."


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return sha256(data).hexdigest()


def unique(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate JSON key")
    return result


def loads(data):
    return json.loads(data, object_pairs_hook=unique)


def text_bytes(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def pinned(path, expected):
    data = text_bytes(path)
    require(digest(data) == expected, path.name + " digest")
    return data


def read_archive(raw):
    require(digest(raw) == ARCHIVE, "ReviewB digest")
    rows = loads(lzma.decompress(raw))
    require(len(rows) == 335, "ReviewB size")
    return rows


def source_path(name, record):
    bucket = record["bucket"]
    patterns = {
        "Batches": r"BReflection\.TransferCerts\.Batch[0-9]{2}",
        "Maps": r"BReflection\.(?:Ninth|TenthG)ArchiveMap[0-9]{2}",
        "Consumers": r"BReflection\.(?:Ninth|TenthG)ConsumeBatch[0-9]{2}",
    }
    require(bucket in patterns and re.fullmatch(patterns[bucket], name), "source name")
    return HERE / "Inputs" / bucket / (name.split(".")[-1] + ".lean.txt")


def sources():
    records = loads(pinned(HERE / "Evidence/Sources.json", SOURCES))["modules"]
    require(Counter(r["bucket"] for r in records.values()) ==
            {"Consumers": 24, "Maps": 8, "Batches": 14}, "source inventory")
    paths = {name: source_path(name, r) for name, r in records.items()}
    require(set(paths.values()) == {p for p in (HERE / "Inputs").rglob("*") if p.is_file()},
            "unexpected or missing source")
    return {name: pinned(paths[name], row["source"]).decode("utf8")
            for name, row in records.items()}


def parse_row(row, variables, prime):
    terms = {}
    for term in re.findall(r"[+-]?[^+-]+", row.strip().replace(" ", "")):
        coefficient = -1 if term.startswith("-") else 1
        exps = [0]*len(variables)
        for token in term.lstrip("+-").split("*"):
            if token.isdecimal():
                coefficient *= int(token)
            else:
                variable, sep, exponent = token.partition("^")
                exps[variables.index(variable)] += int(exponent) if sep else 1
        require(max(exps) < 32, "exponent too large")
        key = tuple(exps)
        terms[key] = (terms.get(key, 0)+coefficient) % prime
    return {k: c for k, c in terms.items() if c}


def words(text):
    values = [int(x.strip(), 0) for x in text.split(",") if x.strip()]
    require(all(x >= 0 for x in values), "negative word")
    return values


def decode(raw, n, p, fuel):
    result = {}
    require(raw >= 0 and 0 < n <= 10 and 1 < p < 2**14, "encoding parameters")
    while raw:
        raw, term = divmod(raw, 2**64)
        key, value = divmod(term, 2**14)
        require(0 < value < p and key < 32**n, "term outside declared ring")
        exponents = tuple((key >> (5*j)) & 31 for j in range(n))
        require(exponents not in result, "duplicate monomial")
        result[exponents] = value
    require(len(result) <= fuel, "truncated row")
    return result


def compare_system(index, raw, source, ident, name, metadata, original):
    group, tag, text = original[:3]
    slots, char, polys = text.split("\n", 2)
    variables, p = slots.split(","), int(char)
    n = len(variables)
    goal = metadata[-1]
    require(metadata == [group, tag, p, slots, goal], "historical system")
    require(name == f"sys{index:03d}_{group}_{tag}" and ident == f"{index:03d}", "system name")
    marker = f"lemma {name}_cert : checkSystemDAG {p} {n} "
    match = re.findall(re.escape(marker) + r"([0-9]+) " + name + r"_orig ", source)
    require(len(match) == 1, name + " checker parameters")
    fuel = int(match[0])
    typed = [decode(x, n, p, fuel) for x in raw]
    expected = [parse_row(row, variables, p) for row in polys.split(",") if row.strip()]
    require(typed == expected, name + " equation comparison")
    ideal = (f"Ideal.span {{g | ∃ raw ∈ {name}_orig, g = spolyToMvPoly {p} {n} "
             f"(unpackSPoly {fuel} raw)}} :=")
    require(ideal in source, name + " generator statement")
    if goal == "1":
        theorem = name + "_unit_ideal"
        statement = f"theorem {theorem} : (1 : MvPolynomial (Fin {n}) (ZMod {p})) ∈"
        proof = f"systemDAG_one_mem_ideal {p} {n} {fuel} {name}_orig"
    else:
        require(index in (179, 187) and goal == "afsnm", "direction targets")
        theorem = name + "_dir_ideal"
        statement = f"theorem {theorem} : ∀ tc ∈ {name}_targets,"
        proof = f"systemDAG_vars_mem_ideal {p} {n} {fuel} {name}_orig"
        target = source.split("def " + name + "_targets", 1)
        require(len(target) == 2, name + " target table")
        table = target[1].split(marker, 1)[0]
        actual = re.findall(r"\(\[\(([0-9]+), 1\)\],", table)
        require([int(x) for x in actual] == [32**variables.index(x) for x in goal],
                name + " directional monomials")
        require(f"spolyToMvPoly {p} {n} tc.1 ∈" in source, name + " direction expression")
    require(source.count(statement) == 1 and source.count(proof) == 1, name + " theorem")
    return dict(id=index, key=name, row_sha256=digest(text.encode()), characteristic=p,
                variables=variables, fuel=fuel, goal=goal, theorem=TRANSFER+theorem,
                equations=len(typed), terms=sum(map(len, typed)),
                theorem_line=source[:source.index(statement)].count("\n")+1)


def equations(snapshot, archive, old):
    require(old["sha256"] == ARCHIVE and old["count"] == 335 and old["matched"] == 265,
            "historical scope")
    rows, encoded = {}, {}
    for number in range(1, 15):
        module = f"BReflection.TransferCerts.Batch{number:02d}"
        src = snapshot[module]
        require("public import BReflection.TransferSoundness" in src, module + " import")
        for name, ident, body in re.findall(r"(?m)^def (sys([0-9]+)_\w+)_orig : List ℕ := \[([^\]]*)\]", src):
            i = int(ident)
            require(i not in rows and str(i) in old["systems"], "unexpected or repeated system")
            raw = words(body)
            row = compare_system(i, raw, src, ident, name, old["systems"][str(i)], archive[i])
            rows[i] = dict(row, module=module)
            encoded[i] = raw
    require(set(rows) == set(range(335))-set(old["remaining"]) ==
            set(map(int, old["systems"])), "baseline IDs")
    require((len(rows), sum(x["equations"] for x in rows.values()),
             sum(x["terms"] for x in rows.values())) == (265, 2775, 24891), "term totals")
    return rows, encoded


def referrals(snapshot, rows, encoded):
    maps = {}
    for module, src in snapshot.items():
        if "ArchiveMap" not in module:
            continue
        for ident, body in re.findall(r"(?m)^def orig_a([0-9]+)\s*:\s*List ℕ\s*:=\s*\[([^\]]*)\]", src):
            i = int(ident)
            require(i not in maps, "duplicate local map")
            maps[i] = (module, words(body))
    result = {}
    for module, src in snapshot.items():
        if "ConsumeBatch" not in module:
            continue
        imports = re.findall(r"(?m)^import (BReflection\.TransferCerts\.Batch[0-9]+)$", src)
        require(len(imports) == 1, module + " batch")
        require(imports[0].endswith(module[-7:]), module + " batch number")
        kind = "Ninth" if ".Ninth" in module else "TenthG"
        uses = re.findall(r"(?m)^theorem consume_a([0-9]+)\b", src)
        require(bool(uses), module + " no references")
        for ident in uses:
            i = int(ident)
            require(i not in result and i in maps and i in rows, "referral ID")
            row = rows[i]
            key = row["key"]
            map_name, raw = maps[i]
            require(row["module"] == imports[0] and row["goal"] == "1", key + " goal")
            require(raw == encoded[i] and map_name.startswith("BReflection."+kind), key + " words")
            require("import "+map_name+"\n" in src, key + " map import")
            n, p, fuel = len(row["variables"]), row["characteristic"], row["fuel"]
            theorem = f"consume_a{ident}"
            section = src.split("theorem "+theorem+" ", 1)
            require(len(section) == 2, theorem)
            proof = section[1].split("#print axioms "+theorem, 1)[0]
            for expected in (
                f"chartTerms mode_a{ident} j",
                f"chartVal x ∘ slot_a{ident}",
                f"have horig : {TRANSFER}{key}_orig=orig_a{ident} := by rfl",
                f"unpackSPoly {fuel} raw=unpackSPoly 512 raw",
                f"have hraw := kills_a{ident} x",
                f"rawIdeal_unit_no_solution (p:={p}) (n:={n}) (uFuel:={fuel}) {TRANSFER}{key}_orig x",
                f"exact {TRANSFER}{key}_unit_ideal"):
                require(expected in proof, theorem + " correspondence " + expected)
            mapping = snapshot[map_name]
            section = mapping.split(f"theorem kills_a{ident} ", 1)
            require(len(section) == 2, key + " reduction")
            kill = section[1].split(":= by", 1)[0]
            for expected in (f"mode_a{ident}", f"slot_a{ident}", f"orig_a{ident}",
                             f"evalSPoly {n} x (unpackSPoly 512 raw)"):
                require(expected in kill, key+" map statement "+expected)
            result[i] = dict(id=i, consumer=module, caller=theorem, mapping=map_name,
                             reduction="kills_a"+ident, module=imports[0], target=row["theorem"],
                             line=src[:src.index("theorem "+theorem+" ")].count("\n")+1)
    require(len(result) == 61 and len({r["consumer"] for r in result.values()}) == 24,
            "consumer totals")
    return [result[i] for i in sorted(result)]


def reconstruct(archive):
    old = loads(pinned(HERE / "Evidence/HistoricalSystems.json", HISTORICAL))
    snapshot = sources()
    data = read_archive(Path(archive).read_bytes())
    rows, encoded = equations(snapshot, data, old)
    links = referrals(snapshot, rows, encoded)
    return {"systems": [rows[i] for i in sorted(rows)], "referrals": links}


def inspect(repo, archive=None):
    raw = archive or repo / "Monograph/ABC/ReviewB/bases.json.xz"
    result = reconstruct(raw)
    require(loads(text_bytes(HERE / "Evidence/Index.json")) == result, "recorded index")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parent.parent)
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    inspect(args.repo.resolve(), args.archive)
    print("Source correspondence passed for 265 systems in 14 batches, 2,775 equations, 24,891 terms.")
    print("All 61 references in 24 consumers match the original input words and theorem names.")
    print("This check does not replay Lean proofs.")
