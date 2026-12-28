"""Validate the chapter guide and the six retained first-chapter inventories."""
import base64
import csv
from functools import cache
from hashlib import sha256
import io
import json
from pathlib import Path
import re
import zlib

HERE = Path(__file__).resolve().parent
NEW, ROOT = HERE.parent, HERE.parent.parent
BOOK = ROOT / "Monograph"
PIN = "1db9f5746ef8837db109cad9c0d26cd3082177a80ccf4965471cc42a8000272c"
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATH = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def require(ok, name):
    if not ok:
        raise ValueError(name)


def sha(data):
    return sha256(data).hexdigest()


@cache
def read(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def table(data):
    return list(csv.DictReader(io.StringIO(data.decode("utf8")), delimiter="\t"))


def source(unit):
    require(all(v.isidentifier() for v in unit.split(".")), unit)
    loc = Path(unit.replace(".", "/") + ".lean")
    files = [p / loc for p in (BOOK / "Legacy4371", BOOK, ROOT / "StructureCompetition/Lean")]
    hits = [p for p in files if p.is_file()]
    require(len(hits) == 1, unit + " location")
    return hits[0]


def evidence():
    raw = read(HERE / "Index.json")
    require(sha(raw) == PIN, "guide pin")
    index = json.loads(raw)
    data, declarations = {}, {}
    for group, pins in index["evidence"].items():
        package = BOOK / group
        files = {n: read(package / n) for n in pins}
        require({n: sha(t) for n, t in files.items()} == pins, group + " records")
        data[group] = json.loads(files["AUDIT.json"])
        declarations[group] = table(files["DECLARATIONS.tsv"])
    matrix = read(HERE / "Claims.tsv")
    require(sha(matrix) == index["table"], "source table")
    return data, declarations, table(matrix)


def audits(data, named):
    legacy = "Legacy4371"
    core = data[legacy]["sha256"]
    identity = sha(json.dumps(core, sort_keys=True, separators=(",", ":")).encode())
    broad = {k[:-5].replace("/", "."): v for k, v in core.items() if k.endswith(".lean")}
    for f in ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "verify.py"]:
        require(sha(read(BOOK / legacy / f)) == core[f], f)
    results, checked = {}, {}
    for c, a in data.items():
        require(a["lean"] == LEAN and a["mathlib"] == MATH and a["trust"] == 0, c + " versions")
        require(set(a["axioms"]) <= ALLOWED, c + " axiom inventory")
        if c != legacy:
            require(a["core_source_sha256"] == identity, c + " common core")
            script = BOOK / "verify_package.py" if c == "RealDegrees" else BOOK / c / "check.py"
            require(a["check_script_sha256"] == sha(read(script)), c + " verifier")
            if "package_checker_sha256" in a:
                require(a["package_checker_sha256"] == sha(read(BOOK / "verify_package.py")), c)
        modules = broad if c == legacy else a["sha256"]
        upstream = a.get("upstream_sha256", {})
        require(sorted(a["replayed"]) == sorted(modules), c + " replayed set")
        require(sorted(a.get("upstream_replayed", [])) == sorted(upstream), c + " upstream set")
        for row in (modules, upstream):
            for name, h in row.items():
                require(checked.setdefault(name, h) == h and sha(read(source(name))) == h, name)
        require(len(named[c]) == a["named_proofs"] <= a["print_axioms"], c + " named proofs")
        for item in named[c]:
            unit = item["module"]
            require(unit in modules, unit)
            line = int(item.get("ported_line") or item["line"])
            lines = read(source(unit)).decode().splitlines()
            require(0 < line <= len(lines) and item["declaration"].split(".")[-1] in lines[line-1],
                    item["declaration"])
            require(item["axioms"] == "-" or set(item["axioms"].split(",")) <= ALLOWED, "axioms")
        results["Monograph/" + c + "/AUDIT"] = set(modules.values())
        results["Monograph/" + c + "/Upstream"] = set(upstream.values())
    return results, len(checked)


def crosswalk(sets, rows):
    for c in "12789":
        group = json.loads(read(NEW / f"EditionOne/Chapter0{c}/sources.json"))
        sets["EditionReplay" + c] = set(group["modules"].values())
    pack = read(NEW / "SevenRecord/Record.b64")
    require(sha(pack) == "e67f72072362d67b289ef1f8f33525fb0c8c18ef07a025e6a23c802b409d4f30",
            "seven record")
    files = json.loads(zlib.decompress(base64.b64decode(pack.strip(), validate=True)))
    sets["SevenRecord"] = set(json.loads(base64.b64decode(files["hashes.json"], validate=True)).values())
    more = {"Chapter04": "Chapter04/Evidence/manifest.json", "Upper": "Evidence/Upper/manifest.json",
            "FirstChapter": "FirstChapter/Index.json", "FixedAReceipts": "FixedA/SourceMap.json",
            "PairNorms": "PairNorms/Index.json"}
    for k, f in more.items():
        sets[k] = set(re.findall(r'"([a-f0-9]{64})"', read(NEW / f).decode("utf8")))
    positions, seen = set(), set()
    for r in rows:
        path = r["file"]
        require(r["section"].startswith(("1.", "2.", "7.", "8.", "9.")), "chapter")
        require(path.startswith(("Monograph/", "MonographV2/", "StructureCompetition/Lean/"))
                and path.endswith(".lean") and ".." not in path and "\\" not in path, path)
        raw = read(ROOT / path)
        h = sha(raw)
        require(r["source_sha256"] == h, path)
        lines = raw.decode("utf8").splitlines()
        i = int(r["line"])
        require(0 < i <= len(lines) and r["declaration"].split(".")[-1] in lines[i-1], path + " name")
        for tag in r["evidence"].split(","):
            require(h in sets.get(tag, set()), path + " record " + tag)
        positions.add((path, i))
        seen.add(tuple(r.values()))
    require(len(rows) == len(seen) == 280 and len(positions) == 222, "guide coverage")
    require(len(set(f for f, _ in positions)) == 144, "sources")


def verify(data, named, rows):
    sets, count = audits(data, named)
    crosswalk(sets, rows)
    return dict(mappings=len(rows), declarations=sum(map(len, named.values())),
                replayed=sum(len(a["replayed"]) for a in data.values()), distinct_inputs=count)


if __name__ == "__main__":
    print("Source guide", verify(*evidence()))
