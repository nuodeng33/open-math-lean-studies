"""Check a Clopen compatibility bundle without network access (Python >= 3.11)."""
import hashlib
import json
import pathlib
import re
import tarfile
import tomllib

HERE = pathlib.Path(__file__).resolve().parent

def require(condition, what):
    if not condition:
        raise SystemExit(f"Check failed for {what}")

def digest(src):
    return hashlib.sha256(src).hexdigest()

def index(path):
    pairs = []
    for line in path.read_text(encoding="utf-8").splitlines():
        value, name = line.split("  ", 1)
        require(re.fullmatch(r"[0-9a-f]{64}", value), name)
        require(pathlib.PurePosixPath(name).as_posix() == name and
                not name.startswith("/") and "\\" not in name and
                ".." not in name.split("/"), name)
        pairs.append((name, value))
    require(len(dict(pairs)) == len(pairs), path.name)
    return dict(pairs)

def archive(path):
    with tarfile.open(path, "r:gz") as t:
        found = {}
        for m in t:
            require(m.isfile() and not m.name.startswith("/") and m.name not in found, m.name)
            require(".." not in m.name.split("/") and "\\" not in m.name, m.name)
            found[m.name] = t.extractfile(m).read()
    return found

def verify():
    files = index(HERE / "SHA256SUMS")
    require(len(files) == 2, "release file count")
    for k, v in files.items():
        require(digest((HERE / k).read_bytes()) == v, k)
    lean_file, = (k for k in files if k.endswith("-lean432-verified.tar.gz"))
    n = int(lean_file.split("-")[0][2:])
    op, expected, paths = {10: ("OP-00127", 277, 35), 19: ("OP-00131", 240, 51)}[n]
    stem = f"TR{n}-{op}"
    require(lean_file == stem + "-lean432-verified.tar.gz", "problem selection")
    tex = archive(HERE / (stem + "-TeX.tar.gz"))
    require(set(tex) == {"main.tex"}, "paper bundle")
    require(all(s in tex["main.tex"] for s in [b"0009-0004-9123-7093",
            b"pdfauthor={Minrui Xu}", b"zenodo.25578336", b"AI assistance"]), "attribution")

    data = archive(HERE / lean_file)
    logs = HERE / "verification"
    require({p:digest(v) for p,v in data.items()} == index(logs / f"tr{n}-4.32.0.sha256"), "files")
    meta = tomllib.loads(data["preprint.toml"].decode())
    require(data["preprint.toml"] == (logs / "preprint.toml").read_bytes(), "submission copy")
    require(meta["submission"]["problems"] == [op] and meta["statements"][0]["problem"] == op,
            "problem ID")
    require(meta["lean"]["toolchain"] == data["lean-toolchain"].decode().strip() ==
            "leanprover/lean4:v4.32.0", "toolchain")
    require(meta["lean"]["entry_modules"] == ["TensorFrontiers"], "entry module")
    target = f"TensorFrontiers.TR{n}.answer"
    require(meta["statements"][0]["lean"] == target, "theorem")
    lake = tomllib.loads(data["lakefile.toml"].decode())
    require("--trust=0" in lake["moreLeanArgs"], "kernel trust")
    deps = json.loads(data["lake-manifest.json"])["packages"]
    require(any(p["name"] == "mathlib" and p["rev"] == "81a5d257c8e410db227a6665ed08f64fea08e997"
                for p in deps), "Mathlib revision")

    sources = {k[:-5].replace("/", "."): value for k, value in data.items() if k.endswith(".lean")}
    require(len(sources) == expected and len(data) == expected + 4, "module count")
    digests = {}
    active = set()
    def check_module(name):
        if name in digests:
            return
        require(name not in active, name)
        active.add(name)
        val = sources[name]
        require(not re.search(rb'\b(sorry|sorryAx|admit|axiom|implemented_by|extern|unsafe|native_decide|ofReduceBool|ofReduceNat)\b', val), name)
        imports = [mod for mod in re.findall(r'^(?:public )?import (?:all )?([\w.]+)\s*$', val.decode(), re.M)
                   if mod.partition(".")[0] in ("TensorFrontiers", "StructureCompetition")]
        for m in imports:
            check_module(m)
        digests[name] = digest(val + b"\n" + " ".join(digests[d] for d in imports).encode())
        active.remove(name)
    check_module("TensorFrontiers")
    require(set(digests) == set(sources), "import closure")
    build = (logs / "build.txt").read_text(encoding="utf-8")
    require(digests == dict(re.findall(r'^([\w.]+) ([a-f0-9]{64})$', build, re.M)), "build hashes")
    audit = (logs / f"audit{n}.txt").read_text(encoding="utf-8")
    require(sorted(re.findall(r"^MODULE (\S+)$", audit, re.M)) == sorted(sources), "audit coverage")
    axs = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", audit, re.M))
    require(len(axs) == 3 and target in axs and all(set(v.split(", ")) <=
        {"propext", "Classical.choice", "Quot.sound"} for v in axs.values()), "named axioms")
    require(f"PASS {expected} modules" in audit, "declaration audit")
    require(len(set(re.findall(r'^PROOF (\S+) -> (\S+)$', audit, re.M))) == paths, "paths")
    for mode in ("fresh", "refs"):
        replay = (logs / f"tr{n}-{mode}.txt").read_text(encoding="utf-8")
        require(digests["TensorFrontiers"] in replay and "Exit status 0" in replay, mode)
        if mode == "fresh":
            require("replaying TensorFrontiers with --fresh" in replay, mode)
        else:
            require(sorted(re.findall(r"^replaying (\S+)$", replay, re.M)) == sorted(sources), mode)
    print(f"PASS {op} · {expected} project modules · {paths} dependency paths.")
    print("These checks bind sources to saved reports. For kernel replay follow README.md.")

if __name__ == "__main__":
    verify()
