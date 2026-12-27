"""Check the original system 019 from the eleven ordered equations.
The input check and the first 25 arithmetic blocks do not prove the unit ideal.
"""
from __future__ import annotations
import argparse, concurrent.futures as futures, collections, hashlib, importlib.util
import json, lzma, os, re, shutil, subprocess, time, zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PIN = "844f1516e7fa78b7a33c9a4022a7b973dc4f74cd430dd8611180b5896012e67b"
SUPPORT = "9fdd5ef075cc3c4780422924d834da02e617a50e7ba96b71aa436623cbad2c73"
ORIGIN = "3d9d76f0c22854efd9f13b9361a724bb47fc8b5ae032acf3f13b9f7ec8c1accb"
FAN = "2cc53b399c9ef584e3055387899ae7de0e6a078cc123319d0d0f4141b942e538"
EARLY = "1c92435b43a4d245a20f4366d01784788ddd449258e771b005544da706fa0961"
GOAL = "MultiplicationBudget.BReflection.TransferWide.System019.sys019_reflection_balanced_complete_main_unit_ideal"
IMPS = re.compile(r"^(?:(?:public|meta) )*import (?:all )?([\w.]+)\s*$", re.M)
SLICE = 12000
STRICT = re.compile(r"(?m)^\s*(?:(?:public|private|meta|noncomputable|protected)\s+)*(?:axiom|sorry|admit|unsafe)\b|\bnative_decide\b|\bsorryAx\b")


def hashfile(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1048576), b""):
            h.update(b)
    return h.hexdigest()


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def code(path):
    return digest(path.read_bytes().replace(b"\r\n", b"\n"))


def library(repo):
    f = repo/"MonographV2/LargeJobs/jobs.py"
    require(code(f)==SUPPORT, "arithmetic verifier")
    spec = importlib.util.spec_from_file_location("large_jobs",f)
    j = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(j)
    return j


def original(j, repo, files, complete):
    f = repo / j.BASES
    require(hashfile(f) == j.ORIGINAL, "ReviewB data")
    all_cases = json.loads(lzma.decompress(f.read_bytes()))
    require(len(all_cases) == 335, "original inventory")
    group, name, text, *_ = all_cases[19]
    require((group, name) == ("reflection_balanced_complete", "main")
            and digest(text.encode()) == ORIGIN, "system identity")
    labels, p, rows = text.split("\n", 2)
    vs = labels.replace(" ", "").split(",")
    eqs = [r for r in rows.split(",") if r.strip()]
    require(vs == list("dxfhvutsrc") and p.strip() == "31" and len(eqs) == 11, "coordinates")

    def compare(root):
        data = files[root].decode()
        lists = re.findall(r"(?m)^def orig : List ℕ := \[(.*)\]\r?$", data)
        require(len(lists) == 1, root + " list")
        raw = [s.strip() for s in lists[0].split(",")]
        require(len(raw) == 11 and all(re.fullmatch("0x[0-9a-f]+", s) for s in raw), "encoding")
        count = 0
        for i, (eq, digit) in enumerate(zip(eqs, raw, strict=True)):
            want = j.parse_row(eq, vs, 31)
            require(j.decode(int(digit, 16), 10, 31, 2502, 80) == want, root + " row " + str(i))
            count += len(want)
        require(count == 1305, "term count")
        return raw

    first = compare("NW019S.Prepare")
    if complete:
        require(compare("NW019T.Prepare") == first, "endpoint generator list")
        body = " ".join(files["NW019T.Final"].decode().split())
        statement = ("theorem " + GOAL.split(".")[-1] +
                     " : (1 : MvPolynomial (Fin 10) (ZMod 31)) ∈ Ideal.span "
                     "{g | ∃ t ∈ ReviewCut.orig, g = spolyToMvPoly 31 10 (unpackSPoly 2502 t)} := by")
        require(statement in body and "rw [ReviewCut.inputs_equal] exact Enlarged.Dictionary.cut_unit_ideal" in body,
                "original unit ideal statement")
        require("theorem cutReached : Good s v3500 := p3500" in files["FirstSlicePrefixAnchor019"].decode(),
                "prefix anchor")

def load(repo, phase):
    j = library(repo)
    require(code(ROOT / "Plan.json") == PIN and phase in ("pilot", "all"), "plan identity")
    plan = j.loads(ROOT / "Plan.json")
    require(plan["origin"] == FAN and plan["early"] == EARLY and plan["cut"] == 3500
            and plan["original_sha256"] == ORIGIN and plan["theorem"] == GOAL
            and plan["root"] == "NW019T.Final" and plan["strict_flags"] == j.FLAGS[:-2], "inputs")
    require((repo/j.LOCK/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1", "release")
    require({q["name"]:q["rev"] for q in j.loads(repo/j.LOCK/"lake-manifest.json")["packages"]}
            == plan["pins"] and plan["pins"]["mathlib"] == j.MATHLIB, "pinned packages")
    length = 108 if phase == "pilot" else 1160
    files, graph = {}, {}
    ext = set(plan["imports"])
    for i, entry in enumerate(plan["archives"]):
        if len(files) == length:
            break
        path = ROOT / entry["name"]
        require(path.name == f"Proof{i:02d}.zip" and path.stat().st_size == entry["bytes"]
                and hashfile(path) == entry["sha"], "archive " + path.name)
        start = len(files)
        inputs = plan["entries"][start:start+entry["count"]]
        with zipfile.ZipFile(path) as source:
            require(source.namelist() == [j.file_for(e["module"]).as_posix() for e in inputs],
                    path.name + " archive order")
            for e in inputs:
                name = e["module"]
                require(name not in files, "repeated module")
                raw = source.read(j.file_for(name).as_posix())
                require(digest(raw) == e["sha256"] and len(raw) == e["size"], name + " digest")
                text = raw.decode("utf-8")
                require(text.splitlines()[0] == "module" and not STRICT.search(text), name + " source")
                ds = list(dict.fromkeys(IMPS.findall(text)))
                require(ds == e["imports"] and all(d in files or d in ext for d in ds), name + " imports")
                graph[name] = [d for d in ds if d in files]
                files[name] = raw
    require(len(files) == length, "module count")
    original(j, repo, files, phase == "all")
    todo = list(plan["pilot"]) if phase == "pilot" else [plan["root"]]
    seen = set()
    while todo:
        name = todo.pop()
        if name not in seen:
            require(name in graph, "unknown source")
            seen.add(name)
            todo.extend(graph[name])
    require(seen == set(files), "closure")
    return j, plan, graph, files


def inventory(j, plan, names):
    # Keep the prefix batches identical when a pilot becomes a full run.
    def groups(size):
        for scope in (names[:108], names[108:]):
            for i in range(0, len(scope), size):
                yield scope[i:i+size]

    probes = {}
    for i, batch in enumerate(groups(18)):
        goals = [GOAL] if "NW019T.Final" in batch else []
        probes[f"Audit{i:04d}"] = (batch, j.inspection(batch, goals), goals)
    runs = {}
    for i, batch in enumerate(groups(8)):
        subset = [s for s in batch if not s.startswith("NW019T.")]
        if subset:
            runs[f"Kernel{i:04d}"] = subset
    if "NW019T.Final" in names:
        runs["Stock"] = ["NW019T.Prepare", "NW019T.Final"]
    require(sorted(x for b in runs.values() for x in b) == sorted(names), "partition")
    return probes, runs


def identity(j, plan, version):
    require(j.LEAN in version and "4.37.1" in version, "wrong Lean")
    return dict(driver=code(Path(__file__)), plan=PIN, pins=plan["pins"],
                version=version, flags=[*j.FLAGS, "-DElab.async=false"])


def verify(j, plan, graph, files, phase, report):
    key = report["identity"]
    require(key == identity(j, plan, key["version"]), "toolchain or plans")
    names = list(files)
    require(set(report["compiler"]) == {"lean", "leanchecker"} and
            all(re.fullmatch("[0-9a-f]{64}", h) for h in report["compiler"].values()), "compiler identities")
    require(report["phase"] == phase and report["order"] == names, "scope")
    objects = report["objects"]
    require(set(objects) == set(names), "object inventory")
    for name in names:
        m = objects[name]
        require(m["source"] == digest(files[name]), name + " source")
        require(set(m["artifacts"]) >= {".olean", ".olean.private", ".olean.server"}
                and all(re.fullmatch("[0-9a-f]{64}", v) for v in m["artifacts"].values()),
                name + " objects")
        require(m["imports"] == {k:objects[k]["artifacts"][".olean"] for k in graph[name]},
                name + " imports")
    probes, runs = inventory(j, plan, names)
    logs = report["logs"]
    jobs = {name + ".strict" for name in names} | set(probes) | set(runs)
    require(set(logs) == jobs == set(report["seconds"]) and
            report["exit"] == dict.fromkeys(jobs, 0), "all commands")
    require(all(type(n) in (int, float) and 0 <= n < 10**6 for n in report["seconds"].values()), "durations")
    require(report["hashes"] == {k:digest(t.encode()) for k,t in logs.items()}, "log digests")
    for label, text in logs.items():
        j.clean(text, label)
    table = {}
    for key, (batch, data, goals) in probes.items():
        entries, axioms = j.read_audit(logs[key].strip(), batch, goals)
        require(len(entries) == len(batch) and not set(table).intersection(entries), key)
        table.update(entries)
        if goals:
            require(axioms == j.axioms(logs["NW019T.Final.strict"], goals), "stock endpoint")
    require(report["probes"] == {key:digest(row[1]) for key,row in probes.items()}, "audit sources")
    require(set(table) == set(files), "declaration inventory")
    for k, batch in runs.items():
        j.check_kernel(logs[k], batch)
    require(phase == "pilot" or "Stock" in runs, "terminal stock checker")
    return len(files), sum(n for n,_ in table.values()), sum(n for _,n in table.values())

def save(path, data):
    if path.exists():
        require(path.read_bytes() == data, str(path) + " changed")
        return
    temp = path.with_name(path.name+".part")
    temp.write_bytes(data)
    temp.replace(path)



def as_bytes(data):
    return (json.dumps(data, separators=(",", ":"), sort_keys=True) + "\n").encode()


def build(j, plan, graph, files, phase, out, packages, bin_dir, jobs, resume):
    require(os.name == "posix" and all(f and f.is_absolute() for f in [out, packages, bin_dir]), "absolute Linux paths")
    require(jobs in (1, 2, 3), "parallel jobs")
    keyfile = out / "Identity.json"
    if resume:
        require(keyfile.is_file(), "missing build identity")
    else:
        out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_SYSROOT=str(bin_dir.parent), LEAN_NUM_THREADS="1")
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_PATH", None)
    libs = [out]
    for k, rev in plan["pins"].items():
        pkg = packages / k
        require(j.run(["git","rev-parse","HEAD"],pkg,env)[0].strip() == rev, "revision " + k)
        require(not j.run(["git","status","--porcelain","-uno"],pkg,env)[0].strip(), "package " + k)
        lib = pkg / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    lean, checker = bin_dir/"lean", bin_dir/"leanchecker"
    key = identity(j, plan, j.run([lean, "--version"], out, env)[0].strip())
    key["executables"] = {p.name:hashfile(p) for p in (lean, checker)}
    save(keyfile, as_bytes(key))
    flags = key["flags"]
    names = list(files)
    probes, runs = inventory(j, plan, names)
    folder = out/"Checkpoints"
    folder.mkdir(exist_ok=True)
    logs, times, objects = {}, {}, {}
    suffixes = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")

    def bundle(path):
        return {s:hashfile(path.with_suffix(s)) for s in suffixes if path.with_suffix(s).is_file()}

    class Exhausted(RuntimeError):
        pass

    def capture(label, cmd, info, src=None):
        record = folder / (label+".json")
        dest = folder / (label+".log")
        if record.is_file():
            data = j.loads(record)
            require(data["request"] == info and data["exit"] == 0, label + " request")
            require(hashfile(dest) == data["hash"], label + " log hash")
            text = dest.read_bytes().decode()
            if src:
                require(data["artifacts"] == bundle(src), label + " objects")
        else:
            start = time.monotonic()
            p = subprocess.run(cmd, cwd=out, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, env=env)
            text = p.stdout.decode("utf-8", errors="strict")
            dt = round(time.monotonic() - start, 3)
            print(label, "exit", p.returncode, "seconds", dt, flush=True)
            if p.returncode:
                temp = folder / (label+".failed."+str(time.time_ns()))
                temp.write_bytes(p.stdout)
                if p.returncode == -9 or re.search(r"out of memory|failed to allocate|cannot allocate memory|bad_alloc", text, re.I):
                    raise Exhausted(label)
                raise RuntimeError((label, p.returncode, text[-2200:]))
            j.clean(text, label)
            dest.write_bytes(p.stdout)
            data = dict(request=info, exit=0, seconds=dt, hash=digest(p.stdout),
                        artifacts=bundle(src) if src else {})
            save(record, as_bytes(data))
        j.clean(text, label)
        return text, data

    def perform(label):
        if label.endswith(".strict"):
            name = label[:-7]
            path = j.file_for(name)
            src = out/path
            src.parent.mkdir(parents=True, exist_ok=True)
            save(src, files[name])
            deps = {m:objects[m]["artifacts"][".olean"] for m in graph[name]}
            info = dict(source=digest(files[name]), imports=deps)
            cmd = [lean, *flags, "-o", path.with_suffix(".olean"), path]
            text, rec = capture(label, cmd, info, src)
            require(hashfile(src) == info["source"], name + " post-elaboration")
            output = dict(info, artifacts=rec["artifacts"])
        else:
            output = None
            if label in probes:
                batch, data, goals = probes[label]
                path = label + ".lean"
                save(out/path, data)
                cmd = [lean, *flags, path]
                extra = digest(data)
            else:
                batch = runs[label]
                args = ["NW019T"] if label == "Stock" else batch
                cmd = [checker, "-v", *args]
                extra = "leanchecker"
            inp = [[m,objects[m]["artifacts"][".olean"]] for m in batch]
            text, rec = capture(label, cmd, [extra, inp])
            if label in probes:
                j.read_audit(text.strip(), batch, goals)
            else:
                j.check_kernel(text, batch)
        return label, text, rec["seconds"], output

    import heapq
    followers = collections.defaultdict(list)
    needed = {}
    height = collections.defaultdict(int)
    for m in reversed(names):
        for parent in graph[m]:
            height[parent] = max(height[parent], height[m]+1)
    for m in names:
        needed[m+".strict"] = set(graph[m])
    for label, (batch, _, _) in probes.items():
        needed[label] = set(batch)
    for label, batch in runs.items():
        needed[label] = set(batch)
    for label, deps in needed.items():
        for m in deps:
            followers[m].append(label)
    ready = []

    def put(label):
        if label.endswith(".strict"):
            m = label[:-7]
            # Start the long common prefix first. Full-width sums have
            # separate dependencies and can be checked in parallel.
            priority = -1000 - height[m]
        else:
            priority = 0 if label in probes else 1
        heapq.heappush(ready, (priority,label))

    for label, d in needed.items():
        if not d:
            put(label)
    require(len(needed) == len(names)+len(probes)+len(runs), "unique job labels")
    active, retry = {}, []
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while active or ready or retry:
            while ready and len(active) < jobs and not retry:
                _, task = heapq.heappop(ready)
                active[pool.submit(perform, task)] = (task, False)
            if retry and not active:
                task = retry.pop(0)
                active[pool.submit(perform, task)] = (task, True)
            finished, _ = futures.wait(active, return_when=futures.FIRST_COMPLETED)
            for job in finished:
                task, solo = active.pop(job)
                try:
                    label, text, dt, result = job.result()
                except Exhausted:
                    if solo:
                        raise
                    retry.append(task)
                    jobs = max(1, jobs-1)
                    continue
                require(task == label and label not in logs, "task label")
                logs[label], times[label] = text, dt
                if result is not None:
                    name = label[:-7]
                    objects[name] = result
                    for other in followers[name]:
                        needed[other].remove(name)
                        if not needed[other]:
                            put(other)
                if len(logs) % 25 == 0:
                    print("progress", len(logs), len(needed), "strict", len(objects), flush=True)

    require(set(logs) == set(needed), "remaining obligations")
    for task, text in logs.items():
        require((folder / (task + ".log")).read_bytes() == text.encode(), task + " post-check")
    for label, (_, data, _) in probes.items():
        require((out / (label + ".lean")).read_bytes() == data, "probe integrity")
    for m, item in objects.items():
        f = out / j.file_for(m)
        require(hashfile(f) == item["source"] and bundle(f) == item["artifacts"], m + " final identity")
    compilers = key.pop("executables")
    require({f.name:hashfile(f) for f in (lean, checker)} == compilers, "executables changed")
    report = dict(phase=phase, identity=key, compiler=compilers, order=names, objects=objects,
                  probes={k:digest(v[1]) for k,v in probes.items()}, logs=logs,
                  hashes={k:digest(v.encode()) for k,v in logs.items()},
                  exit=dict.fromkeys(logs, 0), seconds=times)
    raw = j.encode(report)
    n, d, t = verify(j, plan, graph, files, phase, j.unpack(raw))
    save(out / (phase + ".json"), as_bytes(report))
    save(out / (phase + ".b64"), raw)
    print("ACCEPTED", phase, n, d, t, "characters", len(raw),
          "pieces", (len(raw)+SLICE-1)//SLICE, "SHA256", digest(raw))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=ROOT.parent.parent)
    ap.add_argument("--phase", choices=("pilot", "all"), default="all")
    ap.add_argument("--bin", type=Path)
    ap.add_argument("--packages", type=Path)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--jobs", type=int, choices=(1, 2, 3), default=2)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--verify", type=Path)
    ap.add_argument("--sha")
    ap.add_argument("--read", type=Path)
    ap.add_argument("--part", type=int, default=0)
    args = ap.parse_args()
    require(sum(bool(x) for x in (args.read, args.verify, args.output)) <= 1, "mode")
    if args.read:
        raw = (args.read/(args.phase+".b64")).read_bytes()
        n = (len(raw)+SLICE-1)//SLICE
        require(0 <= args.part <= n, "part")
        if not args.part:
            print("pieces", n, "characters", len(raw), "SHA256", digest(raw))
        else:
            print(raw[(args.part-1)*SLICE:args.part*SLICE].decode("ascii"))
        return
    j, plan, graph, files = load(args.repo.resolve(), args.phase)
    if args.verify:
        raw = b"".join(args.verify.read_bytes().split())
        require(digest(raw) == args.sha, "receipt")
        print("VERIFIED", args.phase, verify(j,plan,graph,files,args.phase,j.unpack(raw)))
    elif args.output:
        build(j, plan, graph, files, args.phase, args.output, args.packages, args.bin, args.jobs, args.resume)
    else:
        print("SOURCE ONLY", args.phase, len(graph), "modules, eleven original polynomials with 1305 terms")


if __name__ == "__main__":
    main()
