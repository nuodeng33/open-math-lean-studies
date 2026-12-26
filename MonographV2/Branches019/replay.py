"""Verify three restrictions of system 019. Their common open complement remains unresolved."""

from __future__ import annotations
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
PIN = "608d9c09099e63b2b52f42794bd96bd83887eb23603b8bab699072b7dbaaaa4a"
SUPPORT = "9fdd5ef075cc3c4780422924d834da02e617a50e7ba96b71aa436623cbad2c73"
CHOICES = ("axis","singular","zerof")
SLICE = 12000
BATCH = 32
KERNEL_BATCH = 12
SPLIT = re.compile(r"NW019(?:Axis|Singular|Zerof)\.Block[0-9]{4}")


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return sha256(data).hexdigest()


def code(path):
    return digest(path.read_bytes().replace(b"\r\n", b"\n"))


class Sources:
    def __init__(self, repo, j, plan, tag):
        import zipfile
        self.repo = repo
        self.j = j
        self.plan = plan
        self.entry = plan["cases"][tag]
        self.names = self.entry["order"]
        path = ROOT/(tag+".zip")
        require([path.stat().st_size, code_binary(path)] == self.entry["zip"], "source archive")
        self.zip = zipfile.ZipFile(path)
        wanted = [j.file_for(m).as_posix() for m in self.entry["files"]]
        require(self.zip.namelist() == wanted and len(set(wanted)) == len(wanted), "archive order")
        self.support = j.Files(repo, {"sources":plan["parents"]})

    def __iter__(self):
        return iter(self.names)

    def __len__(self):
        return len(self.names)

    def items(self):
        for m in self:
            yield m, self[m]

    def __getitem__(self,m):
        if m in self.plan["parents"]:
            return self.support.read(m)
        path = self.j.file_for(m)
        data = self.zip.read(path.as_posix())
        require([len(data),digest(data)] == self.entry["files"][m], m+" bytes")
        if m.split(".")[-1] in ("Prepare","Final"):
            require(data==self.j.normalized(ROOT/"Lean"/path),m+" plain copy")
        return data


def code_binary(f):
    h = sha256()
    with f.open("rb") as fin:
        for buf in iter(lambda:fin.read(1<<20),b""):
            h.update(buf)
    return h.hexdigest()


def compare(j, repo, tag, data, endpoint):
    import lzma
    path = repo/j.BASES
    require(code_binary(path)==j.ORIGINAL,"ReviewB")
    original = json.loads(lzma.decompress(path.read_bytes()))
    require(len(original)==335, "inventory")
    group,name,text,*_ = original[19]
    require((group,name)==("reflection_balanced_complete","main")
            and digest(text.encode())=="3d9d76f0c22854efd9f13b9361a724bb47fc8b5ae032acf3f13b9f7ec8c1accb", "system")
    labels,p,rows = text.split("\n",2)
    vs = labels.replace(" ","").split(",")
    require(vs==list("dxfhvutsrc") and p.strip()=="31","variables")
    raw = re.findall(r"^def orig : List ℕ := \[(.*)\]$",data,re.M)
    require(len(raw)==1,"input")
    terms = raw[0].split(", ")
    require(len(terms)==12 and all(re.fullmatch("0x[0-9a-f]+",t) for t in terms),"packed inputs")
    eqs = [r for r in rows.split(",") if r.strip()]
    require(len(eqs)==11,"original length")
    eqs.append({"axis":"x", "singular":"11*h+4*d+8*f+8*v+2*x+7", "zerof":"f"}[tag])
    for n,(expr,word) in enumerate(zip(eqs,terms,strict=True)):
        require(j.decode(int(word,16),10,31,2502,80)==j.parse_row(expr,vs,31),"generator "+str(n))
    require("def s : Scheme := ⟨31,10,2502,orig," in data,"scheme")
    control = {"axis":"x 1 = 0", "zerof":"x 2 = 0",
               "singular":"11*x 3 + 4*x 0 + 8*x 2 + 8*x 4 + 2*x 1 + 7 = 0"}[tag]
    require("(hx : "+control+")" in endpoint and "∀ r ∈ orig.take 11," in endpoint
            and "evalSPoly 10 x (unpackSPoly 2502 r) = 0) : False" in endpoint,"branch statement")
    require("segmented_one_mem_ideal 31 10 2502 10008 orig" in endpoint,"unit ideal")


def load(repo, tag):
    require(tag in CHOICES,"case")
    f = repo/"MonographV2/LargeJobs/jobs.py"
    require(code(f)==SUPPORT, "arithmetic verifier")
    spec = importlib.util.spec_from_file_location("large_jobs",f)
    j = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(j)
    require(code(ROOT/"Plan.json")==PIN,"source plan")
    plan = j.loads(ROOT/"Plan.json")
    require(set(plan["cases"])==set(CHOICES) and plan["flags"]==j.FLAGS
            and plan["lean"]==j.LEAN and plan["mathlib"]==j.MATHLIB,"compiler")
    require((repo/j.LOCK/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.37.1","release")
    require({q["name"]:q["rev"] for q in j.loads(repo/j.LOCK/"lake-manifest.json")["packages"]}
            ==plan["pins"],"dependencies")
    files = Sources(repo,j,plan,tag)
    stem = "NW019"+tag.capitalize()
    graph = {}
    for m,data in files.items():
        require(m not in graph and m.split(".")[0] in {"BReflection",stem},m)
        text = data.decode()
        require(text.startswith("module\n") and not re.search(
            r"(?m)^\s*(?:(?:public|private)\s+)*(?:axiom|sorry|admit|unsafe)\b|\bnative_decide\b",text),m)
        ds = j.IMPORT.findall(text)
        require(all(d.startswith("Mathlib.") or d in graph for d in ds),m+" dependencies")
        graph[m] = [d for d in ds if d in graph]
    endpoint = stem+".Final"
    require(list(graph)[-1]==endpoint,"root")
    todo,seen=[endpoint],set()
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(graph[m])
    require(seen==set(graph),"unreachable module")
    compare(j,repo,tag,files[stem+".Prepare"].decode(),files[endpoint].decode())
    ns = "MultiplicationBudget.BReflection.TransferWide.System019"+tag.capitalize()+"."
    case = dict(endpoint_module=endpoint, goals={"ideal":ns+"sys019_"+tag+"_unit_ideal","branch":ns+"no_solution"})
    return j,plan,case,files


def pairs(m, src):
    require(SPLIT.fullmatch(m), m)
    ls = src.splitlines(keepends=True)
    require(ls[0] == b"module\n" and ls[1].startswith(b"public import ") and
            ls[2] == b"@[expose] public section\n" and ls[3].startswith(b"namespace ") and
            ls[4].startswith(b"open ") and ls[5].startswith(b"set_option ") and
            ls[6].startswith(b"set_option ") and ls[-1].strip() == b"end " + ls[3][10:].strip(), m)
    body = ls[7:-1]
    require(body and len(body) % 2 == 0 and all(v.startswith(b"def " if i % 2 == 0 else b"lemma ")
            for i, v in enumerate(body)), m + " pair boundaries")
    return ls[:7], [a+b for a,b in zip(body[::2], body[1::2])], ls[-1]


def part(m, data, start, end):
    header, rows, footer = data
    require(type(start) is int and type(end) is int and 0 <= start < end <= len(rows), m + " cuts")
    name = m if end == len(rows) else m + f"Part{end:04d}"
    prefix = header[1] if not start else f"public import {m}Part{start:04d}\n".encode()
    return name, header[0] + prefix + b"".join(header[2:]+rows[start:end]) + footer


def expand(m, src, ends):
    require(type(ends) is list and ends, m + " no partitions")
    data = pairs(m, src)
    i = 0
    rebuilt = bytearray(b"".join(data[0]))
    for end in ends:
        name, sub = part(m, data, i, end)
        rebuilt.extend(b"".join(sub.splitlines(keepends=True)[7:-1]))
        yield name, sub
        i = end
    require(i == len(data[1]) and bytes(rebuilt)+data[2] == src, m + " inverse reconstruction")


def records(j, files, cuts):
    require(type(cuts) is dict and set(cuts) <= set(files), "unknown cut")
    seen = set()
    for m, src in files.items():
        for name, buf in (expand(m, src, cuts[m]) if m in cuts else [(m, src)]):
            require(name not in seen, name + " duplicate")
            ds = j.IMPORT.findall(buf.decode("utf8"))
            require(all(d in seen or d.startswith("Mathlib.") for d in ds), name + " imports")
            seen.add(name)
            yield name, buf, [d for d in ds if d in seen]


def groups(names, n):
    for i in range(0, len(names), n):
        yield names[i:i+n]


def audits(j, names, goals):
    for i, batch in enumerate(groups(names, BATCH)):
        suffix = goals if batch[-1] == names[-1] else []
        yield f"Audit{i:04d}", batch, j.inspection(batch, suffix)


def identity(j, tag, plan, version):
    require(j.LEAN in version and "4.37.1" in version, "wrong Lean")
    return dict(driver=code(Path(__file__)), plan=PIN, case=tag, pins=plan["pins"],
                lean=version, flags=[*j.FLAGS, "-DElab.async=false"])


def verify(j, tag, plan, case, files, report):
    require(report["identity"] == identity(j, tag, plan, report["identity"]["lean"]), "identity")
    names = []
    objects = report["objects"]
    logs = report["logs"]
    required = set()
    for name, src, deps in records(j, files, report["cuts"]):
        names.append(name)
        o = objects[name]
        require(o["src"] == o["src_after"] == digest(src), name + " source")
        require(o["obj"] == o["obj_after"] and re.fullmatch(r"[a-f0-9]{64}", o["obj"]), name + " object")
        require(o["imports"] == {d:objects[d]["obj"] for d in deps}, name + " parents")
        required.add(name + ".strict.log")
    require(names == report["order"] and set(names) == set(objects), "closure")
    goals = list(case["goals"].values())
    require(names[-1] == case["endpoint_module"] and goals == report["goals"], "endpoint")
    probes, text = {}, []
    for key, batch, buf in audits(j, names, goals):
        probes[key] = digest(buf)
        required.add(key+".log")
        out = logs[key+".log"]
        require([line.split()[1] for line in out.splitlines() if line.startswith("AUDIT ")]
                and sorted(line.split()[1] for line in out.splitlines() if line.startswith("AUDIT ")) == sorted(batch),
                key + " scope")
        text.append(out.strip())
    require(report["probes"] == probes, "declaration inspection")
    rows, deps = j.read_audit("\n".join(text), names, goals)
    require(deps == j.axioms(logs[names[-1]+".strict.log"], goals) == report["axioms"], "axioms")
    require(report["table"] == rows, "declarations")
    for i,batch in enumerate(groups(names, KERNEL_BATCH)):
        k = f"Kernel{i:04d}.log"
        required.add(k)
        j.check_kernel(logs[k], batch)
    require(required == set(logs) == set(report["seconds"]), "log inventory")
    require(all(type(v) in (float,int) and 0 <= v < 10**7 for v in report["seconds"].values()), "durations")
    require(report["exit"] == dict.fromkeys(logs, 0), "exit")
    require(report["hashes"] == {k:digest(v.encode()) for k,v in logs.items()}, "log hashes")
    for k,v in logs.items():
        j.clean(v, k)
    return sum(r[0] for r in rows.values()), sum(r[1] for r in rows.values())


def save(path, data):
    if path.exists():
        require(path.read_bytes() == data, str(path) + " changed")
        return
    temp = path.with_name(path.name+".part")
    temp.write_bytes(data)
    temp.replace(path)


def fit(rows, start, tag):
    # Costs only affect process boundaries. Any cuts must pass reconstruction.
    cost = 0
    for i in range(start,len(rows)):
        row = rows[i]
        need = len(row) + 480*row.count(b"Packet.join ") + 160*row.count(b"Packet.add ")
        if b":= shift hs " in row:
            need += 12*len(row.split(b":= shift hs ",1)[1])
        if i > start and cost + need > (1220000 if tag == "singular" else 1480000):
            return i
        cost += need
    return len(rows)


def invoke(cmd, out, env, budget, temp):
    t = time.monotonic()
    rss, limit = 0, False
    with temp.open("wb") as buf:
        p = subprocess.Popen(list(map(str,cmd)), cwd=out, env=env, stdout=buf, stderr=subprocess.STDOUT)
        try:
            while p.poll() is None:
                try:
                    raw = Path(f"/proc/{p.pid}/status").read_text()
                    m = re.search(r"^VmRSS:\s*(\d+)",raw,re.M)
                    if m:
                        rss = max(rss, int(m[1]))
                        if budget and rss > budget*1024:
                            limit = True
                            p.kill()
                except (FileNotFoundError,ProcessLookupError):
                    pass
                try:
                    p.wait(.25)
                except subprocess.TimeoutExpired:
                    continue
        finally:
            if p.poll() is None:
                p.kill()
                p.wait()
    log = temp.read_text(encoding="utf8")
    dt = round(time.monotonic()-t,3)
    return p.returncode, log, dt, rss//1024, limit


def build(j, tag, plan, case, files, out, packages, bin_dir, resume):
    require(os.name == "posix" and all(f and f.is_absolute() for f in [out,packages,bin_dir]), "paths")
    if resume:
        require((out/"Identity.json").is_file(), "resume only an initialized directory")
    else:
        out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_SYSROOT=str(bin_dir.parent), LEAN_NUM_THREADS="1")
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_PATH", None)
    libs = [out]
    for k,rev in plan["pins"].items():
        pkg = packages/k
        require(j.run(["git","rev-parse","HEAD"],pkg,env)[0].strip() == rev, "revision " + k)
        require(not j.run(["git","status","--porcelain","-uno"],pkg,env)[0].strip(), "dirty " + k)
        lib = pkg/".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(map(str,libs))
    lean, checker = bin_dir/"lean", bin_dir/"leanchecker"
    v = j.run([lean, "--version"], out, env)[0].strip()
    key = identity(j,tag,plan,v)
    save(out/"Identity.json", json.dumps(key,sort_keys=True).encode())
    flags = key["flags"]
    goals = list(case["goals"].values())
    cuts, objects, logs, durations, probes = {}, {}, {}, {}, {}
    checkpoint = out/"Checkpoints"
    checkpoint.mkdir(exist_ok=True)
    failed = out/"Attempts"
    failed.mkdir(exist_ok=True)

    def capture(name, cmd, request, retry=False, extra=None):
        record = checkpoint/(name+".json")
        dest = out/name
        if record.is_file():
            data = j.loads(record)
            require(data["request"] == request and data["exit"] == 0, name + " checkpoint")
            text = dest.read_bytes().decode("utf8")
            require(digest(text.encode()) == data["hash"], name + " transcript")
            if extra:
                require(extra() == data["output"], name + " compiled companions")
        else:
            tmp = failed/(name+"-"+str(time.time_ns()))
            rc,text,dt,rss,limit = invoke(cmd,out,env,12288 if retry else 0,tmp)
            print(name, "exit", rc, "seconds", dt, "peak MiB", rss, flush=True)
            if rc or limit:
                if retry and (limit or rc == -9 or "out of memory" in text.lower()):
                    return False
                raise RuntimeError((name,rc,text[-2200:]))
            j.clean(text, name)
            tmp.replace(dest)
            data = dict(request=request, exit=rc, seconds=dt, hash=digest(text.encode()),
                        output=extra() if extra else None)
            save(record, json.dumps(data,sort_keys=True).encode())
        j.clean(text,name)
        logs[name], durations[name] = text, data["seconds"]
        return True

    def compile_one(name, src, retry):
        path = j.file_for(name)
        f = out/path
        f.parent.mkdir(exist_ok=True,parents=True)
        obj = path.with_suffix(".olean")
        ds = j.IMPORT.findall(src.decode("utf8"))
        require(all(d in objects or d.startswith("Mathlib.") for d in ds), name)
        inputs = {d:objects[d]["obj"] for d in ds if d in objects}
        old = checkpoint/(name+".strict.log.json")
        if old.is_file():
            require(f.read_bytes() == src, name + " retained source")
        else:
            f.write_bytes(src)

        def bundle():
            return {s:digest(f.with_suffix(s).read_bytes())
                    for s in [".olean", ".olean.server", ".olean.private"]}

        if not capture(name+".strict.log", [lean,*flags,"-o",obj,path],
                       [digest(src),inputs],retry,bundle):
            return False
        require(f.read_bytes() == src, name + " changed")
        objects[name] = dict(src=digest(src), obj=digest((out/obj).read_bytes()), imports=inputs)
        return True

    for m,src in files.items():
        if not SPLIT.fullmatch(m):
            require(compile_one(m,src,False),m)
            continue
        data = pairs(m,src)
        rows = data[1]
        i = 0
        ends = cuts[m] = []
        while i < len(rows):
            mark = checkpoint/(m+f".{i}.end")
            end = int(mark.read_bytes()) if mark.is_file() else fit(rows,i,tag)
            while True:
                name,buf = part(m,data,i,end)
                if compile_one(name,buf,end > i+1 and not mark.is_file()):
                    break
                end = (i+end)//2
                print("subdivide",m,i,end,flush=True)
            save(mark,str(end).encode())
            ends.append(end)
            i = end
        require([n for n,_ in expand(m,src,ends)] == list(objects)[-len(ends):],m)
    names = list(objects)
    text = []
    for k, batch, buf in audits(j,names,goals):
        save(out/(k+".lean"),buf)
        probes[k] = digest(buf)
        capture(k+".log",[lean,*flags,k+".lean"],[digest(buf),[objects[m]["obj"] for m in batch]])
        text.append(logs[k+".log"].strip())
    table,deps = j.read_audit("\n".join(text),names,goals)
    for i,batch in enumerate(groups(names,KERNEL_BATCH)):
        k = f"Kernel{i:04d}.log"
        capture(k,[checker,"-v",*batch],[[m,objects[m]["obj"]] for m in batch])
        j.check_kernel(logs[k],batch)
    for k in probes:
        require(digest((out/(k+".lean")).read_bytes()) == probes[k],k)
    for m,o in objects.items():
        f = out/j.file_for(m)
        o["src_after"] = digest(f.read_bytes())
        o["obj_after"] = digest(f.with_suffix(".olean").read_bytes())
        before = j.loads(checkpoint/(m+".strict.log.json"))["output"]
        require(all(digest(f.with_suffix(s).read_bytes()) == before[s] for s in before),m)
    for k,t in logs.items():
        require((out/k).read_bytes() == t.encode(),k)
    report = dict(identity=key,order=names,cuts=cuts,objects=objects,logs=logs,
                  seconds=durations,probes=probes,goals=goals,table=table,axioms=deps,
                  exit=dict.fromkeys(logs,0),hashes={k:digest(t.encode()) for k,t in logs.items()})
    raw = j.encode(report)
    total,proofs = verify(j,tag,plan,case,files,j.unpack(raw))
    save(out/"Verified.json",json.dumps(report,ensure_ascii=False,indent=2).encode())
    save(out/"Receipt.b64",raw)
    print("ACCEPTED",tag,total,proofs,"characters",len(raw),"pieces",(len(raw)+SLICE-1)//SLICE,"SHA256",digest(raw))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=ROOT.parent.parent)
    ap.add_argument("--case", choices=CHOICES)
    ap.add_argument("--bin", type=Path)
    ap.add_argument("--packages", type=Path)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--verify", type=Path)
    ap.add_argument("--sha")
    ap.add_argument("--read", type=Path)
    ap.add_argument("--part", type=int, default=0)
    args = ap.parse_args()
    require(sum(bool(x) for x in (args.read,args.verify,args.output)) <= 1,"mode")
    if args.read:
        raw = (args.read/"Receipt.b64").read_bytes()
        n = (len(raw)+SLICE-1)//SLICE
        require(0 <= args.part <= n,"part")
        if not args.part:
            print("pieces", n, "characters", len(raw), "SHA256", digest(raw))
        else:
            print(raw[(args.part-1)*SLICE:args.part*SLICE].decode("ascii"))
        return
    tag = args.case
    j,plan,case,files = load(args.repo.resolve(),tag)
    if args.verify:
        raw = b"".join(args.verify.read_bytes().split())
        require(digest(raw)==args.sha,"receipt digest")
        r = j.unpack(raw)
        print("VERIFIED",tag,len(r["order"]),verify(j,tag,plan,case,files,r))
    elif args.output:
        build(j,tag,plan,case,files,args.output,args.packages,args.bin,args.resume)
    else:
        cuts = {}
        for m,buf in files.items():
            if SPLIT.fullmatch(m):
                rows = pairs(m,buf)[1]
                i = 0
                cuts[m] = []
                while i < len(rows):
                    i = fit(rows,i,tag)
                    cuts[m].append(i)
        print("SOURCE ONLY",tag,len(files),"original modules,",sum(1 for _ in records(j,files,cuts)),"initial modules")


if __name__ == "__main__":
    main()
