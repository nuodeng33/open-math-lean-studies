"""Check the Short193 sources and verify the full original finite-field system."""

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
COMPANION = "a4be1a621922433ff41f1e110d3b97f5c9d6b762821148c563f7912780ec1bcf"
CHOICES = ("193",)
SLICE = 12000
BATCH = 6
KERNEL_BATCH = 4
def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return sha256(data).hexdigest()


def code(path):
    return digest(path.read_bytes().replace(b"\r\n", b"\n"))


def load(repo,tag):
    require(tag=="193","system 193")
    src=ROOT/"inputs193.py"
    require(code(src)==COMPANION,"input verifier")
    spec=importlib.util.spec_from_file_location("inputs193",src)
    j=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(j)
    return j,*j.inputs(repo,tag)


def records(j, files, cuts):
    require(cuts=={}, "unexpected partition")
    seen=set()
    for name,buf in files.items():
        imports=j.IMPORT.findall(buf.decode("utf8"))
        require(name not in seen and all(x in seen or x=="Lean" or x.startswith("Mathlib.") for x in imports), name)
        yield name,buf,[x for x in imports if x in seen]
        seen.add(name)


def groups(names, n):
    for i in range(0, len(names), n):
        yield names[i:i+n]


def audits(j, names, goals):
    for i, batch in enumerate(groups(names, BATCH)):
        suffix = goals if batch[-1] == names[-1] else []
        yield f"Audit{i:04d}", batch, j.inspection(batch, suffix)


def identity(j, tag, plan, version):
    require(j.LEAN in version and "4.37.1" in version, "wrong Lean")
    return dict(driver=code(Path(__file__)), plan=j.PIN, case=tag, pins=plan["pins"],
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
        require(o["companions"]==o["companions_after"] and
                set(o["companions"])=={".olean",".olean.server",".olean.private"} and
                o["companions"][".olean"]==o["obj"] and
                all(re.fullmatch("[a-f0-9]{64}",a)for a in o["companions"].values()),name+" module parts")
        require(o["imports"] == {d:objects[d]["obj"] for d in deps}, name + " parents")
        required.add(name + ".strict.log")
    require(names == report["order"] and set(names) == set(objects), "closure")
    goals = list(case["goals"].values())+case["stronger"]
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
    require(os.uname().sysname=="Linux", "Linux only")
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
    require(code(ROOT/"inputs193.py")==COMPANION, "input verifier changed")
    goals = list(case["goals"].values())+case["stronger"]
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
        require(all(d in objects or d=="Lean" or d.startswith("Mathlib.") for d in ds), name)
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
        objects[name] = dict(src=digest(src), obj=digest((out/obj).read_bytes()), imports=inputs, companions=bundle())
        return True

    for m,src in files.items():
        require(compile_one(m,src,False),m)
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
        o["companions_after"]={s:digest(f.with_suffix(s).read_bytes())for s in before}
        require(o["companions_after"]==before,m)
    for k,t in logs.items():
        require((out/k).read_bytes() == t.encode(),k)
    report = dict(identity=key,order=names,cuts=cuts,objects=objects,logs=logs,
                  seconds=durations,probes=probes,goals=goals,table=table,axioms=deps,
                  exit=dict.fromkeys(logs,0),hashes={k:digest(t.encode()) for k,t in logs.items()})
    require(code(ROOT/"inputs193.py")==COMPANION, "input verifier changed")
    raw = j.encode(report)
    total,proofs = verify(j,tag,plan,case,files,j.unpack(raw))
    save(out/"Verified.json",json.dumps(report,ensure_ascii=False,indent=2).encode())
    save(out/"Receipt.b64",raw)
    print("ACCEPTED",tag,total,proofs,"characters",len(raw),"pieces",(len(raw)+SLICE-1)//SLICE,"SHA256",digest(raw))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=ROOT.parent.parent)
    ap.add_argument("--case", choices=CHOICES, default="193")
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
        order=list(records(j,files,{}))
        print("SOURCE ONLY",tag,len(order),"modules",sum(len(x[1])for x in order),"bytes")


if __name__=="__main__":
    main()
