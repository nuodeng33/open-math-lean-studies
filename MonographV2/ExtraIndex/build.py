"""Optional fresh Linux build of the 36 historical systems from the original bytes."""
from pathlib import Path
from replay import require, inspect, digest, HERE, INDEX
import argparse
import importlib.util
import os
import re

LOCK = "73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4"
SUPPORT = "9fdd5ef075cc3c4780422924d834da02e617a50e7ba96b71aa436623cbad2c73"
DECODER = "fefc6820691bc7edadda3f8d7623c6c88b9a59f8e24da3c12ad4563986b5f431"
CHUNK = 12000


def normalized(p):
    return p.read_bytes().replace(b"\r\n",b"\n")


def setup(repo):
    f = repo/"MonographV2/LargeJobs/jobs.py"
    require(digest(normalized(f))==SUPPORT and digest(normalized(HERE/"replay.py"))==DECODER, "support code")
    spec = importlib.util.spec_from_file_location("compiler",f)
    c = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(c)
    path = repo/c.LOCK
    require(digest(normalized(path/"lake-manifest.json"))==LOCK, "Lake manifest")
    require(normalized(path/"lean-toolchain").strip()==b"leanprover/lean4:v4.37.1","toolchain")
    pins = {q["name"]:q["rev"] for q in c.loads(path/"lake-manifest.json")["packages"]}
    require(pins["mathlib"]==c.MATHLIB, "Mathlib revision")
    index,src,_ = inspect(repo)
    order = index["order"]
    goals = {m:[] for m in order}
    for _,entries in sorted(index["claims"].items()):
        for row in entries:
            goals[row["module"]].append(row["theorem"])
    files = {k:src[k] for k in order}
    deps = {m:[q for q in c.IMPORT.findall(s.decode()) if q in files] for m,s in files.items()}
    require(len(order)==397 and sum(map(len,goals.values()))==38, "inventory")
    for m in order:
        printed = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$",src[m].decode(),re.M)
        if m.startswith("BReflection.TransferExtra."):
            require([g.split(".")[-1] for g in goals[m]]==printed, m+" printed endpoints")
        else:
            goals[m] = ["MultiplicationBudget.BReflection."+t for t in printed]
    require(sum(map(len,goals.values()))==42,"four support reports")
    for i,m in enumerate(order):
        require(set(deps[m])<=set(order[:i]), "topological order")
    return c,pins,files,deps,goals


def groups(names,width):
    for j in range(0,len(names),width):
        yield j//width,names[j:j+width]


def probes(c, names, goals):
    for i,batch in groups(names,24):
        ends = [g for m in batch for g in goals[m]]
        yield f"Audit{i:03d}",batch,ends,c.inspection(batch,ends)


def identity(c,pins,version):
    require(c.LEAN in version and "4.37.1" in version, "version")
    return dict(index=INDEX,compiler=version,pins=pins,flags=c.FLAGS+["-DElab.async=false"],
                driver=digest(normalized(Path(__file__))),support=SUPPORT,decoder=DECODER)


def verify(inputs, r):
    c,pins,files,deps,goals = inputs
    names = list(files)
    require(r["identity"]==identity(c,pins,r["identity"]["compiler"]), "identity")
    require(r["order"]==names and set(r["objects"])==set(names), "modules")
    logs = r["logs"]
    objects = r["objects"]
    endpoints = {}
    expected = set()
    for m,b in files.items():
        entry = objects[m]
        require(entry["source"]==entry["final_source"]==digest(b), m+" source")
        require(entry["object"]==entry["final_object"] and re.fullmatch("[a-f0-9]{64}",entry["object"]),m+" object")
        require(entry["parents"]=={p:objects[p]["object"] for p in deps[m]},m+" parents")
        key = m+".strict.log"
        expected.add(key)
        c.clean(logs[key],m)
        if goals[m]:
            endpoints.update(c.axioms(logs[key],goals[m]))
        else:
            require(not logs[key].strip(),m+" unexpected output")
    code,printed,blocks = {},[],{}
    for tag,batch,ends,probe in probes(c,names,goals):
        key = tag+".log"
        expected.add(key)
        code[tag] = digest(probe)
        c.clean(logs[key],tag)
        audit = [s for s in logs[key].splitlines() if s.startswith("AUDIT ")]
        require(sorted(x.split()[1] for x in audit)==sorted(batch),tag+" module coverage")
        blocks[tag] = audit
        other = [s for s in logs[key].splitlines() if not s.startswith("AUDIT ")]
        if ends:
            require(c.axioms("\n".join(other),ends)=={n:endpoints[n] for n in ends},tag+" claims")
        else:
            require(not "".join(other).strip(),tag+" unexpected output")
        printed.extend(other)
    require(code==r["probes"],"probes")
    goals_all = [g for m in names for g in goals[m]]
    table,checked = c.read_audit("\n".join([s for b in blocks.values() for s in b]+printed),names,goals_all)
    require(checked==endpoints, "endpoint reports")
    for i,batch in groups(names,12):
        key = f"Kernel{i:03d}.log"
        expected.add(key)
        c.check_kernel(logs[key],batch)
    require(expected==set(logs)==set(r["seconds"]), "log inventory")
    require(all(type(s) in (float,int) and 0<=s<10**7 for s in r["seconds"].values()),"timing")
    require(r["hashes"]=={k:digest(b.encode()) for k,b in logs.items()}, "logs")
    require(r["exit"]==dict.fromkeys(expected,0), "exit status")
    return sum(t[0] for t in table.values()),sum(t[1] for t in table.values())


def build(inputs, out, packages, bindir):
    c,pins,files,deps,goals = inputs
    require(os.name=="posix" and all(q and q.is_absolute() for q in [out,packages,bindir]),"absolute Linux paths")
    env = dict(os.environ,LEAN_SYSROOT=str(bindir.parent),LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH",None)
    env.pop("LEAN_SRC_PATH",None)
    lib = [out]
    for k,revision in pins.items():
        path = packages/k
        require(c.run(["git","rev-parse","HEAD"],path,env)[0].strip()==revision,k+" revision")
        require(not c.run(["git","status","--porcelain","-uno"],path,env)[0].strip(),k+" tracked files")
        sub = path/".lake/build/lib/lean"
        if sub.is_dir():
            lib.append(sub)
    out.mkdir(parents=True,exist_ok=False)
    env["LEAN_PATH"] = os.pathsep.join(map(str,lib))
    lean,checker = bindir/"lean",bindir/"leanchecker"
    meta = identity(c,pins,c.run([lean,"--version"],out,env)[0].strip())
    names = list(files)
    logs,times,objects,hashes = {},{},{},{}
    def run(k,cmd):
        text,elapsed = c.run(cmd,out,env)
        (out/k).write_bytes(text.encode())
        logs[k],times[k] = text,elapsed
        print(k,elapsed,flush=True)
    for m,b in files.items():
        f = c.file_for(m)
        (out/f).parent.mkdir(parents=True,exist_ok=True)
        (out/f).write_bytes(b)
        obj = f.with_suffix(".olean")
        run(m+".strict.log",[lean,*meta["flags"],"-o",obj,f])
        objects[m] = dict(source=digest((out/f).read_bytes()),object=digest((out/obj).read_bytes()),
                          parents={p:objects[p]["object"] for p in deps[m]})
        require(objects[m]["source"]==digest(b),m)
    for tag,batch,ends,probe in probes(c,names,goals):
        f = tag+".lean"
        (out/f).write_bytes(probe)
        run(tag+".log",[lean,*meta["flags"],f])
        hashes[tag] = digest((out/f).read_bytes())
    for i,batch in groups(names,12):
        run(f"Kernel{i:03d}.log",[checker,"-v",*batch])
    for m in names:
        f = c.file_for(m)
        objects[m].update(final_source=digest((out/f).read_bytes()),
                          final_object=digest((out/f.with_suffix(".olean")).read_bytes()))
    r = dict(identity=meta,order=names,objects=objects,probes=hashes,logs=logs,seconds=times,
             hashes={k:digest((out/k).read_bytes()) for k in logs},exit=dict.fromkeys(logs,0))
    raw = c.encode(r)
    total,theorems = verify(inputs,c.unpack(raw))
    (out/"Receipt.b64").write_bytes(raw)
    print("ACCEPTED", "extra",total,theorems,"characters",len(raw),"pieces",(len(raw)+CHUNK-1)//CHUNK,"SHA256",digest(raw))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=HERE.parent.parent)
    p.add_argument("--packages",type=Path)
    p.add_argument("--bin",type=Path)
    p.add_argument("--sha")
    action = p.add_mutually_exclusive_group()
    action.add_argument("--output",type=Path)
    action.add_argument("--verify",type=Path)
    action.add_argument("--read",type=Path)
    p.add_argument("--part",type=int,default=0)
    a = p.parse_args()
    if a.read:
        raw = (a.read/"Receipt.b64").read_bytes()
        count = (len(raw)+CHUNK-1)//CHUNK
        require(0<=a.part<=count,"index")
        if a.part==0:
            print("pieces",count,"characters",len(raw),"SHA256",digest(raw))
        else:
            print(raw[(a.part-1)*CHUNK:a.part*CHUNK].decode())
        return
    inputs = setup(a.repo)
    if a.output:
        build(inputs,a.output,a.packages,a.bin)
    elif a.verify:
        raw = a.verify.read_bytes().strip()
        require(digest(raw)==a.sha,"receipt hash")
        print("VERIFIED",verify(inputs,inputs[0].unpack(raw)))
    else:
        c,_,files,_,goals = inputs
        print(len(files),"inputs,",len(list(probes(c,list(files),goals))),"inspection groups. No build requested.")


if __name__=="__main__":
    main()
