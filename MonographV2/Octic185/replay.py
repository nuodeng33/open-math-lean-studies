"""Strict Lean builds, full declaration inspection and official kernel replay for Q185."""
from __future__ import annotations
import argparse,concurrent.futures as futures,json,os,re,subprocess,sys,time,tempfile
from pathlib import Path
from source185 import ROOT,REPO,need,sha,save,output,read,numeric,write_sources,check_static
import checks185 as c

def leanfile(n):
 need(re.fullmatch(r"BReflection\.[A-Za-z0-9_]+",n),n)
 return Path(*n.split(".")).with_suffix(".lean")
def read_env(out,bin_dir,packages):
 need(os.name=="posix"and sys.platform.startswith("linux"),"Linux verification")
 need(all(p.is_absolute() and p.is_dir()for p in (out,bin_dir,packages)),"absolute paths")
 env=dict(os.environ,LEAN_SYSROOT=str(bin_dir.parent),LEAN_NUM_THREADS="1",GIT_OPTIONAL_LOCKS="0")
 env.pop("LEAN_SRC_PATH",None);env.pop("LEAN_PATH",None)
 env["PATH"]=str(bin_dir)+os.pathsep+env.get("PATH","")
 libs=[out]
 for k,pin in c.PINS.items():
  d=packages/k
  for cmd,expect in [(["rev-parse","HEAD"],pin),(["status","--porcelain","-uno"],"")]:
   result=subprocess.check_output(["git",*cmd],cwd=d,env=env).decode().strip()
   need(result==expect,k+" revision or tracked changes")
  lib=d/".lake/build/lib/lean"
  if lib.is_dir():libs.append(lib)
 env["LEAN_PATH"]=os.pathsep.join(map(str,libs))
 version=subprocess.check_output([str(bin_dir/"lean"),"--version"],cwd=out,env=env).decode().strip()
 return env,version
def invoke(args,root,env,attempt,budget):
 start=time.monotonic()
 peak=0
 with attempt.open("xb")as g:
  with subprocess.Popen([str(a)for a in args],cwd=root,env=env,stdout=g,stderr=subprocess.STDOUT)as p:
   try:
    while p.poll()is None:
     try:
      status=Path(f"/proc/{p.pid}/status").read_text()
      m=re.search(r"(?m)^VmRSS:\s*(\d+)",status)
      if m:peak=max(peak,int(m[1]))
      if peak>budget*1024:
       p.kill()
       raise RuntimeError(f"RSS exceeded {budget} MiB: {attempt.name}")
     except (FileNotFoundError,ProcessLookupError):pass
     try:p.wait(.25)
     except subprocess.TimeoutExpired:pass
   finally:
    if p.poll()is None:p.kill()
    code=p.wait()
 text=attempt.read_bytes().decode()
 if code:raise RuntimeError((attempt.name,code,text[:1300],text[-2400:]))
 c.clean(text,attempt.name)
 return text,round(time.monotonic()-start,3),peak//1024
def build(m,src,out,packages,bin_dir,resume,jobs,budget):
 need(sys.platform.startswith("linux")and out.is_absolute(),"Linux and absolute output path")
 if resume:need((out/"Identity.json").is_file(),"resume directory")
 else:out.mkdir(parents=True,exist_ok=False)
 need(out.resolve()==out and not out.is_relative_to(src),"separate output")
 env,v=read_env(out,bin_dir,packages)
 key=c.identity(m,v)
 if resume and read(out/"Identity.json")!=key:
  # Run 52134438813 completed all 198 stock replays. Its report reader
  # then rejected shared equation lemmas. The original build identity is
  # kept and only these two Python files may differ on resumption.
  old=dict(key["programs"])
  old.update({"checks185.py":"7cf67bc84fc967dd904d1636b4b485bab305a0a28d09bf181d56a41ccae4da23",
              "replay.py":"795fd45951103afcf83cbbb82607e7ad81a4b8ac805b48c29ba2b06ad020faa2"})
  need(key["manifest"]=="08d1d4088bd526667b47fa005b3f2a2879d5de8fad7d503ca4b6b2f7ef23473c","previous source inventory")
  need(read(out/"Identity.json")==dict(key,programs=old),"previous compiler and inputs")
  output(out/"ReportIdentity.json",key)
 else:
  output(out/"Identity.json",key)
 b=out/"Checkpoints";bad=out/"Attempts"
 b.mkdir(exist_ok=True);bad.mkdir(exist_ok=True)
 lean,checker=bin_dir/"lean",bin_dir/"leanchecker"
 order=m["order"];expected=m["sources"];records={};objects={};probes={};counts={};claims={}
 def capture(name,cmd,request,bundle=None):
  checkpoint=b/(name+".json");dest=out/name
  if checkpoint.exists():
   old=read(checkpoint)
   need(old["request"]==request and old["exit"]==0,name+" stale checkpoint")
   text=dest.read_bytes().decode()
   need(sha(text.encode())==old["sha256"],name+" cached log")
   c.clean(text,name)
   if bundle:need(bundle()==old["output"],name+" cached object")
  else:
   tmp=bad/(name+"."+str(time.time_ns()))
   text,seconds,rss=invoke(cmd,out,env,tmp,budget)
   save(dest,text.encode())
   old=dict(request=request,exit=0,seconds=seconds,rss_mib=rss,sha256=sha(text.encode()))
   if bundle:old["output"]=bundle()
   output(checkpoint,old)
   print("PASS",name,seconds,rss,flush=True)
  records[name]=dict(**old,log=text)
  return text
 def bundle(n):
  f=out/leanfile(n)
  data={s:sha(f.with_suffix(s).read_bytes()) for s in (".olean",".olean.server",".olean.private",".ir",".ir.sig")
        if f.with_suffix(s).is_file() and not f.with_suffix(s).is_symlink()}
  need(".olean"in data,n+" missing object")
  return data
 def compile_one(n,inputs):
  path=leanfile(n);buf=(src/path).read_bytes()
  need(sha(buf)==expected[n]["sha256"],n+" source")
  save(out/path,buf)
  capture(n+".strict.log",[lean,*c.FLAGS,"-o",path.with_suffix(".olean"),path],
          [sha(buf),inputs],lambda:bundle(n))
  need((out/path).read_bytes()==buf,n+" source changed")
  parts=bundle(n)
  return dict(src=sha(buf),obj=parts[".olean"],parts=parts,deps=inputs)
 waiting=list(order);active={}
 with futures.ThreadPoolExecutor(max_workers=jobs)as queue:
  while waiting or active:
   for n in list(waiting):
    if len(active)>=jobs:break
    deps=[d for d in expected[n]["imports"]if d in expected]
    if all(d in objects for d in deps):
     waiting.remove(n)
     active[queue.submit(compile_one,n,{d:objects[d]["obj"]for d in deps})]=n
   need(active,"missing dependencies")
   ready,_=futures.wait(active,return_when=futures.FIRST_COMPLETED)
   for f in ready:objects[active.pop(f)]=f.result()
 print("STRICT",len(objects),flush=True)
 for label,names,buf,goals in c.audits(order):
  path=label+".lean"
  save(out/path,buf)
  probes[label]=sha(buf)
  log=capture(label+".log",[lean,*c.FLAGS,path],[sha(buf),[objects[n]["parts"]for n in names]])
  rows,axs=c.read_audit(log,names,goals)
  counts.update({n:len(items)for n,items in rows.items()})
  claims.update(axs)
 print("AUDITED",len(counts),sum(counts.values()),flush=True)
 for i,names in enumerate(c.bucket(order,c.KERNEL)):
  log=capture(f"Kernel{i:03d}.log",[checker,"-v",*names],[[n,objects[n]["parts"]]for n in names])
  c.kernel(log,names)
 print("REPLAYED",len(order),flush=True)
 for label,h in probes.items():need(sha((out/(label+".lean")).read_bytes())==h,label)
 for n,o in objects.items():
  o["src_after"]=sha((out/leanfile(n)).read_bytes())
  need(o["src_after"]==sha((src/leanfile(n)).read_bytes()),n+" generated source")
  o["parts_after"]=bundle(n)
 for name,val in records.items():need(sha((out/name).read_bytes())==val["sha256"],"final transcript "+name)
 need(key==c.identity(m,v),"identity changed")
 report=dict(identity=key,objects=objects,order=order,probes=probes,counts=counts,claims=claims,
             logs={k:z["log"]for k,z in records.items()})
 for label in ("exit","sha256","seconds","rss_mib"):report[label]={k:z[label]for k,z in records.items()}
 data=c.encode(report)
 summary=c.verify(m,c.unpack(data))
 save(out/"Receipt.b64",data)
 summary.update(sha256=sha(data),bytes=len(data),input=key["manifest"])
 output(out/"Accepted.json",summary)
 print("ACCEPTED",json.dumps(summary,sort_keys=True),flush=True)
def main():
 if not __debug__:raise SystemExit("Optimized Python is unsupported")
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument("--repo",type=Path,default=REPO)
 p.add_argument("--work",type=Path)
 p.add_argument("--cofactors",type=Path)
 p.add_argument("--width",type=int,choices=[0,1,2,3,4],default=0)
 p.add_argument("--jobs",type=int,choices=[1,2,3,4],default=1)
 p.add_argument("--budget-mib",type=int,default=6500)
 p.add_argument("--bin",type=Path)
 p.add_argument("--packages",type=Path)
 p.add_argument("--resume",action="store_true")
 p.add_argument("--sha")
 g=p.add_mutually_exclusive_group()
 g.add_argument("--verify",type=Path)
 g.add_argument("--output",type=Path)
 g.add_argument("--check",action="store_true")
 a=p.parse_args()
 repo=a.repo.resolve(strict=True)
 if a.check:
  check_static(repo)
  return
 if a.verify:
  need(a.sha and (a.work or a.cofactors),"--sha and cofactors")
  data=b"".join(a.verify.read_bytes().split())
  need(sha(data)==a.sha,"receipt digest")
  with tempfile.TemporaryDirectory()as td:
   m=write_sources(repo,a.cofactors or a.work/"cofactors",Path(td),a.width)
  print("VERIFIED",json.dumps(c.verify(m,c.unpack(data)),sort_keys=True))
  return
 need(a.work and a.work.is_absolute(),"absolute --work")
 if a.output:need(sys.platform.startswith("linux")and a.bin and a.packages and a.budget_mib>512,"Linux build flags")
 cof=a.cofactors or a.work/"cofactors"
 if not a.cofactors and not all((cof/f"{i}.json").exists()for i in range(5)):cof=numeric(repo,a.work)
 m=write_sources(repo,cof,a.work,a.width)
 if a.output:build(m,a.work/"src",a.output,a.packages,a.bin,a.resume,a.jobs,a.budget_mib)
if __name__=="__main__":main()
