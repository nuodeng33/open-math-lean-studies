"""Generate and verify the finite-field directions for original system 185."""
from __future__ import annotations
import argparse,contextlib,hashlib,io,json,lzma,os,re,subprocess,sys
from pathlib import Path
from collections import defaultdict
from emit import emit_source
ROOT=Path(__file__).resolve().parent
REPO=ROOT.parents[1]
ARCHIVE="Monograph/ABC/ReviewB/bases.json.xz"
ARCHIVE_SHA="cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425"
ROW_SHA="7c6a92c7ee6c643ab21b0b4cd47c2b5346c7616f45fa02d933f1b7f921aed39e"
UPSTREAM={
 "KroneckerSoundness":"fc03f9da714235af666ca63aae83b60b10401a5ec6693b640dce54cd8c9970d8",
 "KroneckerTree":"f6c2d1c4287c26a43ea57c0e8b68893fa91ef39b0ee6c8bef39d670233ed5aa0",
 "TransferWideSoundness":"bb0dab12fbfcc9f1f81b5979f9254b53bcfb6db3a6b159d48fc39aa8bec6baee"}
LOWS=["H00PackedProductIdentity","H00PackedModZero","OcticPackedLinearRows",
      "OcticOuterSlices","OcticRankCommonBase","OcticRankColumns","OcticDirectionIdeal"]
LABEL="BReflection.OcticDirectRequiredTargets"
PREFIX="MultiplicationBudget.BReflection.OcticRank."
GOAL="sys185_reflection_octic_rank_qsq0_dir_ideal"
GOALS=[PREFIX+n for n in ["q185_compact_all_directions_zero","q185_compact_direction_ideal",GOAL]]
IMPORT=re.compile(r"(?m)^(?:(?:public|private|meta) +)*import +(?:all +)?([\w.]+)\s*$")
BASE=(2,3,4,5,6,8);DIRECTIONS=(0,1,7,9,10);P=10007
def need(v,label):
 if not v:raise ValueError(str(label))
def sha(data):return hashlib.sha256(data).hexdigest()
def source(p):return p.read_bytes().replace(b"\r\n",b"\n")
def save(p,data):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():need(p.read_bytes()==data,p.name+" changed");return
 with p.open("xb")as f:f.write(data)
def output(p,q):save(p,(json.dumps(q,sort_keys=True,indent=2)+"\n").encode())
def read(p):return json.loads(p.read_bytes())
def raw(repo):
 buf=(repo/ARCHIVE).read_bytes()
 need(sha(buf)==ARCHIVE_SHA,"pinned ReviewB")
 a=json.loads(lzma.decompress(buf))
 need(len(a)==335 and a[185][:2]==["reflection_octic_rank","qsq0"] and sha(a[185][2].encode())==ROW_SHA,"case")
 var,p,body=a[185][2].split("\n",2)
 need(var=="a,f,g,x,t,u,c,s,r,n,m" and p=="10007","field and variables")
 rows=[parse(text,var.split(",")) for text in body.split(",") if text.strip()]
 need(len(rows)==26 and all(rows),"26 equations")
 need(all(all(sum(e[j]for j in DIRECTIONS)==(0 if i<3 else 1 if i<11 else 2)for e in row)for i,row in enumerate(rows)),"degrees")
 need({tuple(e[j] for j in DIRECTIONS)for r in rows[11:]for e in r}==
      {tuple(int(j==k)+int(j==l)for j in range(5))for k in range(5)for l in range(k,5)}
      and all(len(r)==1 for r in rows[11:]),"quadratic rows")
 return a,rows
def parse(text,vars):
 q=defaultdict(int)
 t=text.strip().replace(" ","")
 parts=re.findall(r"[+-]?[^+-]+",t)
 need(t=="".join(parts),"parse")
 for term in parts:
  c=-1 if term[0]=="-"else 1
  e=[0]*len(vars)
  for part in term.lstrip("+-").split("*"):
   if part.isdecimal():c*=int(part)
   else:
    x,sep,d=part.partition("^")
    need(x in vars and (not sep or d.isdecimal()),"exponents")
    e[vars.index(x)]+=int(d) if sep else 1
  q[tuple(e)]+=c
 return {m:v%P for m,v in q.items()if v%P}
def words(rows):
 values=[]
 for row in rows:
  pairs=[]
  for e,c in row.items():
   need(len(e)==11 and max(e)<32 and 0<c<P,"word width")
   pairs.append((sum(v*32**j for j,v in enumerate(e)),c))
  need(len(pairs)<=512,"fuel")
  value=sum(((k<<14)|v)<<(80*i)for i,(k,v)in enumerate(sorted(pairs)))
  need(0<value<1<<(80*len(pairs)),"word bound")
  values.append(value)
 return values
def numeric(repo,work):
 need(sys.platform.startswith("linux") and __debug__,"Linux generation")
 a,_=raw(repo)
 import flint
 work.mkdir(parents=True,exist_ok=True)
 args=[sys.executable,"-B","-X","utf8"]
 src=str(repo/ARCHIVE)
 trace=work/"trace"
 if not (trace/"manifest.json").exists():
  with (work/"ranks.log").open("xb")as f,(work/"stream.log").open("xb")as g:
   with subprocess.Popen([*args,str(ROOT/"trace.py"),src,"185"],stdout=subprocess.PIPE,stderr=f)as proc:
    try:
     out=subprocess.run([*args,str(ROOT/"stream.py"),str(trace)],stdin=proc.stdout,stderr=g)
    finally:proc.stdout.close()
    need(proc.wait()==0 and out.returncode==0,"trace generation")
 manifest=read(trace/"manifest.json")
 need(manifest["complete"] and manifest["files"],"complete trace")
 for t in manifest["files"]:
  name=t["file"]
  need(re.fullmatch(r"trace-(?:prep|round[0-9]{2})-[0-9]+\.jsonl",name),"trace filename")
  file=trace/name
  need(file.is_file() and not file.is_symlink() and file.stat().st_size==t["bytes"] and sha(file.read_bytes())==t["sha256"],name)
 print("TRACE",manifest["total_bytes"],flush=True)
 dest=work/"cofactors"
 dest.mkdir(exist_ok=True)
 for i in range(5):
  p=dest/f"{i}.json"
  if not p.exists():
   with (work/f"reverse{i}.log").open("wb")as err:
    data=subprocess.check_output([*args,str(ROOT/"compose.py"),src,str(trace),str(i)],stderr=err)
   need(json.loads(data)["target"]==i,"direction")
   save(p,data)
  print("COFACTOR",i,p.stat().st_size,sha(p.read_bytes()),flush=True)
 output(work/"Origin.json",dict(input=ROW_SHA,archive=ARCHIVE_SHA,trace=sha((trace/"manifest.json").read_bytes()),
    flint=flint.__version__,cofactors=[sha((dest/f"{i}.json").read_bytes())for i in range(5)]))
 return dest

def validate(a,rows,files):
 # Independent tuple convolution over F_10007. Only the first 11 rows are used in this step.
 gb=[parse(text,list("gxtucr"))for text in a[185][3].split("[",1)[1].split("]")[0].split(",")[5:]]
 need(len(gb)==10,"base generators")
 def coeffs(xs):
  d={}
  for key,c in xs:
   need(len(key)==6 and all(type(n)is int and 0<=n<128 for n in key),"cofactor exponents")
   need(type(c)is int and 0<c<P and tuple(key)not in d,"unique canonical coefficient")
   d[tuple(key)]=c
  return d
 def col(row,k):
  return {tuple(e[j]for j in BASE):v for e,v in row.items()if e[DIRECTIONS[k]]}
 result=[]
 for t,file in enumerate(files):
  x=read(file)
  need(x["schema"]=="octic-q185-compact-cofactor-v1" and x["target"]==t and x["chart"]==185,"cofactor identity")
  w=[coeffs(y)for y in x["directionCofactor"]]
  b=[[coeffs(y)for y in r]for r in x["baseCofactor"]]
  need(len(w)==8 and len(b)==5 and all(len(r)==10 for r in b),"dimensions")
  for k in range(5):
   acc=defaultdict(int)
   for left,right in [*zip(w,[col(r,k)for r in rows[3:11]],strict=True),*zip(b[k],gb,strict=True)]:
    for m,c in left.items():
     for n,d in right.items():acc[tuple(r+s for r,s in zip(m,n,strict=True))]+=c*d
   acc[(0,)*6]-=int(t==k)
   need(not any(v%P for v in acc.values()),f"cofactor identity {t} {k}")
   result.append(len(acc))
 return result

def render(a,part,*args):
 out=io.StringIO()
 with contextlib.redirect_stdout(out):emit_source(["--part",part,*map(str,args)],a)
 return out.getvalue().encode("utf8")
def initial(repo):
 low={}
 for n,h in UPSTREAM.items():
  data=source(repo/"MonographV2/Chapter03/Lean/BReflection"/(n+".lean"))
  need(sha(data)==h,n)
  low[n]=data
 for n in LOWS:low[n]=source(ROOT/"Lean/BReflection"/(n+".lean"))
 return low
def grouping(n,width):
 if width:return [list(range(i,min(i+width,n)))for i in range(0,n,width)]
 return [list(range(a,min(b,n)))for a,b in [(0,2),(2,4),(4,7),(7,n)] if a<min(n,b)]
def write_sources(repo,cof,work,width=0):
 a,rows=raw(repo)
 files=[cof/f"{i}.json"for i in range(5)]
 tests=validate(a,rows,files)
 plan=json.loads(render(a,"plan","--cofactors",*files))
 need(not plan["provisional"]and plan["identities"]>0,"full plan")
 args=["--plan-json",json.dumps(plan)]
 sources=initial(repo)
 def put(n,part,*more):
  key="OcticDirect"+n
  need(key not in sources,key)
  sources[key]=render(a,part,*args,*more)
 put("Shared","shared")
 check_words(rows,sources["OcticDirectShared"])
 identities=[]
 for t,file in enumerate(files):
  root=f"T{t}";flags=["--cofactor",str(file)]
  put(root+"Weights","weights",*flags,"--packed-data")
  stats=json.loads(render(a,"manifest",*args,*flags))
  need(stats["target"]==t and len(stats["components"])==5,"component index")
  for k,meta in enumerate(stats["components"]):
   cls=root+f"C{k}"
   n=meta["outerDegree"]+1
   groups=grouping(n,width)
   need(meta["component"]==k and len(meta["checks"])==n and [j for g in groups for j in g]==list(range(n)),"coverage")
   fields=[*flags,"--component",str(k)]
   put(root+f"B{k}","base",*fields,"--packed-data")
   put(cls+"Pairs","pairs",*fields)
   strings=[]
   for g in groups:
    strings.append(",".join(map(str,g)))
    sub="E"+str(g[0])if len(g)==1 else "G"+"_".join(map(str,g))
    put(cls+sub,"check-group",*fields,"--degrees",strings[-1])
    identities.extend(f"qDT{t}C{k}E{j}_check"for j in g)
   put(cls+"Consume","consumer",*fields,"--grouping",";".join(strings))
  put(root+"Final","target",*flags)
  print("GENERATED",t,len(sources),len(identities),flush=True)
 put("Final","final")
 need(sha(sources["OcticDirectFinal"])=="7f6b6b3f9ebd70d135e9f4ff14d6f5af1e6f4978e74c6f64913494b55cc93135","direction endpoint")
 sources["OcticDirectRequiredTargets"]=source(ROOT/"Lean/BReflection/OcticDirectRequiredTargets.lean")
 need(len(identities)==len(set(identities))==plan["identities"],"all slices")
 ordered={};names=[]
 for short,buf in sources.items():
  mod="BReflection."+short
  text=buf.decode("utf8")
  deps=IMPORT.findall(text)
  need(deps and len(deps)==len(set(deps))and all(d in ordered or d.startswith("Mathlib.")for d in deps),mod+" imports")
  code=text.replace("/-! Exact zero-axiom Kronecker substitution", "/-! Kronecker substitution") if short=="KroneckerSoundness" else text
  need(not re.search(r"\b(?:axiom|sorry|admit|unsafe|native_decide)\b|#eval",code),mod+" forbidden declaration")
  save(work/"src"/"BReflection"/(short+".lean"),buf)
  ordered[mod]=dict(sha256=sha(buf),bytes=len(buf),imports=deps)
  names.extend(re.findall(r"(?m)^theorem (qDT\dC\dE\d+_check)\s*:",text))
 seen=set()
 def visit(m):
  if m in seen:return
  for d in ordered[m]["imports"]:
   if d in ordered:visit(d)
  seen.add(m)
 visit(LABEL)
 need(names==identities and seen==set(ordered),"all generated declarations reachable")
 manifest=dict(system=185,archive=ARCHIVE_SHA,input=ROW_SHA,variables=list("afgxtucsrnm"),field=P,
   goals=GOALS,columns=list(DIRECTIONS),words=[hex(v)for v in words(rows)],rank=plan,
   checks=identities,checked_coefficients=tests,cofactors=[sha(f.read_bytes())for f in files],
   order=list(ordered),sources=ordered,group_width=width,root=LABEL)
 output(work/"Sources.json",manifest)
 print("SOURCES",len(ordered),sum(r["bytes"]for r in ordered.values()),len(identities),sha((work/"Sources.json").read_bytes()),flush=True)
 return manifest
def check_words(rows,data):
 m=re.findall(rb"def qDirectOrig : List .*? := \[([^\]]+)\]",data)
 need(len(m)==1 and list(map(lambda x:int(x,16),m[0].split(b",")))==words(rows),"26 packed originals")
def check_static(repo):
 a,rows=raw(repo)
 before=initial(repo)
 stub=["--plan-json",json.dumps(dict(outer=0,inner=[1,2,3,4,5],radix=16))]
 check_words(rows,render(a,"shared",*stub))
 need(sha(render(a,"final",*stub))=="7f6b6b3f9ebd70d135e9f4ff14d6f5af1e6f4978e74c6f64913494b55cc93135","template")
 print("INPUTS",len(before),len(rows),sum(map(len,rows)),ROW_SHA)
def main():
 if not __debug__:raise SystemExit("Optimized Python is unsupported")
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument("--repo",type=Path,default=REPO)
 p.add_argument("--work",type=Path)
 p.add_argument("--cofactors",type=Path)
 p.add_argument("--width",type=int,choices=[0,1,2,3,4],default=0)
 p.add_argument("--check",action="store_true")
 a=p.parse_args()
 repo=a.repo.resolve(strict=True)
 if a.check:check_static(repo);return
 need(a.work and a.work.is_absolute(),"absolute --work")
 cof=a.cofactors or numeric(repo,a.work)
 write_sources(repo,cof,a.work,a.width)
if __name__=="__main__":main()
