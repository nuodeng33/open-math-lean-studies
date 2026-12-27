"""Read back every source, declaration, strict and official checker record."""
from __future__ import annotations
import base64,json,re,zlib,math
from source185 import ROOT,LABEL,GOALS,PREFIX,UPSTREAM,need,sha,source,read
VERSION="6be762c4573d467cf3159beda61a8e74cc269a36"
PINS=read(ROOT/"Packages.json")
FLAGS=["-j1","--trust=0","-DwarningAsError=true","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-DElab.async=false","-R","."]
ALLOWED={"propext","Classical.choice","Quot.sound"}
BATCH=10
KERNEL=6
def encode(r):
 return base64.b64encode(zlib.compress(json.dumps(r,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode(),9))
def unpack(raw):
 need(len(raw)<24_000_000,"large receipt")
 d=zlib.decompressobj()
 buf=d.decompress(base64.b64decode(raw,validate=True),100_000_000)
 need(d.eof and not d.unconsumed_tail and not d.unused_data,"compression")
 def unique(items):
  keys=[k for k,_ in items]
  need(len(keys)==len(set(keys)),"duplicate key")
  return dict(items)
 return json.loads(buf,object_pairs_hook=unique)
def clean(log,label):
 need(isinstance(log,str)and not re.search(r"(?im)(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx|Lean\.ofReduce\w+)\b",log),label)
def full(name):
 return "BReflection."+name
def bucket(xs,n):
 for i in range(0,len(xs),n):yield xs[i:i+n]
def identity(m,version):
 need("4.37.1" in version and VERSION in version,"Lean version")
 scripts=["source185.py","trace.py","stream.py","compose.py","emit.py","checks185.py","replay.py","Packages.json"]
 return dict(lean=version,pins=PINS,system=185,flags=FLAGS,
     manifest=sha((json.dumps(m,sort_keys=True,indent=2)+"\n").encode()),
     programs={k:sha(source(ROOT/k))for k in scripts})
def probe(names,pure,goals):
 prefix=("module\n" if pure else "")+"".join(("import all "if pure else "import ")+m+"\n"for m in names)
 body="""import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[MODULES]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless selected.contains m do continue
    logInfo m!"MODULE {m} {data.constants.size}"
    for ci in data.constants do
      let name := ci.name
      if let .axiomInfo _ := ci then
        throwError "unexpected axiom declaration {name}"
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {name}"
      let row := Json.mkObj [
        ("module", toJson m.toString), ("name", toJson name.toString),
        ("theorem", toJson ci.isTheorem), ("axioms", toJson (axs.map Name.toString))]
      logInfo m!"DECL {row.compress}"
"""
 return (prefix+body.replace("MODULES",", ".join(chr(96)+m for m in names))+"".join("#print axioms "+x+"\n"for x in goals)).encode()
def audits(order):
 base=[full(n)for n in UPSTREAM]
 need(order[:len(base)]==base,"first checks")
 pieces=[base,*bucket(order[len(base):],BATCH)]
 for i,ns in enumerate(pieces):
  suffix=GOALS if i+1==len(pieces)else []
  yield f"Audit{i:03d}",ns,probe(ns,i==0,suffix),suffix
def read_audit(log,names,goals):
 clean(log,"audit")
 lines=iter(log.splitlines())
 decl={};counts={};claims={}
 tail=[]
 for text in lines:
  if text.startswith("MODULE "):
   _,n,count=text.split()
   need(n in names and n not in counts,"audit coverage")
   counts[n]=int(count)
   rows={}
   for _ in range(int(count)):
    line=next(lines)
    need(line.startswith("DECL "),n)
    entry=json.loads(line[5:])
    need(set(entry)=={"name","module","theorem","axioms"}and entry["module"]==n,n+" declaration")
    name=entry["name"];axs=entry["axioms"]
    need(type(entry["theorem"])is bool and isinstance(name,str) and name and name not in rows,n+" name")
    need(isinstance(axs,list)and len(set(axs))==len(axs)and set(axs)<=ALLOWED,n+" axioms")
    rows[name]=entry
   decl[n]=rows
  else:
   tail=[text,*lines];break
 need(set(counts)==set(names),"declaration audit coverage")
 text="\n".join(tail).strip()
 for goal in goals:
  pat=r"^'"+re.escape(goal)+r"' depends on axioms:\s*\[([^\]]*)\]"
  m=re.match(pat,text)
  need(m,"named endpoint "+goal)
  axs=[s.strip()for s in m[1].split(",") if s.strip()]
  need(len(set(axs))==len(axs)and set(axs)<=ALLOWED,"goal axioms")
  claims[goal]=sorted(axs)
  text=text[m.end():].strip()
 need(not text,"unexpected audit output")
 return decl,claims
def kernel(log,names):
 clean(log,"kernel")
 lines=log.splitlines()
 need(sorted(lines)==sorted("replaying "+n for n in names),"kernel coverage")
def valid_sha(h):return isinstance(h,str)and re.fullmatch("[a-f0-9]{64}",h)
def objects_for(manifest,objects):
 order=manifest["order"]
 need(set(objects)==set(order)and order[-1]==LABEL,"object coverage")
 base=set(full(n)for n in UPSTREAM)
 for n in order:
  row=objects[n];meta=manifest["sources"][n]
  need(row["src"]==row["src_after"]==meta["sha256"],n+" source")
  need(row["parts"]==row["parts_after"]and valid_sha(row["obj"])and row["obj"]==row["parts"][".olean"],n+" object")
  ext=set(row["parts"])
  needed={".olean",".olean.private",".olean.server"} if n in base else {".olean"}
  need(needed<=ext<=needed|{".ir",".ir.sig"} and all(map(valid_sha,row["parts"].values())),n+" companions")
  need(row["deps"]=={d:objects[d]["obj"]for d in meta["imports"]if d in objects},n+" dependencies")
def named_theorems(entries):
 # Lean emits rewrite rules for the shared data and its evaluation in
 # each of the five independent consumers of each target. They are not
 # additional coefficient checks or available as user-facing conclusions.
 generated={PREFIX+f"qDT{t}W{kind}.eq_1":
            {full(f"OcticDirectT{t}C{j}Consume"):
             (["propext"] if kind=="Data" else ["propext","Classical.choice","Quot.sound"])
             for j in range(5)}
            for t in range(5)for kind in ("Data","Val")}
 seen={key:{}for key in generated}
 records={}
 for n,rows in entries.items():
  for k,entry in rows.items():
   if k in generated:
    need(entry["theorem"] is True and n not in seen[k],k+" equation")
    seen[k][n]=entry["axioms"]
   elif entry["theorem"] and k.startswith(PREFIX):
    need(k not in records,"duplicate theorem "+k)
    records[k]=(n,sorted(entry["axioms"]))
 need(seen==generated,"consumer equation coverage")
 return records

def verify(manifest,r):
 need(set(r)=={"identity","objects","order","probes","logs","exit","sha256","seconds","rss_mib","counts","claims"},"receipt fields")
 need(r["identity"]==identity(manifest,r["identity"]["lean"]),"worker identity")
 order=manifest["order"]
 need(r["order"]==order,"ordered closure")
 objects_for(manifest,r["objects"])
 required={n+".strict.log"for n in order}
 logs=r["logs"]
 probes={};entries={};claims={}
 for label,names,buf,goals in audits(order):
  probes[label]=sha(buf)
  required.add(label+".log")
  rows,axs=read_audit(logs[label+".log"],names,goals)
  entries.update(rows);claims.update(axs)
 need(r["probes"]==probes and set(entries)==set(order),"probe hashes")
 need(r["counts"]=={m:len(es)for m,es in entries.items()} and r["claims"]==claims,"audit totals")
 records=named_theorems(entries)
 for name in GOALS:
  owner=LABEL if name==GOALS[-1]else full("OcticDirectFinal")
  need(records.get(name)==(owner,claims[name]),name+" theorem")
 checks={n for n in records if re.fullmatch(re.escape(PREFIX)+r"qDT[0-4]C[0-4]E\d+_check",n)}
 need(checks=={PREFIX+x for x in manifest["checks"]},"coefficient checks")
 for t in range(5):
  need(PREFIX+f"qDT{t}_zero"in records,"direction")
  for k in range(5):
   need(PREFIX+f"qDT{t}C{k}_relation"in records,"column")
 for i,batch in enumerate(bucket(order,KERNEL)):
  label=f"Kernel{i:03d}.log"
  kernel(logs[label],batch);required.add(label)
 for key in ("logs","exit","sha256","seconds","rss_mib"):need(set(r[key])==required,key+" coverage")
 for name,text in logs.items():
  need(type(r["exit"][name])is int and r["exit"][name]==0 and r["sha256"][name]==sha(text.encode()),name+" status")
  need(math.isfinite(r["seconds"][name])and r["seconds"][name]>=0 and type(r["rss_mib"][name])is int and r["rss_mib"][name]>=0,name+" resources")
  clean(text,name)
 return dict(modules=len(order),declarations=sum(r["counts"].values()),checks=len(checks),endpoints=claims)
