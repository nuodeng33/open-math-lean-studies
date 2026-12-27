"""Small unit and rejection tests. These never create a certificate."""
import argparse,json,re,sys,io,tempfile
from pathlib import Path
import checks185 as c
import source185 as s
from replay import leanfile

def reject(f,*args):
 try:f(*args)
 except (ValueError,TypeError,KeyError,StopIteration,AssertionError):return 1
 raise AssertionError("invalid input accepted by "+f.__name__)
def test(repo):
 s.check_static(repo)
 a,rows=s.raw(repo)
 assert s.words(rows)[0]!=s.words(rows)[1]
 source=s.initial(repo)
 p=s.ROOT/"Lean/BReflection/OcticDirectRequiredTargets.lean"
 targets=re.search(r"targets : List .*?:=\s*(\[\[.*?\]\])",p.read_text(encoding="utf8"))[1]
 assert list(map(int,re.findall(r"\((\d+),1\)",targets)))==[32**i for i in s.DIRECTIONS]
 n=0
 n+=reject(leanfile,"BReflection...Escape")
 n+=reject(leanfile,"../escape")
 n+=reject(s.words,[{(32,)*11:1}])
 n+=reject(s.words,[{(0,)*11:10007}])
 for size in range(1,19):
  for width in range(5):
   assert [i for group in s.grouping(size,width) for i in group]==list(range(size))
 # Parser tests use zero cofactors, which must fail the real identity checks.
 x=dict(schema="octic-q185-compact-cofactor-v1",chart=185,target=0,
        directionCofactor=[[]for _ in range(8)],baseCofactor=[[[]for _ in range(10)]for _ in range(5)])
 with tempfile.TemporaryDirectory()as tmp:
  files=[]
  for t in range(5):
   f=Path(tmp)/(str(t)+".json");files.append(f)
   f.write_bytes(json.dumps(dict(x,target=t)).encode())
  n+=reject(s.validate,a,rows,files)
  parsed=json.loads(s.render(a,"plan","--cofactors",*files))
  assert not parsed["provisional"]
  args=["--plan-json",json.dumps(parsed)]
  base=s.render(a,"shared",*args)
  s.check_words(rows,base)
  n+=reject(s.check_words,rows[1:]+rows[:1],base)
  for t in (0,4):
   flags=args+["--cofactor",files[t]]
   comp=flags+["--component",str(t)]
   for n0 in ("base","pairs","weights","target","consumer"):
    buf=s.render(a,n0,*comp,"--packed-data")
    assert buf.startswith(b"import BReflection.")
   degree=json.loads(s.render(a,"manifest",*flags))["components"][t]["outerDegree"]
   degrees=",".join(map(str,range(degree+1)))
   buf=s.render(a,"check-group",*comp,"--degrees",degrees)
   assert len(re.findall(rb"(?m)^theorem qDT\dC\dE\d+_check",buf))==degree+1
   n+=reject(s.render,a,"check-group",*comp,"--degrees","0,0")
   n+=reject(s.render,a,"consumer",*comp,"--grouping","0;0")
 for msg in ("x: error: invalid","warning: omitted","PANIC","sorryAx","Lean.ofReduceBool"):
  n+=reject(c.clean,msg,"diagnostic")
 n+=reject(c.unpack,c.encode({"ok":0})[:-1])
 names=["A","B"]
 c.kernel("replaying B\nreplaying A\n",names)
 n+=reject(c.kernel,"replaying B\n",names)
 n+=reject(c.kernel,"replaying A\nreplaying B\nreplaying B\n",names)
 n+=reject(c.kernel,"replaying A\nreplaying B\nother\n",names)
 def row(name):
  return json.dumps(dict(name=name,module="A",theorem=True,axioms=["propext"]))
 log="MODULE A 1\nDECL "+row("fixture")+"\n'fixture' depends on axioms: [propext]\n"
 records,claims=c.read_audit(log,["A"],["fixture"])
 assert claims=={"fixture":["propext"]}and list(records["A"])==["fixture"]
 n+=reject(c.read_audit,log.replace("propext","unknown"),["A"],["fixture"])
 n+=reject(c.read_audit,log,["A","B"],["fixture"])
 n+=reject(c.read_audit,log,["A"],["other"])
 n+=reject(c.read_audit,log.replace("MODULE A 1","MODULE A 2"),["A"],["fixture"])
 n+=reject(c.read_audit,log+"other",["A"],["fixture"])
 n+=reject(c.read_audit,log.replace('"module": "A"','"module": "B"'),["A"],["fixture"])
 print("PASS",n,"rejections")
if __name__=="__main__":
 if not __debug__:raise SystemExit("Optimized Python is unsupported")
 p=argparse.ArgumentParser()
 p.add_argument("--repo",type=Path,default=s.REPO)
 test(p.parse_args().repo)
