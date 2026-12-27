"""Optional checks of the restoration utility. No compiler or Lean cache is needed."""
import argparse
import base64
from pathlib import Path
import tempfile
import zlib
import extract as x

def reject(fn,*a):
    try:fn(*a)
    except ValueError:return
    raise AssertionError("accepted invalid input for "+fn.__name__)

def test(repo,local=None):
    cases=[("exact","all",476),("tied","tied",384),("split","028,238,252",406)]
    for mode,who,count in cases:
        q=x.check(repo,who,mode,local if mode=="exact"else None)
        x.require(len(q["order"])==count,"size")
        for k in q["selected"]:
            small=x.plan(repo,k,mode)
            ds=x.sparse_paths(k,mode)
            for path in small["required"]:
                x.require(any(path.startswith(d+"/") or d.startswith(path.rsplit("/",1)[0]+"/") for d in ds),path)
            x.require(all(h==q["hashes"][m]for m,h in small["hashes"].items()),k+" individual plan")
        print(mode,count,sum(q["sizes"].values()),flush=True)
    for name in ("CON","B/C","x.","..","foo../bar","X.com1","x:y"):
        reject(x.module_path,name)
    for selection in ("", "222", "NW028,028", "01/2", "CF019.Final", "../NW020"):
        reject(x.select,selection)
    packed=zlib.compress(b"small")
    for data in (packed[:-1],packed+b"x",packed+packed):
        reject(x.expand64,base64.b64encode(data),5)
    reject(x.expand64,base64.b64encode(packed),4)
    with tempfile.TemporaryDirectory()as tmp:
        temp=Path(tmp)
        manifest=x.restore(repo,["CF236.Final"],temp/"src")
        x.require(len(manifest["order"])==34,"restore")
        x.check(repo,"236",src=temp/"src")
        reject(x.restore,repo,"236",temp/"src")
        f=temp/"src"/"CF236"/"Final.lean"
        with f.open("ab")as out:out.write(b"\n")
        reject(x.check,repo,"236","exact",temp/"src")
        (temp/"bad"/"MonographV2"/"FiniteJobs").mkdir(parents=True)
        (temp/"bad"/x.plan_path("FiniteJobs")).write_bytes(b"{}\n")
        reject(x.plan,temp/"bad","236")
    print("PASS restore, read-back and rejection tests")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=Path(__file__).resolve().parents[2])
    p.add_argument("--compare",type=Path)
    a=p.parse_args()
    test(a.repo,a.compare)
