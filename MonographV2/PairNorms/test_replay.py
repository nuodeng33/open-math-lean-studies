"""Exercise receipt rejection after decoding, independently of the outer digest."""
import argparse
import importlib.util
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("norm_record",HERE/"replay.py")
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)


def run(repo):
    ok=v.verify(v.read(),repo)
    changes=[(("lean",),""),(("mathlib",),""),(("source",),"0"*64),(("object",),"0"*64),
             (("outputs",".olean"),"0"*64)]
    for n in v.read()["commands"]:
        for k,new in (("argv",[]),("sha256","0"*64),("returncode",1),("log","")):
            changes.append((("commands",n,k),new))
    for path,bad in changes:
        m=v.read()
        item=m
        for k in path[:-1]:
            item=item[k]
        item[path[-1]]=bad
        try:
            v.verify(m,repo)
        except ValueError:
            continue
        raise ValueError("corruption passed "+str(path))
    return ok,len(changes)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=HERE.parent.parent)
    print(run(p.parse_args().repo))
