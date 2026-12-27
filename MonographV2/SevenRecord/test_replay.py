"""Negative tests on the unpacked historical record."""
import argparse
import copy
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("core_archive_reader",HERE/"replay.py")
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)


def run(repo):
    rec=v.reader()
    result=v.verify(rec,repo)
    first=next(iter(v.json.loads(rec['built.json'])))
    mutations=[
        ("sources.sha256",b"Audit/",b"Xudit/"),
        ("built.json",first.encode(),b"Other"),
        ("replay.json",first.encode(),b"Other"),
        ("Inspection.lean",b"import Audit.",b"import Xudit."),
        ("Probe.lean",b"#print axioms",b"--removed"),
        ("CheckBase.lean",b"example",b"changed"),
        ("CheckSharp.lean",b"example",b"changed"),
        ("CheckProper.lean",b"example",b"changed"),
        ("CheckTarget.lean",b"example",b"changed"),
        ("audit.log",b"replaying ",b"skipping "),
        ("audit.log",b"['--stdin']",b"['Probe.lean']"),
        ("axioms.json",b"propext",b"Other"),
        ("environment.json",b"Quot.sound",b"Other"),
    ]
    failures=0
    for name,a,b in mutations:
        d=copy.copy(rec)
        v.need(a in d[name],(name,a))
        d[name]=d[name].replace(a,b,1)
        try:
            v.verify(d,repo)
        except ValueError:
            failures+=1
        else:
            raise ValueError("accepted mutation in "+name)
    return result,failures


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=HERE.parent.parent)
    print(run(p.parse_args().repo))
