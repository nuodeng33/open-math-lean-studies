"""Verify the portable Chapter 2 coefficient-norm receipt without invoking Lean."""
import argparse
import base64
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = "1968f2b29eb3a875bb312b48a68b9e91cd0441a7ce36e11a961ab1d2144db8d5"
ROOT = "MeanPairNorms"
PUBLIC = {"MultiplicationBudget.MeanPair." + s for s in
          ("change_norm_bound","pair_estimate_in_coordinates","pair_zero_in_coordinates",
           "mean_pair_fixed_norms")}
STANDARD = "[propext, Classical.choice, Quot.sound]"


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def read():
    b = (HERE/"Index.json").read_bytes().replace(b"\r\n",b"\n")
    need(digest(b)==PIN,"record pin")
    return json.loads(b)


def verify(data,repo):
    base = Path(repo) / "MonographV2/Chapter04"
    parent = json.loads((base/"Evidence/manifest.json").read_bytes())
    name = data["parent"]
    need(name=="MeanPair.Main" and data["source"]==parent["sources"][name]["sha256"]
         and data["object"]==parent["objects"][name],"project import")
    need(digest((base/"Lean/MeanPair/Main.lean").read_bytes().replace(b"\r\n",b"\n"))
         ==data["source"],"parent source")
    need(data["lean"]==parent["lean"] and data["mathlib"]==parent["mathlib"],"versions")
    need(data["outputs"]==read()["outputs"] and ".olean" in data["outputs"],"same checked object")
    need(set(data["commands"])=={ROOT,ROOT+"Audit",ROOT+"Replay"},"commands")
    logs={}
    for n,row in data["commands"].items():
        flags=["-j1","--trust=0","-DwarningAsError=true","-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false","-R",".","-M5000"]
        need(row["argv"]==["lean",*flags,"-o",n+".olean",n+".lean"] and
             type(row["returncode"]) is int and row["returncode"]==0,n+" command")
        b=(HERE/(n+".lean")).read_bytes().replace(b"\r\n",b"\n")
        need(digest(b)==row["sha256"],n+" source")
        logs[n]=base64.b64decode(row["log"],validate=True).decode("utf-8").splitlines()
    strict={f"'{n}' depends on axioms: {STANDARD}" for n in PUBLIC}
    reports={f"V2THEOREM {ROOT} {n} {STANDARD}" for n in PUBLIC}
    need(len(logs[ROOT])==4 and set(logs[ROOT])==strict,"strict declarations")
    need(len(logs[ROOT+"Audit"])==9 and set(logs[ROOT+"Audit"])==strict | reports |
         {"V2MODULE MeanPairNorms 4 4"},"whole-module audit")
    need(logs[ROOT+"Replay"]==["replaying MeanPairNorms"],"independent import-based kernel")
    return dict(modules=1,declarations=4,theorems=4,kernel=ROOT)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=HERE.parent.parent)
    print(verify(read(),p.parse_args().repo))
