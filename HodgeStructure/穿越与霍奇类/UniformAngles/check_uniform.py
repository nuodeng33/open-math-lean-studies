"""Cross-check the checked Lean list against the independently sieved inputs."""
from collections import Counter
from math import gcd,lcm
from pathlib import Path
import ast, re, sys

sys.dont_write_bytecode = True
D = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(D/"StaticAngles"))
from exhaust import candidates,search
from transfers import transfer,signature

F = D/"AngleTransferLean"/"BoundedAlignment"/"Profiles.lean"
source = F.read_text(encoding="utf8")
t = source.split("def labels : List Certificate := ",1)[1].split("def population",1)[0]
rows = ast.literal_eval(t.replace("true","True").replace("false","False"))
frames = {int(k):ast.literal_eval(v) for k,v in
          re.findall(r"^  \| (\d+) => (.*)$",source,re.M)}


def unpack(x):
    return x[0],tuple(x[1:])


def indicator(w,j):
    n,v = w
    assert gcd(j,n)==1
    return int(sum(j*x%n for x in v)==2*n)


def key(w):
    return sum(indicator(w,j)<<i for i,j in enumerate([19,23,89,419]))


def interpolation(x,y):
    if x[0]!=14 or y[0]!=14:
        return False
    for b in ((1,1,3,9),(1,3,3,7),(3,3,3,5)):
        for j in (3,11):
            if (tuple(sorted(i*j%14 for i in b))==x[1] and
                tuple(sorted(i*j%14 for i in (1,3,4,6)))==y[1]):
                return True
    return False


def check():
    assert __debug__
    inputs = [w for n,R in candidates() for w in search(n,R)]
    assert sorted(inputs)==sorted(unpack(x) for x,rev,route in rows)
    assert len(set(inputs))==len(inputs)==76
    print("Fresh sieve agrees on all",len(inputs),"normalized inputs.")
    costs = Counter()
    count = Counter()
    for x,rev,route in rows:
        u = unpack(x)
        k = key(u)
        m,t = frames[k]
        t = unpack(t)
        assert signature(u,m)[0]==signature(t,m)[0]
        z = 0
        for (kind,a,b),end in route:
            v = unpack(end)
            if kind==7:
                assert interpolation(u,v)
            elif kind==8:
                r = (28,(3,11,21,21))
                assert ("XZX",r) in list(transfer(u))
                assert ("ZX",v) in list(transfer(r))
                assert signature(u,m)[1]==signature(v,m)[1]
            else:
                name = ["XZ","ZX","XZX","TW","WT","FH","HF"][kind]
                assert (name,v) in list(transfer(u))
                z += int(kind not in (3,4))
            u = v
        assert z<=2 and signature(u,m)[1]==signature(t,m)[1]
        costs[z] += 1
        count[k] += 1
    assert len(count)==12
    for k,n in sorted(count.items()):
        print(f"tag={k:02} count={n:02} frame={frames[k]}")
    print("cost histogram",sorted(costs.items()))
    print("All representative transfers rechecked.")


if __name__=="__main__":
    check()
