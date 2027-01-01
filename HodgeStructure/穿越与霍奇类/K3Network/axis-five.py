"""The untwisted rational character at symmetric degree five, ordinary only."""
from pathlib import Path
import math, runpy
traces=runpy.run_path(str(Path(__file__).with_name("quintic-trace.py")))["traces"]

def class2(n):
    assert n
    e=0
    while not n%2:
        n//=2
        e+=1
    return (2 if e%2 else 1)*(n%8)

def run(p):
    A,B,C=[traces(p,r,1)[0] for r in (1,2,3)]
    assert not (A*A-B)%2 and not (A**3-3*A*B+2*C)%6
    e2=(A*A-B)//2
    e3=(A**3-3*A*B+2*C)//6
    assert e2 and abs(e3)==p**3*abs(e2)
    e=e3//e2
    u=A-e
    v=e2-e*u
    d1=u*u-4*(v-2*e*e)
    d2=(2*e*e+v)**2-4*e*e*u*u
    print(p,(A,B,C),(e,u,v),d1,d2,(class2(d1),class2(d2)))
    assert d1>0 and math.isqrt(d1)**2!=d1
    assert d2>0 and math.isqrt(d2)**2!=d2
    assert u%e
    return (class2(d1),class2(d2))

if __name__=="__main__":
    if not __debug__:raise RuntimeError("asserts required")
    assert run(11)==(1,10)
    assert run(31)==(3,5)
