"""Check all rank weights/crossed columns of the Kummer calculation."""
from fractions import Fraction as R
if not __debug__: raise RuntimeError("Do not run with -O.")
from itertools import combinations
from pathlib import Path
from runpy import run_path
d=run_path(str(Path(__file__).with_name('eight-independent.py')))
px,py,u,v,W4,X,V,Z,P,parts,transform,lin,scale,prod,add,p1,p2,one=[
    d[k] for k in ('px','py','u','v','W4','X','V','Z','P','parts','transform','lin','scale','prod','add','p1','p2','one')]
for sign,a in [(1,p2),(-1,p1)]:
    t=transform(a)
    assert t[()]==-96 and parts(t,2)==scale(-96*sign,P[7])
AA=prod(u[0],v[0])
assert add(p1,p2)==lin((1,AA),(R(-1,4),W4))
assert transform(AA)[()]==320 and not parts(transform(AA),2)
I=transform(add(scale(R(1,2),W4),scale(R(1,2),AA)))
assert I[()]==1184 and not parts(I,2)
assert R(512,I[()])==R(16,37)
joint=lin((2,I),(-1,transform(p1)),(-1,transform(p2)))
assert joint==scale(R(5,4),Z)
assert R(96,joint[()])==R(3,80)
assert R(2*I[()],joint[()])==R(37,40)
print('both signed graph rows and uncentered rank proportions verified')
def p(x,a):return ((x>>a)&1)
def supp(x,t):
    a,b,c,d=(p(x,i) for i in range(4))
    return [a*b ^ c*d, a*c ^ b*d, a*d ^ b*c, a*b ^ a*c ^ c*d][t]
def walsh(v,j):return sum(c*(-1)**((i&j).bit_count()) for i,c in enumerate(v))
cases=0
for t in range(4):
    s=[i for i in range(16)if supp(i,t)]
    assert len(s)==6
    for A in combinations(s,3):
        v=[0 if i not in s else (-1 if i in A else 1) for i in range(16)]
        f=[walsh(v,j)for j in range(16)]
        assert all(k in (-4,0,4) for k in f)
        assert not f[0] and sum(k!=0 for k in f)==6
        for g in range(1,16):
            Dg=-2*sum(v[j]*v[j^g] for j in range(16))
            assert abs(Dg)==4
            assert -R(3,2)-R(-12+Dg,50) in [-R(67,50),-R(59,50)]
            cases+=1
print(cases,'signed bent support/involution combinations verified')
