"""Chern check on the blowup (only the sum of all 16 exceptional divisors is needed)."""
from fractions import Fraction as F
from math import factorial
from collections import defaultdict
if not __debug__:raise RuntimeError("Assertions required")

# 0..3 are the letters on B, 4..7 on C, and bit 8 denotes the exceptional sum.
def mul(x,y):
    r=defaultdict(int)
    for a,c in x.items():
        for b,d in y.items():
            u,v=a%256,b%256
            if u&v or ((a|b)&256 and (u|v)&15):continue
            t=u|v
            c0=c*d*(-1)**sum((v%2**j).bit_count()for j in range(8)if (u>>j)&1)
            if a&b&256:t+=15;c0*=-16
            elif (a|b)&256:t+=256
            r[t]+=c0
    return {k:v for k,v in r.items()if v}
def plus(*xs):
    r=defaultdict(int)
    for u,x in xs:
        for a,b in x.items():r[a]+=u*b
    return {k:v for k,v in r.items()if v}
def ex(x):
    a=y={0:1}
    for j in range(1,5):
        y=mul(x,y)
        a=plus((1,a),(F(1,factorial(j)),y))
    return a
def block(k):
    return [{(1<<a|1<<b)<<k:1,(1<<c|1<<d)<<k:t}for a,b,c,d,t in
        [(0,1,2,3,1),(0,2,1,3,-1),(0,3,1,2,1),(0,1,2,3,-1),(0,2,1,3,1),(0,3,1,2,-1)]]
A=block(0); B=block(4)
D,U=A[3],B[3]; R={256:1};p={15:1};q={240:1}
w={33:1,18:-1,132:-1,72:1}
eps=[1]*3+[-1]*3
assert not plus((1,mul(w,w)),(2,mul(D,U)),*[(g,mul(a,b)) for g,a,b in zip(eps,A,B)])
ch=plus((F(1,3),ex(plus((2,D),(-6,U)))),
        (F(1,3),ex(plus((3,D),(3,U),(3,w)))),
        (F(1,3),ex(plus((3,D),(3,U),(-3,w),(-1,R)))))
d0=plus((F(8,3),D),(F(-1,3),R))
out=mul(ch,ex(plus((-1,d0))))
a4=plus((F(-1,3),D),(F(-1,3),R))
mixed=plus(*[(-3*g,mul(a4 if i==3 else a,b))
        for i,(g,a,b) in enumerate(zip(eps,A,B))])
target=plus((1,{0:1}),(-2,p),(-18,q),(1,mixed),(9,mul(d0,q)),(72,mul(p,q)))
assert out==target,(out,target)
print("Rank three blowup, normalized character, all degrees PASS")
