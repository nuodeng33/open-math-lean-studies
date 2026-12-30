"""Full direct 24-to-32 letter audit for the two active Kummer factors."""
from pathlib import Path
def src(name):
    return (Path(__file__).resolve().parent/name).read_text(encoding='utf8')
exec(src('95-square-sign.py'))
B=scale(F(1,2048),W)
QU=[scale(F(1,192),q)for q in V]
D9={(1<<j)|(1<<(16+(j^5))):(-1)**j.bit_count()for j in range(16)}
def compress(A,B):
 answer=defaultdict(int)
 for x,v in A.items():
    jmask=0
    for i in range(16):
        if x>>i&1:jmask|=1<<(i^5)
    for dd in DIFF:
        y=jmask^dd
        w=B.get(y)
        if not w:continue
        pairs=[(a,b)for a,b in D9.items()if (a & (x|y<<16))==a]
        for skip in ([-1]+list(range(len(pairs))) if jmask==y else [-1]):
            mask=x|y<<16
            out=v*w;t=0
            for row,(pair,coeff) in enumerate(pairs):
                if row==skip: continue
                t+=1
                i=pair&-pair; j=pair^i
                out*=coeff*(-1)**((mask & ((j-1)^((i<<1)-1))).bit_count())
                mask^=pair
            assert mask.bit_count() in (0,2)
            answer[t,mask]+=out
 return clean(answer)
def check(P,Q):
 r=defaultdict(int)
 for j,c in enumerate(P):
    if not c:continue
    r[j,0]+=c
    for m,y in D9.items():r[j-1,m]+=F(j,16)*c*y
 assert clean(r)==Q

DIFF=[0]+[(1<<i)|(1<<j)for i,j in combinations(range(16),2)]
from math import comb
def power(n):
 U=B.copy(); del U[0]
 x={0:1}; y=x
 for j in range(1,5):
    y=mul(U,y)
    x=ax(x,comb(n,j),y)
 return x
n=1000000
P0=P
Bn=power(n)
p1=power(n-1);p2=power(n-2)
e=[1,1,1,-1,-1,-1,-1,-1]

jzero=sumof(scale(F(1,128),Dmark),scale(2,B))
assert not degree(jzero,0)
Zn=scale(n,mul(p1,jzero))
Nn=[]
for a,Q in enumerate(QU):
 q={h:v for h,v in Q.items()if h.bit_count()%4==2}
 Nn.append(scale(n,mul(p1,q)))
 Zn=ax(Zn,F(9*e[a]*comb(n,2),16),mul(p2,mul(q,q)))
def co(U,V):return compress(U,V)
Z=compress(Bn,Bn)
C=sumof(co(Bn,Zn),co(Zn,Bn))
for i,M in enumerate(Nn):C=ax(C,F(9*e[i],16),co(M,M))
def diag(Z):
 p=[Z.get((k,0),F(0))for k in range(17)]
 check(p,Z)
 return p
A=diag(Z);C=diag(C)
H=None
for i,M in enumerate(Nn):
 L=sumof(compress(Bn,M),compress(M,Bn))
 Pneg=ax(P[i],1,shift(P[i],16))
 if H is None:H=[L.get((i,3),F(0))for i in range(17)]
 assert L=={(j,k):v*u for j,v in enumerate(H)for k,u in Pneg.items()if v*u}
print("PASS full 32-letter masks for all 8 old columns")
def test(xx,b):
 def ev(a):return sum(c*xx**(i//2)for i,c in enumerate(a))
 def deriv(a):return sum(i*c*xx**(i//2-1) for i,c in enumerate(a)if i)
 a,z,h=map(ev,[A,C,H])
 assert a>0 and h>0 and (10*n-1-z/a)>0
 k=(deriv(C)*a-z*deriv(A))/(a*a*16)
 assert k<0
 nu=F(3,2)+4*b*b
 s=10*n-1+nu-z/a
 rho2=4*nu*xx*k*k*F(8,9)*(a/h/s)**2
 print("transition", float(rho2)**0.5,"cost bound",float(s),"nu",nu)
 assert F(4,21)<F(459067,10**6)**2<rho2
test(F(167348,10**12),2160)


from itertools import product
single=list(product([1,-1],[-1,1]))
r={(s,t):128-64*s*t for s,t in single}
verts=list(product(single,single))
count=0
def target(k,i):
    return (k>>i)&1
def closed(k):
    return all(target(k,j)for i in range(16)if target(k,i) for j in range(16)if (i&j)==j)
for k in range(1,(1<<16)-1):
    if not closed(k):continue
    count+=1
    total=surf=0
    for i,(a,b) in enumerate(verts):
        if target(k,i):
            t=a[1]-a[0]
            v=b[1]-b[0]
            total+=t*r[b]+v*r[a]
            surf+=t*r[a]*r[b]
    assert total<0 and surf<=0
assert count==166
print('PASS product graph of two oriented squares: 166 strict torus, weak K3')
