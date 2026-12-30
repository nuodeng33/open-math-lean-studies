"""A sharp scalar guarantee over passive forms of bounded primitive pairing. Standard library only."""
from pathlib import Path
if not __debug__:raise RuntimeError("Run without -O")
p=Path(__file__).resolve().parent
exec((p/'95-square-sign.py').read_text(encoding='utf8'))
from math import comb, factorial
def lower(Q,A):
 out=defaultdict(F)
 for k,x in Q.items():
    a=k&-k;b=k^a
    for j,y in A.items():
       if j&k==k: out[j^k]+=x*y*(-1)**((j&((a<<1)-1^(b-1))).bit_count())
 return clean(out)
B=scale(F(1,2048),W)
QU=[scale(F(1,192),{h:v for h,v in q.items() if h.bit_count()%4==2})for q in V]
e=[1,1,1,-1,-1,-1,-1,-1]
Q=scale(F(9,16),sumof(*[scale(i,mul(v,v))for i,v in zip(e,QU)]))
jzero=sumof(scale(F(1,128),Dmark),scale(2,B))
o={0:1}
seq=[o,B]
for i in range(2,13):seq.append(mul(B,seq[-1]))
def inner(A,B):
 ans=defaultdict(F)
 for k,v in A.items():
    m=k.bit_count()//2
    if k in B: ans[m]+=(-1)**m*v*B[k]
 return clean(ans)

T0=[scale(F(1,192),{h:v for h,v in q.items() if h.bit_count()%4==0}) for q in V]
Q0=scale(F(9,32),sumof(*[scale(i,mul(v,v))for i,v in zip(e,T0)]))
R=sumof(mul(B,jzero),Q0)


def pure_C():
 d={}
 target=next(f for q in Path(__file__).resolve().parents for f in (q,q/'穿越与霍奇类') if (f/'nine_contraction.py').is_file())
 exec((target/'nine_contraction.py').read_text(encoding='utf8'),d)
 assert d['P']==P
 return scale(F(1,896),d['C']),scale(F(1,896*360),d['E']),d['Om']
V0,G,om=pure_C()
d8=mul(om,om)
assert inner(G,G)=={4:F(2,49)}
assert all(not lower(p,G) and not mul(p,G)for p in P)
assert degree(B,4)==scale(-F(1,4),om)
for row,w,r in ((B,F(1,48),-7),(jzero,F(1,24),-28),(Q,-F(3,8),0),(R,F(1,8),-28)):
 m=ax(ax(degree(row,8),-w,d8),-r,G)
 assert sumof(*(mul(p,lower(p,m)) for p in P))==scale(36,m)
print("PASS simultaneous primitive projection")
def read(n):
 a=seq[n]
 z=ax(scale(n,mul(seq[n-1],jzero)),comb(n,2),mul(seq[n-2],Q))
 col=scale(n,mul(seq[n-1],QU[0]))
 A=inner(a,V0)
 C=inner(z,V0)
 H=scale(F(1,8),inner(lower(P[0],col),V0))
 CJ=inner(V0,scale(n,mul(seq[n-1],jzero)))
 CB=inner(V0,scale(-n,mul(seq[n-2],R)))
 return ({i//2:v for i,v in t.items()} for t in [A,C,H,CJ,CB])
def interpolate(v):
    # Forward differences starting at n=2, degree at most nine.
    v=v[:]
    P={0:F(1)};A={}
    for j in range(10):
        A=ax(A,v[0]/F(factorial(j)),P)
        P=ax({i+1:c for i,c in P.items()},-(j+2),P)
        v=[x-y for x,y in zip(v[1:],v)]
    assert not any(v)
    return A
series=[list(read(n)) for n in range(2,13)]
A,C,H,CJ,CB=[{(i,k):v for i in range(9)
    for k,v in interpolate([row[j].get(i,F(0)) for row in series]).items()} for j in range(5)]

assert all(j<=i for i,j in A)
assert all(j<=i for i,j in CJ) and all(j<=i for i,j in CB)
assert all(j<=i+1 for i,j in C) and all(j<=i+1 for i,j in H)
print("PASS scalar products and finite-difference formulas for n=2..12")
def VAL(a,n,x):
 return sum(v*n**k*x**i for (i,k),v in a.items())
def deriv(a):
 return {(i-1,k):v*i for (i,k),v in a.items()if i}
def mul(p,q):
 r=defaultdict(F)
 for (i,j),v in p.items():
    for (k,l),w in q.items():
       r[i+k,j+l]+=v*w
 return {k:v for k,v in r.items()if v}
def add(p,q,a=1):
 r=defaultdict(F,p)
 for k,v in q.items():r[k]+=v*a
 return {k:v for k,v in r.items()if v}
def shift(p,dim,v):
 r=defaultdict(F)
 for (i,j),z in p.items():
    for m in range((i,j)[dim]+1):
      a,b=((m,j),(i,m))[dim]
      r[a,b]+=z*comb((i,j)[dim],m)*v**((i,j)[dim]-m)
 return {k:v for k,v in r.items()if v}

def high(p):
    assert all(j<=i+3 for i,j in p)
    return {(i,0):v for (i,j),v in p.items()if i+3==j}

def positive(g):
    assert g.get((0,0),0)>0 and min(g.values())>0
def scalar(C,charge):
    Y=add(mul(charge,A),C,-1)
    positive(shift(Y,1,2))
    B=add(mul(A,deriv(C)),mul(C,deriv(A)),-1)
    d=mul({(1,0):1},mul(B,B))
    h=mul({(0,0):18},mul(A,mul(mul(H,H),Y)))
    positive(shift(h,1,2))
    return d,h,Y
lo=F(514,1000)
A0,C0,CJ0,CB0=A,C,CJ,CB
vertices=[]
def at1(g):
 return {(i,0):v for (i,j),v in shift(g,1,1).items() if j==0}
for eta in (-32,32):
 p={(2,1):F(2*(1-eta),7)}
 A=add(A0,p);C=add(C0,p,4);CJ=add(CJ0,p,4);CB=add(CB0,p,-4)
 positive(shift(A,1,2));positive(shift(H,1,2))
 for active in (False,True):
  for extreme in (0,1):
    if not active:
        Cost={(0,1):5+extreme,(0,0):-1}
        Cr=add(C,CB,extreme)
    else:
        Cost={(0,2):5+extreme,(0,0):-1}
        Cr=mul({(0,1):1},add(CJ,CB,extreme))
    d,h,y=scalar(Cr,Cost)
    residual=add({k:v*lo**2 for k,v in h.items()},d,-1)
    delta=shift(residual,1,2)
    if not active:
        if not extreme:
            for g in (A,H,y,residual):positive(at1(g))
        lower={(i,j):v for (i,j),v in delta.items() if j!=i+3}
        positive(lower)
        vertices.append((high(d),high(h)))
    else:
        positive(delta)
    print('PASS vertex bounds',eta,active,extreme)
(d,h),(d1,h1),(d2,h2),(d3,h3)=vertices
assert d==d1==d2==d3 and h==h2 and h1==h3
assert min(add(h1,h,-1).values())>0
upper=F(514100188330,10**12)
lower=F(514100188329,10**12)
c=F(208094882,10**9)
assert VAL(d,1,c)>lower**2*VAL(h,1,c)>lo**2*VAL(h,1,c)
g=add({k:v*upper**2 for k,v in h.items()},d,-1)
assert max(i for i,j in g)==14
def quad(p):
    assert set(p)=={(i,0)for i in range(15)}
    assert all(p[i,0]>0 for i in range(2,15))
    assert p[0,0]>0 and 4*p[0,0]*p[2,0]>p[1,0]**2
quad(shift(g,0,c))
quad(shift({(14-i,j):v*c**i for (i,j),v in g.items()},0,1))
print("PASS lower and upper bound for the limiting scalar supremum",lower,upper)
