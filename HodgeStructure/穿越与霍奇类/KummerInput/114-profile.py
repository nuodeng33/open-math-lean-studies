"""A sharp scalar guarantee for the balanced two-slot construction. Standard library only."""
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
def read(n):
 a=seq[n]
 z=ax(scale(n,mul(seq[n-1],jzero)),comb(n,2),mul(seq[n-2],Q))
 cols=[scale(n,mul(seq[n-1],q))for q in QU]
 A=inner(a,a)
 C=sumof(scale(2,inner(a,z)),*[scale(F(9,16),inner(m,m))for m in cols])
 H=scale(F(1,8),sumof(inner(lower(P[0],cols[0]),a),inner(lower(P[0],a),cols[0])))
 CJ=inner(a,scale(2*n,mul(seq[n-1],jzero)))
 CB=inner(a,scale(-2*n,mul(seq[n-2],R)))
 return A,C,H,CJ,CB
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
series=[read(n) for n in range(2,13)]
A,C,H,CJ,CB=[{(i,k):v for i in range(9)
    for k,v in interpolate([row[j].get(i,F(0)) for row in series]).items()} for j in range(5)]
assert all(i%2==0 for i,j in CJ) and all(i%2==0 for i,j in CB)
assert all(j<=i for i,j in A)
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
    h=mul({(0,0):72},mul(A,mul(mul(H,H),Y)))
    positive(shift(h,1,2))
    return d,h
positive(shift(A,1,2))
positive(shift(H,1,2))
lo=F(459,1000)
vertices=[]
odd={(i,j):v for (i,j),v in C.items()if i%2}
for active in (False,True):
  for extreme in (0,1):
    if not active:
        Cost={(0,1):10+2*extreme,(0,0):-1}
        Cr=add(C,CB,extreme)
    else:
        Cost={(0,2):10+2*extreme,(0,0):-1}
        Cr=add(odd,mul({(0,1):1},add(CJ,CB,extreme)))
    d,h=scalar(Cr,Cost)
    delta=shift(add({k:v*lo**2 for k,v in h.items()},d,-1),1,2)
    if not active:
        lower={(i,j):v for (i,j),v in delta.items() if j!=i+3}
        positive(lower)
        vertices.append((high(d),high(h)))
    else:
        positive(delta)
    print('PASS vertex bounds',active,extreme)
(d,h),(d1,h1)=vertices
assert d==d1
assert min(add(h1,h,-1).values())>0
upper=F(459068001411,10**12)
lower=F(459068001410,10**12)
c=F(16734852,10**8)
assert VAL(d,1,c)>lower**2*VAL(h,1,c)>lo**2*VAL(h,1,c)
g=add({k:v*upper**2 for k,v in h.items()},d,-1)
assert max(i for i,j in g)==30
def quad(p):
    assert set(p)=={(i,0)for i in range(31)}
    assert all(p[i,0]>0 for i in range(2,31))
    assert p[0,0]>0 and 4*p[0,0]*p[2,0]>p[1,0]**2
quad(shift(g,0,c))
quad(shift({(30-i,j):v*c**i for (i,j),v in g.items()},0,1))
print("PASS lower and upper bound for the limiting scalar supremum",lower,upper)
