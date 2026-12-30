"""Independent direct contractions, with no change to y-coordinate letters in final masks."""
from pathlib import Path
if not __debug__:raise RuntimeError("optimization disabled")
exec((next(p for q in Path(__file__).resolve().parents for p in (q,q/'穿越与霍奇类') if (p/'nine_input.py').is_file() and (p/'eight-mixed.py').is_file())/'eight-mixed.py').read_text(encoding='utf8').split('for h in [0,1,2]')[0],globals())
from fractions import Fraction as F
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
Nn=[];Z0={}
for a,X in enumerate(QU):
 Xd={k:(-1)**(k.bit_count()//2+1)*v for k,v in X.items()}
 Xs=ax(X,1,Xd)
 Nn.append(scale(n//2,mul(p1,Xs)))
 # all same-side direct unordered pairs plus reverse unordered pairs and all opposite pairs
 h=n//2
 H=sumof(scale(comb(h,2),mul(X,X)),scale(comb(h,2),mul(Xd,Xd)),scale(h*h,mul(X,Xd)))
 Z0=ax(Z0,F(9*e[a],64),H)
Zn=mul(p2,Z0)
def co(U,V):return compress(U,V)
Z=compress(Bn,Bn)
C=sumof(co(Bn,Zn),co(Zn,Bn))
for i,M in enumerate(Nn):C=ax(C,F(9*e[i],64),co(M,M))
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
 assert a*h>0
 k=(deriv(C)*a-z*deriv(A))/(a*a*16)
 assert k<0
 nu=F(3,2)+4*b*b
 s=3*n-1+nu-z/a
 rho2=4*nu*xx*k*k*F(32,9)*(a/h/s)**2
 print("transition", float(rho2)**0.5,"cost bound",float(s),"nu",nu)
 assert F(4,21)<F(436436,10**6)**2<rho2
test(F(171897,10**12),1144)

# repeated WIT checks directly via 2x2 determinant lemma at +/- i
from itertools import product
class Gauss:
 def __init__(self,x,y=0):
    if isinstance(x,Gauss):self.real,self.imag=x.real,x.imag
    else:self.real,self.imag=x,y
 def __add__(a,b):
    b=Gauss(b)
    return Gauss(a.real+b.real,a.imag+b.imag)
 __radd__=__add__
 def __mul__(a,b):
    b=Gauss(b)
    return Gauss(a.real*b.real-a.imag*b.imag,a.real*b.imag+a.imag*b.real)
 __rmul__=__mul__
 def __sub__(a,b):return a+(-1)*b
 def __abs__(a):return a.real*a.real+a.imag*a.imag
 def conjugate(a):return Gauss(a.real,-a.imag)
alltags=list(product([1,-1],[0,1],[4,-2]))
def AT(tag):
    s,i,q=tag
    v=[1,-s];p=[int(s==1),int(s==-1)]
    return [[s*((1-3*i)*v[a]*v[b]+q*p[a]*p[b])for b in (0,1)]for a in (0,1)]
def det(M):return M[0][0]*M[1][1]-M[0][1]*M[1][0]
def lin(A,B,w):return [[x+w*y for x,y in zip(r,s)]for r,s in zip(A,B)]
for S,T in product(alltags,repeat=2):
  Am,Bm=AT(S),AT(T)
  G=lin(Am,Bm,Gauss(0,1))
  assert abs(det(G))>=1
  if S[1]:
    # by the rank-one determinant identity, the following imaginary part is integral
    s=S[0]
    z=[[1,-s],[-s,1]]
    num=(det(lin(G,z,1))*det(G).conjugate()).imag
    assert abs(num)>=1
  assert all(abs(x)<2**20 for row in G for x in row)
print("PASS 64 small determinants and 32 strictly signed imaginary responses")
