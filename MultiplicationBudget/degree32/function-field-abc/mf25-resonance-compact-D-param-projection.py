"""Integral compact D loss with W a unit: solve determinant J and s0 q pivots."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
names,W,D,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,_,rows,s1,s0,t1,t0=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
V=fmpq_mpoly_ctx.get(('b','r','J0','q'))
rd=lambda P:V.from_dict({e[:3]+(e[4],):a for e,a in P.items()})
W,D,S0=map(rd,(W,D,s0))
def sat(P,G):
 while P and (x:=P.gcd(G)).total_degree()>0:P=P//x
 return P
D=sat(D,W)
def c(P,j,v):return V.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in P.to_dict().items() if e[j]==v})
def elim(f,j,a,b):
 d=f.degrees()[j]
 return sum((c(f,j,k)*(-b)**k*a**(d-k) for k in range(d+1)),V.constant(0))
assert D.degrees()[2]==1
d1,d0=c(D,2,1),c(D,2,0)
fac=lambda p:[(s.degrees(),m,str(s) if s.total_degree()<9 else '') for s,m in p.factor()[1]]
print('D J slope/intercept gcd',fac(d0.gcd(d1)),flush=True)
S=sat(elim(S0,2,d1,d0),W*d1);print('S0 after J recovery',S.degrees(),flush=True)
q1,q0=c(S,3,1),c(S,3,0); assert q1
print('S0 q coefficients common factors',fac(q1.gcd(q0)),flush=True)
G=W*d1*q1
H={}
for k in (19,18,15):
 x=sat(elim(rd(rows[k]),2,d1,d0),W*d1)
 y=sat(elim(x,3,q1,q0),G)
 H[k]=y
 print('D compact directional high row',k,y.degrees(),len(y.to_dict()),flush=True)
C=H[19].gcd(H[18]).gcd(H[15])
print('D compact common curve factor degrees',fac(C),flush=True)
dump((D.to_dict(),d1.to_dict(),d0.to_dict(),q1.to_dict(),q0.to_dict(),G.to_dict(),{k:f.to_dict()for k,f in H.items()},C.to_dict()),open('/tmp/mf25-resonance-compact-D-param-projection.pkl','wb'))
