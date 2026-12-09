from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,W,D,O=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);g=K.gens();b,r,J,s,q,t,tau=g
C=4*r**3-3*r**2+2*r-1;B=(-3*r*r+6*r-1)/4
I={n:K.from_dict(P).compose(B,*g[1:])%C for n,P in O.items()}
G=(K.from_dict(W)*K.from_dict(D)).compose(B,*g[1:])%C
def c(P,n,i):
 j=ns.index(n);return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in P.to_dict().items()if e[j]==i})
def red(F):return F%C
def rep(P,n,L,M):
 if not P:return P
 j=ns.index(n);d=P.degrees()[j]
 return red(sum((c(P,n,i)*(-M)**i*L**(d-i)for i in range(d+1)),K.constant(0)))
def res(A,B,n):return red(A.resultant(B,n))
for n,F in I.items():print(n,F.degrees()if F else None,len(F.to_dict()),flush=True)
print('guard',G,flush=True)
a,b0=c(I[17],'J0',1),c(I[17],'J0',0)
print('J inversion t17',a,b0,flush=True)
if a:
 P={n:rep(F,'J0',a,b0)for n,F in I.items()}
 GG=red(a*rep(G,'J0',a,b0));print('guard after J',GG,flush=True)
 R=red(c(P[23],'s',0)*c(P[19],'s',1)-c(P[23],'s',1)*c(P[19],'s',0))
 print('s determinant degrees',R.degrees()if R else None,'terms',len(R.to_dict()),flush=True)
 dump((ns,I[17].to_dict(),{n:F.to_dict()for n,F in P.items()},GG.to_dict(),R.to_dict()),open('/tmp/mf25-generic-t17-J-loss-remaining.pkl','wb'))
from sympy import QQ, Poly, symbols, CRootOf
rr,qq=symbols('r q');Kq=QQ.algebraic_field(CRootOf(4*rr**3-3*rr**2+2*rr-1,rr,0))
def ev(P):
 d={}
 for e,w in P.to_dict().items():
  assert not any(e[i] for i in (0,2,3,5,6))
  d.setdefault(e[4],{})[e[1]]=QQ(str(w))
 return Poly.from_dict({(i,):Kq([F.get(j,QQ(0)) for j in (2,1,0)])for i,F in d.items()},qq,domain=Kq)
Z=ev(a).gcd(ev(b0)).monic()
print('lost J inversion gcd',Z.as_expr(),flush=True)
assert Z.degree()==0
V=[c(c(P['freeze'],'tau',0),'s',0)]+[c(P[n],'s',i)for n in (19,23,18)for i in (0,1)]
Z=ev(R)
for P0 in V:
 Z=Z.gcd(ev(P0))
print('odd q gcd degree',Z.degree(),'guard remainder zero',ev(GG).rem(Z).is_zero,flush=True)
assert Z.degree()==0 or ev(GG).rem(Z).is_zero
