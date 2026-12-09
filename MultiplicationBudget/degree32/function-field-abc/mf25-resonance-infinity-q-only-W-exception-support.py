from pickle import load,dump
from flint import fmpq_mpoly_ctx,fmpq_poly,ctx
ctx.threads=1
C0,a0,b0,I,V=load(open('/tmp/mf25-resonance-infinity-q-only-W-quadratic.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','y'))
def rd(P):return K.from_dict({e[:2]+(0,):v for e,v in P.items()})
C,a=map(rd,(C0,a0))
def q(P):
 D={}
 for i,k in ((0,0),(1,1),(3,2)):
  for e,v in P[i].items():D[e[:2]+(k,)]=v if i==1 else v/2
 return K.from_dict(D)
A,B=map(q,V[:2]);Delta=A.resultant(B,'y')%C
L=rd(V[0][3]);L2=rd(V[1][3])
assert Delta and L
z=fmpq_poly([0,1]);r=(1-z*z)/3
bn=z**5-11*z**4+10*z**3-26*z*z+4*z-2
bd=18*(z*z-z+4)
def ev(P):
 d=P.degrees()[0]
 x=[bn**i*bd**(d-i) for i in range(d+1)]
 y=[r**i for i in range(P.degrees()[1]+1)]
 return sum((v*x[i]*y[j] for (i,j,k),v in P.to_dict().items()),fmpq_poly())
assert not ev(C)
S={}
for nam,F in [('Wb',C.derivative(0)),('Jden',a),('H19-J2',L),('H18-J2',L2),('binary resultant',Delta)]:
 P=ev(F)
 assert P
 fac=P.numer().factor()[1]
 print(nam,'raw degree',P.degree(),'factors',[(f.degree(),m,str(f) if f.degree()<8 else '') for f,m in fac],flush=True)
 S[nam]=[(list(f),m)for f,m in fac]
dump(S,open('/tmp/mf25-resonance-infinity-q-only-W-exception-support.pkl','wb'))

from functools import reduce
V0,_,_=load(open('/tmp/mf25-resonance-infinity-q-only-centers.pkl','rb'))
B=V0[0]
Coeff=[ev(K.from_dict({e[:2]+(0,):v for e,v in B.items() if e[2]==k})) for k in (2,1,0)]
# The whole (normalized) q-leading quadratic must not be replaced
# by its double root at a center where the quadratic coefficient fails.
for f,m in S['Jden']:
 R=fmpq_poly(f)
 print('J pivot loss z-degree',R.degree(),'s0 coefficient zeros',[not W%R for W in Coeff],flush=True)
Q1,Q2=ev(L),ev(L2)
print('common pure-J support degrees',[(f.degree(),m) for f,m in Q1.gcd(Q2).numer().factor()[1]],flush=True)
