from pickle import load
from sympy import symbols,Poly,CRootOf, QQ
from itertools import combinations
z,t=symbols('z t')
C=3*z**3-6*z**2+9*z-4
a=CRootOf(C,0)
K=QQ.algebraic_field(a)
D=load(open('/tmp/mf25-other-Jq-cubic-envelope.pkl','rb'))
P={}
for n,(ex,F,L)in D.items():
 H=Poly.from_dict({(j,):K([QQ(str(F.get((i,s,j,0,0),0))) for i in (2,1,0)])for s,j,u,v in L if not (u or v)},t,domain=K)
 # highest direction X=0 is represented by the highest-degree coefficient of P(t=Y/X).
 print(n,'degree',H.degree(),'projective target',max(s+j for s,j,u,v in L),flush=True)
 P[n]=H
H=P['19'].gcd(P['18']).gcd(P['15'])
print('common high projective tangent',H.as_expr(),flush=True)
for n in ('W','P','Q','s0','guard','qpivot'):
 print(n,'gcd tangent',H.gcd(P[n]).as_expr(),flush=True)
