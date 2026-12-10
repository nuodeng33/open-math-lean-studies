from pathlib import Path
import sys
from sympy import *
s=Path(__file__).with_name('mf506-early-both-weights.py').read_text()
exec(s[:s.index("Q,Q3,T=(1,0)")])
g=table('gt')
x=symbols('x')
D=Poly(x**12+x**4+b,x)
O=Poly(6*b*x**9+x**5,x)
E=Poly(a*x**10+l*x**6+i*x**2,x)
T0=Poly(-12*a*b*x**7+v*x**3,x)
Q0,R0=divmod(Poly(x**32,x),D)
Qe,Re=divmod(-E*Q0,D);Qo,Ro=divmod(-O*Q0,D)
Reo=(-O*Qe-E*Qo-T0*Q0).rem(D)
L=[expand(Re.nth(6)+2*a*R0.nth(8)),Reo.nth(11),Reo.nth(7),expand(Reo.nth(3)-60*a*b*R0.nth(8))]
S={p:0,h:6*b,k:1,r:1}
M=[expand(sum(f*q**j*t**u for (m,(j,u)),f in g.items() if m==n).subs(S)) for n in [17,18,23,19,15]]
print('509 strict mixed bounded high',M,flush=True)
print('509 strict mixed low',L,flush=True)
t0=solve(M[0],t)[0]

Eq=[expand(z.subs(t,t0)) for z in M[1:]+L]
for w in (a,l,i):
 R=groebner([z.subs(w,1) for z in Eq],q,a,l,i,v,b,domain=QQ,order='grevlex')
 assert list(R)==[1]
 print('510 saturating',w,'basis len',len(R),'details',list(R) if len(R)<6 else 'nontrivial',flush=True)
