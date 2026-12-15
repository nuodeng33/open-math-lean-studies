"""U61. Exact coefficient verification for the two closed unit 4-cubes.
Run python3 -I check_U61.py (SymPy). No floating-point evaluation."""
import sympy as s
from math import comb
from collections import defaultdict
t,n,y,r,beta=s.symbols('t n y r beta')
U=1+t+t*t; J=(1+t)*U*U
d=1-y/16
T=1-y/4;L=1-2*y/15
a3=J+(t+2*t*t)*(1+t)*U
a2=J+t*U**2
a3d=t**3*(5+3*t+t*t)
A=a3-y*beta
B=(4-y)*J-A
C0=A+d*J+n*r*(B+d*J)
C1=2*d*J*(1+n)+(A-B)*(1-n)
C2=(B-d*J)*r+(A-d*J)*n
P=T*C0*(1+n*t)*(r+n)+L*U*C1*(1+n)*(r+n*t*t)-U**2*(1+n)**2*C2
z=s.symbols('z')
def blossom(P):
 U=P.terms()
 for j,D in enumerate(P.degree_list()):
  V=defaultdict(int)
  for I,x in U:
   for p in range(D-I[j]+1):
    V[I[:j]+(I[j]+p,)+I[j+1:]]+=int(x)*comb(D-I[j],p)
  U=list(V.items())
 return dict(U)
from itertools import product
for beta1,hi in ((a3d,55741616),(a3-a2,57362096)):
    Q=s.Poly((960*P).subs({beta:beta1,r:t**3+z*(t*t-t**3)}),t,n,y,z,domain=s.ZZ)
    assert Q.degree_list()==(12,3,2,2)
    co=blossom(Q)
    vals=[co.get(i,0) for i in product(*[range(a+1) for a in Q.degree_list()])]
    assert len(vals)==468 and min(vals)==0 and max(vals)==hi
    print(len(vals),sum(x>0 for x in vals),min(vals),max(vals))
