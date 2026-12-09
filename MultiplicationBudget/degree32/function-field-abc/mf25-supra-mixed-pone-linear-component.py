"""Return to q equations on the exact b-linear common component."""
from pickle import load
from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy import QQ
w='/tmp/mf25-supra-mixed-pone-finite-project.pkl'
guard,rows,H,K=load(open(w,'rb'))
L,r=field('r',QQ)
b=(3*r**2-4*r+1)/(2*r-3)
Q,q=ring('q',L)
def cv(D):
 F={}
 for (i,j,k,u,v),x in D.items():
  assert not (u or v)
  x=QQ(int(x.numerator),int(x.denominator))
  F[(int(k),)]=F.get((int(k),),L.zero)+L(x)*b**int(i)*r**int(j)
 return Q.from_dict({j:c for j,c in F.items() if c})
Z=[cv(v) for v in rows.values()]
G=Z[0].gcd(Z[1]).gcd(Z[2])
print('exact q gcd on b-linear component',G,flush=True)
print('intersection with E23 free direction norm',G.gcd(cv(H)),flush=True)
print('gcd degrees', [z.degree() for z in Z],G.degree(),flush=True)
