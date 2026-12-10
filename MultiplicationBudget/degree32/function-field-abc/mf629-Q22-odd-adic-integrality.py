#!/usr/bin/env python3
"""Check actual primitive boundary forms at five odd-residue integrality primes."""
from pathlib import Path
from sympy import Poly, symbols, sympify
P,S,T=symbols('PP SS T')
q=Poly(sympify(Path(__file__).resolve().with_name('mf607-simultaneous-Q22.txt').read_text()),P,S,domain='QQ')
q=q.clear_denoms()[1].primitive()[1]
assert (q.degree(P),q.degree(S),q.total_degree())==(22,16,22)
top=Poly(sum(c*T**j for (i,j),c in q.terms() if i+j==22),T)
assert top.degree()==6
ng={(i,22-i-j):int(c) for (i,j),c in q.terms()}
verts=[(16,0),(4,4),(0,6)]
outs=[]
for b,k,ends in ((3,16,((4,4),(16,0))),(2,12,((0,6),(4,4)))):
 assert min(i+b*j for i,j in ng)==k
 terms=[(i,j,c) for (i,j),c in ng.items() if i+b*j==k]
 xys=sorted((i,j) for i,j,c in terms)
 assert (xys[0],xys[-1])==ends
 imin=xys[0][0]
 assert all((i-imin)%b==0 for i,j,c in terms)
 outs.append(Poly(sum(c*T**((i-imin)//b) for i,j,c in terms),T))
for p,expected in [(71,((2,4),(2,2),(2,))), (113,((2,4),(4,),(2,))),
                   (131,((6,),(2,2),(2,))), (167,((6,),(4,),(2,))),
                   (193,((6,),(2,2),(2,)))]:
 assert int(q.coeff_monomial(P**22))%p
 assert all(ng[xy]%p for xy in verts)
 degrees=[]
 for f in [top]+outs:
  z=Poly(f,T,modulus=p)
  assert z.degree()==f.degree() and z.nth(0)!=0
  a,fac=z.factor_list()
  t=Poly(a,T,modulus=p)
  for u,e in fac:t*=u**e
  assert z==t and all(e==1 and u.is_irreducible for u,e in fac)
  degrees.append(tuple(sorted(u.degree() for u,e in fac)))
 assert tuple(degrees)==expected
 print("p",p,"degrees: infinity sextic, quartic, quadratic",degrees,flush=True)
print("MF25_Q22_ODD_ADIC_INTEGRAL_PLANE_629_OK")
