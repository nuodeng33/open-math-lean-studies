#!/usr/bin/env python3
"""Exact Q22 projection certificate and arithmetic diagnostics."""
from pathlib import Path
src=Path(__file__).resolve().with_name('mf579-simultaneous-quad-branch-membership.py')
s=src.read_text()
exec(compile(s[:s.index('\nCO=')],str(src),"exec"))

raw=(Path(__file__).resolve().with_name("mf607-simultaneous-Q22.txt")).read_text()
Q22=Poly(sympify(raw),Pp,S0,domain=QQ).monic()
assert (Q22.degree(Pp),Q22.degree(S0),Q22.total_degree())==(22,16,22)
assert Q22.coeff_monomial(Pp**22)==1
den=Q.coeff(K)
num=-Q.subs(K,0)
assert expand(den+2*(3*L+6*Pp+3*S0+1))==0
out=[]
for i,j in ((0,1),(0,2),(1,2)):
    f=H[i].coeff(W)*H[j].subs(W,0)-H[j].coeff(W)*H[i].subs(W,0)
    f=together(f.subs(K,num/den)).as_numer_denom()[0]
    out.append(Poly(f,L,Pp,S0,domain=QQ).primitive()[1].as_expr())
R0=Poly(resultant(out[0],out[1],L),Pp,S0,domain=QQ).monic()
assert R0==Poly(S0*quad**11,Pp,S0,domain=QQ).monic()*Q22
print("exact original high projection: S*quad^11*Q22 (up to constant)",flush=True)

f=Q22.as_expr().subs(S0,1)
f=Poly(f,Pp,domain=QQ).clear_denoms()[1].primitive()[1]
for p,ds in [(7,[3,4,6,9]),(13,[1,2,3,3,13]),(29,[22])]:
    g=Poly(f,Pp,modulus=p)
    assert g.degree()==22 and g.gcd(g.diff()).degree()==0
    a0,factors=g.factor_list()
    assert Poly(a0,Pp,modulus=p)*prod(b**e for b,e in factors)==g
    assert sorted(b.degree() for b,e in factors if e==1)==ds
    print("S=1 Frobenius",p,ds,flush=True)

x,y,Rat=symbols('x y Rat')
inf={(i,22-i-j):c for (i,j),c in Q22.terms()}
vertices=[(16,0),(4,4),(0,6)]
for a,b,k,degree,p,ends in [(1,3,16,4,11,((4,4),(16,0))), (1,2,12,2,13,((0,6),(4,4)))]:
    assert min(a*i+b*j for i,j in inf)==k
    ts=[(i,j,c) for (i,j),c in inf.items() if a*i+b*j==k]
    imin=min(i for i,j,c in ts)
    xs=sorted((i,j) for i,j,c in ts)
    assert (xs[0],xs[-1])==ends
    assert all((i-imin)%b==0 for i,j,c in ts)
    g=Poly(sum(c*Rat**((i-imin)//b) for i,j,c in ts),Rat,domain=QQ)
    assert g.degree()==degree
    gi=g.clear_denoms()[1].primitive()[1]
    red=Poly(gi,Rat,modulus=p)
    assert red.degree()==degree and red.is_irreducible
    print('infinity edge',a,b,'leading polynomial',g.clear_denoms()[1].primitive()[1].as_expr(),flush=True)
T=Poly(sum(c*Rat**j for (i,j),c in Q22.terms() if i+j==22),Rat,domain=QQ)
red=Poly(T.clear_denoms()[1].primitive()[1],Rat,modulus=29)
assert red.degree()==6 and red.is_irreducible
print("nonzero-P infinity polynomial",T.clear_denoms()[1].primitive()[1].as_expr(),flush=True)
print("MF25_SIMULTANEOUS_Q22_PROJECTION_AND_INFINITY_607_OK")
prim=Q22.clear_denoms()[1].primitive()[1]
for s,p in [(1,29),(-1,23),(2,139),(-2,41),(3,79)]:
    assert int(prim.coeff_monomial(Pp**22))%p!=0
    red=Poly(prim.as_expr().subs(S0,s),Pp,modulus=p)
    assert red.degree()==22 and red.is_irreducible
    print("whole rational residue class S =",s,"mod",p,"has even field degree 22",flush=True)
