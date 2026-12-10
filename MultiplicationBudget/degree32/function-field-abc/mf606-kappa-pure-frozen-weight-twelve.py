#!/usr/bin/env python3
"""Exact pure frozen support of all needed high equations, with no truncation."""
from pathlib import Path
from sympy import symbols, Poly, factor
p=Path(__file__).resolve().parent
s=(p/'outer-beta3-exact-high-weights.py').read_text()
exec(s[:s.index('for n,expr in H.items():')])
A,D,B=symbols('aa hh bb')
F={j:symbols('F'+str(j)) for j in range(2,13)}
sc={0:1,1:A*D,2:A,3:D}
fs={Y[j]:sc[j%4]*F[j] for j in range(2,13)}
ds={d[i]:{2:A,3:D,12:B}.get(i,0) for i in range(2,13) if i!=5}
weights=[0,0,4,0,4,4,8,4,8,8,12]  # F2,...,F12
for n,ij,lower in [(17,(0,1),12),(18,(1,0),12),(15,(1,1),12),(19,(1,1),8),(23,(1,1),4)]:
    r=Poly(H[n].subs(d[5],D7exact).subs(ds).subs(fs).subs({q:0,t:0}),A,D)
    core=r.coeff_monomial(A**ij[0]*D**ij[1])
    terms=[sum(a*b for a,b in zip(ex,weights)) for ex,c in Poly(core,*F.values()).terms() if c]
    assert terms and min(terms)==lower,(n,terms,core)
    print(n,'pure frozen weight bound',min(terms),'exact polynomial',factor(core),flush=True)
print("MF25_PURE_KAPPA_PURE_FROZEN_WEIGHT_TWELVE_606_OK")
