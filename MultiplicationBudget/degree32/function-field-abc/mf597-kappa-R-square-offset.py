#!/usr/bin/env python3
"""Exact q-support check for the pure-kappa chart with early R."""
from pathlib import Path

src=Path(__file__).resolve().with_name("mf596-kappa-pure-unbounded-transverse-ratio.py")
exec(compile(src.read_text(),str(src),"exec"))

# Outside t terms, every term with q has a second transverse occurrence
# (possibly q itself). This holds before reducing any early freeze.
for n in (17,18,15):
    terms=0
    for ex,c in Poly(raw[n].subs(W,0),*Vs).terms():
        if ex[idx]:
            assert sum(ex[2:9])>=2,(n,ex,c)
            terms+=1
    assert terms>0
    print(n,"q monomials with a second transverse factor:",terms)
for n in (19,23):
    p=Poly(raw[n],*Vs)
    assert n!=19 or all(sum(ex)>=2 for ex,c in p.terms() if ex[idx])
    assert all(ex[10]==0 for ex,c in p.terms())
print("MF25_PURE_KAPPA_R_SQUARE_OFFSET_597_OK")
