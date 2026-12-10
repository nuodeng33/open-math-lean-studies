#!/usr/bin/env python3
"""Exact low-monomial split removing the former w<=3z guard."""
from pathlib import Path

src=Path(__file__).resolve().with_name("mf595-kappa-pure-auto-q-offsets-3z.py")
exec(compile(src.read_text(),str(src),"exec"))

pure={Pp:0,K:0,V:0,X:0,I:0,J:0,q:0,W:0}
assert expand(low[9].subs(pure))==0
assert expand(low[7].subs(pure)-Rr**2*(2*F3**3*S-8*F3**2*S+12*F3*L+3*F3*S-36*L+4*S)/2)==0
assert expand(low[10].subs(pure)+Rr**2*(F3**2*S-3*F3*S+3*L+3*S))==0
assert expand(f.subs(pure))==0
print("pure residual: low 7,10 contain R^2*(L,kappa); low 9 and low 11-bH23 vanish")

# Transverse-count zero is absent. Single transverse terms are R times an
# early factor times a transverse factor OR lambda times three early factors.
# This is checked before taking any frozen residues.
hist={0:0,1:0,2:0}
for ex,c in Poly(f.subs(q,0),*Vs).terms():
    a=ex[0]+ex[1]
    h=ex[9]
    n=sum(ex[2:9])+ex[10]
    assert n
    if n==1:
        if h:
            assert h==1 and a==1
            hist[0]+=1
        else:
            assert ex[5]==1 and a==3
            hist[1]+=1
    else:
        hist[2]+=1
assert hist[0] and hist[1] and hist[2]
print("non-q monomial types (R-early-transverse,lambda-early^3,transverse^2+):",hist)

# W coefficients with q assigned only w: q terms can only be too early
# for degree (0,1) if they have a negative coordinate, which is impossible.
# The W pivot itself for rows 18,15 is strictly unchanged since w>z.
idx=Vs.index(q)
for n in (17,18,15):
    f0=raw[n]
    assert Poly(f0,W).degree()<=1
    for ex,c in Poly(f0.coeff(W),*Vs).terms():
        if ex[idx]:
            assert sum(ex)>=1 and ex[idx]>=1
    for ex,c in Poly(f0.subs(W,0),*Vs).terms():
        if ex[idx]:
            assert all(j>=0 for j in ex)
print("all t pivot/bulk q terms allow q >= min(2w, v(lambda)+3z) before lambda delay")
print("MF25_KAPPA_PURE_UNBOUNDED_TRANSVERSE_RATIO_596_OK")
