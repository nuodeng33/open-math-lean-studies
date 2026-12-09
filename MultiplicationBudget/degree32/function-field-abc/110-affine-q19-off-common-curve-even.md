# 110. Affine q19/J projection loss off its common curve

Keep the bounded active p=1 affine guards W,D,t17,q23 and the
quadratic leading coefficient of the frozen J0 equation as units,
with s=f=0. The q19-derived linear remainder uJ0+v can vanish
without solving J0 only if u=v=0. Their exact gcd C has bidegree
(12,24). This page treats only C≠0.

The b-resultant after dividing u,v by C gives odd possible r
degrees 1,3,19,55,61,103; the other degrees are even directly.
Exact CRT and degree-preserving modular upper bounds reconstruct
the corresponding joint b-gcds. The r1,r3,r19,r55 gcds are
completely on W C=0, as checked by exact divisibility.

The r61 b-gcd is quadratic and has a repeated root: it is
the same degree-61 field and the same b coordinate as the
previous q23 certificate. Exact factor substitution, not the
failed modular irreducibility scout, verifies the repeated
root (and checks the completed low determinant vanishes
identically in J0 there). This excludes that whole support.

At r103 b is uniquely reconstructed in Q[r]/(r103). Taking exact
coefficients, the frozen row remains quadratic in J0 and the
guard product G has degree four. Exact pseudodivision gives
zero remainder of G by the frozen quadratic. Thus any possible
J0 is guard-zero, regardless of splitting or further high
equations. The modular scout merely suggested the factor;
the division is exact.

Consequently no odd original residue survives off C. The
common curve C=0 and the source boundary are not settled.
