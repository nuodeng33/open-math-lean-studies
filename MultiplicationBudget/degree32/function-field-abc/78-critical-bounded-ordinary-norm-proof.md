# 78. Critical bounded ordinary chart: exact exclusion

Scope: p1, 3β=5α, bounded q,t, R10=0 and ordinary low inverse and odd17
slope both units. Here take the F and q23 pivots to be units; their zero
loci were handled separately in 77. The projected constraints, after
solving both linear pivots, are A,V18,V15 in Q[b,r] with bidegrees
(25,54),(44,93),(53,112). Write N18=Res_b(A,V18), N15=Res_b(A,V15).
The residual ordinary chart is empty. This does not address the low
matrix singular or odd17 slope zero charts.

## 1. Degree-preserving reduction of both norms

The Newton polygon at infinity of A has b-root growth 3/2 (20 branches),
2 (2), 5/2 (2), 4 (1). Including the leading b coefficient of A, the
basic valuation bound gives norm r-degree at most 3022 and 3638.
Set r=t^-2, b=t^-5 y for the growth-5/2 branches. The common initial
cluster is monic y^2+1/12 and occurs simply in the normalized A. A
degree-two Hensel lift modulo t^18 is verified by exact division; in
its rank-two quotient, both normalized V multiplication determinants
vanish modulo t^18. This improves both r-degree bounds by 9.
Direct modular b-resultants at 65537, without saturating any r factor,
have degrees 3013,3629, so the exact degree bounds are attained and
reduction preserves the degrees. Their modular gcd has degree 2322.
Therefore the rational gcd has degree at most 2322.

## 2. Lower orders and exact exhaustion

At the small r factors of degrees 1,3,6 from 76, shift b by the exact
centers in the valuation check, then scale the displacement by that
factor. The A-root clusters have sizes 2,8,8. Verifying their monic
f-adic factors by exact division and computing the normalized V
determinants modulo the needed powers gives the following lower
orders on N18,N15:
  r-degree 1: 12,12;
  r-degree 3: 128,136;
  r-degree 6: 134,136.
All other branches have nonnegative contribution here (the A leading
coefficient is a unit). The b-fibers contain the respective centers
with common b-multiplicities at least 2,8,8 by the exact shift table,
and the specialized guard vanishes at each center.

At degree 115 use the certified unique linear b-fiber of the exact
F-pivot zero pair, with the original base guard a unit there. The
F-clearing factors in odd23,19,15 are units there. Thus both q
coefficients in each of these rows vanish at the point. Projected
A is a determinant of two such rows and vanishes to order at least 2.
V18 vanishes to order at least 3 because its cubic is homogenized in
the two odd23 coefficients. V15 before saturation has order at
least 5, and the only factor removed is one odd23 q slope. Its
b-derivative is nonzero by good reduction, so V15 has order at
least 4. The local intersection multiplicity bound (product of
orders) gives at least 6 in both norms. This point is excluded by
the odd23 slope, and supplies b-multiplicity at least 2.

At degree 144 use the exact unique linear b-fiber of the odd23
coefficient pair on the F-unit chart. A has order at least 1,
V18 at least 3, and V15 at least 3 after subtracting one for the
smooth slope. These give at least 3 in both norms. The point lies
on the odd23 slope guard and supplies b-multiplicity at least 1.

The five distinct irreducible r-polynomials therefore account for
12+3*128+6*134+115*6+144*3=2322 in the exact gcd. There is no room
for any other r-support. At every residue field the leading b
coefficient of A remains a unit in every modular component.
The common b-gcd degrees in those components are respectively
2,8,8,2,1; the exact known guarded powers already account for all of
them by rank upper bounds and the above lower multiplicities. Thus
no point lies off the guard in any of the five fibers.

This is a characteristic-zero certificate using exact Hensel
divisibility and degree-preserving rank bounds, not an inference of
emptiness from finite-field point counts. All counts are independent.
