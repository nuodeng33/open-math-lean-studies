# Guarded inverse for the centered degree-32 product20 chart

For a monic centered target `p`, the B model has
`p = C D² + D(CU + V) + R`, where `C,D` are monic centered of degrees
8 and 12, and `U,V,R` belong to `W = span(1,x,x²,x⁴,C)`.
Put `L = W + CW`. The degree-twelve prefix satisfies
`d7 = c3 + c6 d9 + c5 d10 − 2 c6 c5`. On the nonzero
`delta` stratum below, the construction in
[`check_prefix`](../algebra/square_inverse.py) recovers its factors.

At fixed `C,D`, subtract `CD²` and eliminate the fourteen monic pivots in
`W + DL` in descending degree. Their degrees are
`28,24,22,21,20,16,14,13,12,8,4,2,1,0`. Each omitted degree remains an
explicit coefficient constraint. The fourteen weights are unique.

## Recovering seven coordinates

Supply `c6,c5,c4,c2,c1,d8,d4`. Rows 30,29 solve `d10,d9` with slope 2.
Row 27 solves `c3` with slope 3, determining `d7` by the prefix identity.
Rows 26,25,23 solve `d6,d5,d3` with slope 2. Initially set `b=c0`,
`e2=d2`, `e1=d1` and `h=d0` to zero. Write `C*,T` for these preliminary
registers, and let `a` be the weight on the degree-28 pivot `T(C*)²`.
Reducing `T` against `W + C*W` leaves `t6 x⁶ + t5 x⁵ + t3 x³`. Define

```text
lambda = t3 + (d10 − 2 c6)t5 + (d9 − 2 c5)t6
delta  = c3 + 2 d10 d9 − 3 c6 d9 − 3 c5 d10 + 4 c6 c5
```

For the preliminary residual `r` the three rows at 18,17,15 require

```text
r18 = t6 b + a e2
r17 = t5 b + a e1
r15 = (t3 + d10 t5 + d9 t6)b + 2a(c5 e2 + c6 e1).
```

The determinant is `a² lambda`. At the recovered `b,e2,e1`, the degree-11
residual falls by `a delta h` as `h` varies. If `a,lambda,delta` are nonzero,
these equations specify all four coordinates uniquely. At those coordinates,
the remaining seven rows are `19,10,9,7,6,5,3`. Their simultaneous vanishing
is equivalent to membership for this particular choice of the free parameters.
On success `Recovery.output()` reproduces all 33 target coefficients.

At fixed `c6,c5,c4,c2,d8,d4`, increasing `c1` by `z` and refitting the
upper rows decreases row 19 by `t6 z` and preserves `t6`. If `t6 ≠ 0`,
`recover_six` determines `c1` from this row first, leaving six residuals.
Vanishing guards require separate analysis. In particular a chart member with
`a=0` and a seven-coordinate regular point with `t6=0` occur in the tests.

## Verification

- [Lean](../../../MatrixFormal/MatrixCertificates/Degree32BLinear.lean)
  proves that every monic centered output of the actual 35-weight product20
  wire gives the displayed prefix coordinates and a zero fourteen-pivot
  remainder, including at singular coordinates. Conversely, a zero remainder
  and nonzero prefix delta construct a six-product program starting from 1
  and X. The kernel also verifies the complete list of seventeen residual
  rows, the scalar inverse of rows 18,17,15,11, and the exact change in the
  literal pivot remainder when c1 varies. In particular, the exact unique
  solution of row 19 on the t6 guard is the theorem `c1_zero_iff`.
- [Polynomial identity checks](verify_symbolic.py) verify the link from
  the computed coefficient remainders to these affine rows in
  `Q[p0,…,p30,c6,c5,c4,c2,c1,d8,d4,b,e2,e1,h,z]`; this step uses
  python-flint 0.9.0. They also check that arbitrary constructed B outputs
  recover their original upper parameters.
- [Rational tests](test_recover.py) reconstruct twelve seeded programs
  through both inverses, perturb every remaining residual, and exercise all
  four singular guards. These tests require only the standard library.
- Run `python test_recover.py` and `python verify_symbolic.py` here. From
  MatrixFormal, run `lake --no-cache build MatrixCertificates.Degree32BLinear`.

The density of the degree-32 image and the existence of a real root of the
six residuals for arbitrary targets remain open.
