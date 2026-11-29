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

## The projected prefix guard

For every monic centered degree-32 polynomial, `guarded_product20_iff`
identifies two existential statements. On the wire side there are 35 real
weights whose output is the target and whose normalized octic and
degree-twelve registers satisfy Δ ≠ 0. On the effective side there are 17
real prefix coordinates satisfying Δ ≠ 0 and zero fourteen-pivot remainder.
The backward construction produces weights in the original product20 wire
and preserves both registers. A target with more than one representation
can have different guard values at those representations.

The theorem `closure_guardedBOutputs` identifies the coefficient-space
closure of this guarded model with the closure of **all monic centered B
outputs**. In a singular representation, shift the two quartic coefficients
`s,t` by the same real number while keeping the readout fixed. The output
varies continuously and the prefix guard is a quadratic with leading
coefficient 2, so guarded outputs approximate the given target.

## The regular B chart and six equations

For a monic centered target of degree 32, `regular_product20_iff_six`
proves that the following conditions are equivalent.

1. Some assignment of the original 35 real product20 weights produces the
   target and has `a·Δ·lambda·t6 ≠ 0`.
2. Some six real values `c6,c5,c4,c2,d8,d4` pass the inverse guards and
   give zero remainder in degrees `10,9,7,6,5,3`.

The theorem `regular_effective_iff_six` gives the same equivalence starting
from the 17 effective coordinates. `recovers_witness` proves the inverse
returns the original regular witness at its six given coordinates.
`middle_rows` verifies rows 18, 17 and 15 directly on the polynomial pivot
remainder. `constant_rows` verifies the degree-11 slope `a·Δ` and proves
all higher rows stay fixed during this final solve.

The simultaneous guard is a polynomial on the original affine plane
`z34=1, z0+z1=0` of centered raw weights. Lean proves its restriction to
that plane is nonzero. The proof constructs actual raw weights for a source
with all four factors equal to one (`a=Δ=lambda=t6=1`).
`closure_regularSources` proves its nonvanishing locus is dense in that
plane, and `closure_sixBOutputs` proves that its outputs have the same
Euclidean coefficient closure as all centered B outputs. The pointwise
equivalences require a regular witness in the target fibre. A fibre with
only singular witnesses is covered by the closure theorem.

## When approximation gives an exact real circuit

Write a centered monic target as `x^32 + y30*x^30 + ... + y0`.
`generic_exact_B` proves that there is a nonzero polynomial `h(y0,...,y30)`
such that, whenever `h(y) ≠ 0`, the target is a limit of centered monic B
outputs exactly when its six equations admit a real solution satisfying
the inverse's nonzero conditions. The same `h` works for every target.
The six real coordinates of a solution may depend on the target.
In particular, at such a target the solution supplies an exact B circuit.

The proof includes the 17 prefix coordinates and 14 readout coefficients
in a single polynomial map. Each source coordinate satisfies a polynomial
relation over the target coefficients. Outside the zeros of the chosen
leading coefficients, Cauchy bounds keep preimages of a convergent target
sequence bounded. A further polynomial relation ensures that a limit of
regular witnesses still passes the guards there.

`centered_B_dense_iff_principal_six` consequently characterizes density of
B by exact regular solvability at every target outside the zero set of
some nonzero polynomial. The proof supplies an existence theorem for `h`.
An explicit choice of its coefficients and real solvability throughout that
principal open would require further work. [Lean proofs](../../../MatrixFormal/MatrixCertificates/Degree32BGeneric.lean)

## Verification

- [Lean](../../../MatrixFormal/MatrixCertificates/Degree32BLinear.lean)
  proves that every monic centered output of the actual 35-weight product20
  wire gives the displayed prefix coordinates and a zero fourteen-pivot
  remainder, including at singular coordinates. Conversely, a zero remainder
  and nonzero prefix delta construct a six-product program starting from 1
  and X. Lean verifies all seventeen rows, the four intermediate affine identities,
  the six-coordinate inverse, and the density statement for raw weights.
- [Polynomial identity checks](verify_symbolic.py) independently verify
  the affine coefficient identities over rational polynomial rings using
  python-flint 0.9.0.
- [Rational tests](test_recover.py) reconstruct twelve seeded programs
  through both inverses, perturb every remaining residual, and exercise all
  four singular guards. These tests require only the standard library.
- Run `python test_recover.py` and `python verify_symbolic.py` here. From
  MatrixFormal, run `lake --no-cache build MatrixCertificates.Degree32BGeneric MatrixFormal`.

The density of the degree-32 image and the existence of a real root of the
six residuals for arbitrary targets remain open.
