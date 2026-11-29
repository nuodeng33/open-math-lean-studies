# A coefficient cube around a sparse degree-32 polynomial

Every real polynomial of degree at most 32 whose coefficients from degree 0 through 32 differ coordinatewise by at most `2^-26` from those of

```text
x^32 + κ x³,    κ = −788978928213 / 70368744177664
```

has an exact six-product circuit in the B (`product20`) chart. The cube includes perturbations of the leading coefficient, the degree-31 coefficient and the constant term.

## Replaying the certificate

Run the following command from the repository root with Python 3.8 or later. The verifier uses only the standard library.

```sh
python MultiplicationBudget/degree32/cubic/verify.py
```

The [certificate](certificate.json) gives 35 raw weights, 33 active column indices, the target and a square preconditioner. Weights, coefficients, matrix entries and radii are integer numerators with denominator `S = 2^80`. The active columns are in ascending order, with weights 1 and 13 fixed (zero-based indices). Matrix rows are active weights and matrix columns are monomial degrees 0 through 32. The gate and parameter order follow the [raw Lean wire](../../../MatrixFormal/MatrixCertificates/MultiplicationRank32Model.lean).

## Why the cube is covered

Let `F` send the 33 active weights to coefficients and let `B` be the stored preconditioner. For each target `y` in the stated cube the verifier checks the map `z ↦ z − B(F(z) − y)` on the closed source cube of radius `3/524288` around the stored center. It evaluates coefficients and first derivatives by polynomial convolution with outward-rounded integer intervals. The infinity-norm bounds below use exact integer numerators.

| Quantity | Bound |
|---|---:|
| Preconditioned error at the two stored centers | ≤ 2136 / S |
| Contraction factor on the source cube | ≤ 580226194220600339741156 / S |
| Preconditioner norm | = 228908110928064975364982995 / S |
| Maximum distance of an image from the source center | ≤ 6731077574324244995 / S |
| Source radius | = 6917529027641081856 / S |

The image lies inside the source cube and the contraction factor is less than one. The contraction mapping theorem gives a fixed point for every such `y`. The integer matrix `S B` has full rank modulo 101, so the fixed point satisfies `F(z) = y`.

## Both tails of each cubic-coefficient slice

Fix all coefficients of a real degree-32 polynomial except its cubic coefficient, and let `L ≠ 0` be the fixed leading coefficient. Put `ε = 2^-26`. Choose `A ≥ 1` large enough that `|pᵢ/L| ≤ ε A` for every `0 ≤ i < 32` with `i ≠ 3`. Replacing the cubic coefficient by any `b` satisfying `|b| > |κ L| A^29` gives a polynomial computable with at most six products.

Indeed, choose the signed real solution of `t^29 = κ L / b`. Rescaling the polynomial to `t^32 p(x/t)/L` makes its leading coefficient one and its cubic coefficient exactly `κ`. Since `|t| < 1/A`, every other lower coefficient has absolute value at most `ε`. The local certificate applies and the inverse scalings are free. The stated bound may be very large. Whether the three chart families cover a dense set throughout the intervening parameter region remains open.
