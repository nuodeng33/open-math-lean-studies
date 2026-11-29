# A six-product cube at x³² + x³¹

Every real polynomial of degree at most 32 whose coefficients each differ by at most `2^-38` from those of `x^32 + x^31` has an exact evaluation with six nonscalar products. The bound includes all 33 coordinates in the real coefficient space, from the constant term through the leading coefficient. Every polynomial in this cube has degree 32 because its leading coefficient is within `2^-38` of one. [Lean theorem](../../../MatrixFormal/MatrixCertificates/Degree31BoundaryCube.lean)

For any fixed polynomial \(q\) of degree exactly 31 with leading coefficient
\(a\), take \(h=a/s\). The coefficients of
\((q(hX)+s(hX)^{32})/(a h^{31})\) tend to those of \(X^{32}+X^{31}\)
as \(s\) tends to zero through nonzero values of either sign. Inverting
the scalings gives an exact program for \(q+sX^{32}\) for all sufficiently
small such \(s\). The polynomial \(q\) itself has exact minimum cost seven.
[Degree-31 exact cost and ambient closure](../../../MatrixFormal/MatrixCertificates/MultiplicationDegree31Border.lean)

## Replay

From the repository root, run the standard-library verifier with Python 3.8 or later.

```sh
python -IB MultiplicationBudget/degree32/degree31_boundary/verify.py
```

The [certificate](certificate.json) stores 35 raw weights for the `product20` circuit. Weights 1 and 20 are fixed, with zero-based indexing. The other 33 weights vary independently in a closed source cube of radius `2^-23`. All weights, target coefficients, preconditioner entries and radii are integer numerators over `S = 2^80`. Each preconditioner row corresponds to one active weight in ascending index order. The columns follow ascending monomial degree.

For a target coefficient vector `y`, the verifier checks that `z ↦ z − B(F(z) − y)` contracts the source cube into itself. Here `F` is the raw coefficient map and `B` is the stored preconditioner. The contraction factor is at most `564658619451106653598995 / S < 1/2`. The maximum distance from the source center after one step is at most `114875362513244308 / S`, below the source radius `144115188075855872 / S`. The integer matrix `S B` has rank 33 modulo 101, so its real fixed-point equation gives `F(z) = y`. [Shared verifier](../product20_cube.py) · [Lean tables](../../../MatrixFormal/MatrixCertificates/Degree31BoundaryData.lean)
