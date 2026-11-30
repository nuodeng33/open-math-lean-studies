# Six-product real polynomial evaluation

[November 2026 research summary (中文)](../RESULTS.zh-CN.md) · [Stable parity ledger and data check](degree32/parity/README.md)

Start with 1 and x, allow arbitrary real linear combinations, and charge one gate when two available polynomials are multiplied. For the real same-degree formulation of MF-25, the maximum **d(6) is 30 or 32**. Both bounds and the omission of 31 are checked directly from the definitions in [Lean](../MatrixFormal/MatrixCertificates/MultiplicationDichotomy.lean). The existence proof gives exact representations for every real polynomial of degree 30. The particular real degree-30 truncated Taylor polynomial constructed by Jarlebring and Lorentzon is an earlier result.

## The real clause of the published closure conjecture

Jarlebring and Lorentzon's Conjecture 5.2 predicts the value 30 for real
coefficients when the closure is taken over the **full** six-product output
set. Equations (1.2) and (5.1) put the closure before the test of a fixed
target degree. Section 2.2 specifies Zariski closure.
[Published paper](https://epubs.siam.org/doi/10.1137/25M1779036)

In the ambient space of 65 real coefficients, the Euclidean closure of that
output set contains every polynomial of degree at most 31. Its real Zariski
closure contains every polynomial of degree at most 32. Consequently the
predicted maximum of 30 is false under the stated real Zariski convention
and also under the full-output Euclidean convention. These lower bounds
leave the exact unrestricted maxima and the complex-coefficient clause
undetermined. The MF-25 catalog takes the real Euclidean closure of outputs
of the target degree only. Its six-product decision remains open.
[Formal definitions and refutation](../MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean) · [Catalog definition](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/3de4136c98c213ce2ee322256b305e85d37c1d92/matrix-functions-and-stability/MF-25/README.md#problem-statement)

## Degree-32 local and arithmetic certificates

In the centered effective model for the 20 then 32 schedule, two explicit integer parameter vectors give the same polynomial. Lean proves that every sufficiently close centered monic target has two actual six-product circuits with different degree-eight coefficients in the degree-twelve register. A separate exact interval calculation gives at least 314 distinct degree-six coefficients of the degree-eight register throughout a neighborhood of the first benchmark target. This bounds the generic degree of the centered effective map from below. Its parity remains open. [Two-branch Lean proof](../MatrixFormal/MatrixCertificates/Degree32TwoBranches.lean) · [314-branch certificates and verifier](https://github.com/nuodeng33/open-math-lean-studies/releases/download/mf25-degree32-sample-2048/b-314-branches.zip)

Over characteristic zero, three successive coordinate exchanges for the centered effective B map have generic degrees 36, 354, and 2,658. The computations keep the remaining source and target coordinates as independent parameters. Two more exchanges are needed for the full degree. Lean checks the general field-norm identity that preserves multiplicity in an exchange. The accompanying archive gives the pole arguments and exact arithmetic checks for the three degrees. For the ordered normalized A and C maps, Lean proves even cardinality of every finite complex fibre over real targets outside a proper algebraic exception. [Field-exchange theorem](../MatrixFormal/MatrixCertificates/MultiplicationFieldExchange.lean) · [Three degree certificates](https://github.com/nuodeng33/open-math-lean-studies/releases/download/mf25-degree32-sample-2048/B-field-exchange-2658.zip) · [A and C parity](../MatrixFormal/MatrixCertificates/MultiplicationSwapParity.lean)

For the normalized A and C charts, a real unordered pair of operand rows lifts to two real rows exactly when its symmetric rank-at-most-one matrix of half-difference products has nonnegative trace. Positive trace gives two orderings, and negative trace gives conjugate rows. For C an explicit rational degree-32 target has both types of representation throughout a neighborhood in the 33 real coefficients. The A certificate obtains coexistence near a separate target by a submersion argument. Deciding whether the three real charts jointly miss an open set still requires a global argument. [Lean real-lift criterion](../MatrixFormal/MatrixCertificates/MultiplicationRealFactorDescent.lean) · [C neighborhood theorem](../MatrixFormal/MatrixCertificates/Product24TwinNeighborhood.lean) · [Exact A and C certificates](https://github.com/nuodeng33/open-math-lean-studies/releases/download/mf25-degree32-sample-2048/AC-real-forms.zip)

## The degree-32 decision on a common open set

Every real polynomial of degree exactly 32 can be evaluated using **at most
seven** products. Write it as \(X^2q+\ell\) with \(\deg q=30\) and \(\ell\)
affine. The six-product computation of \(q\) can start with the register
\(X^2\), which is then available for the seventh product. In particular,
\(d(6)=30\) is equivalent to existence of a nonempty open region of real
degree-32 targets whose minimum cost is exactly seven.
[Upper bound and open-set equivalence](../MatrixFormal/MatrixCertificates/Degree32SevenCost.lean)

Write `v = (v₀,…,v₃₂)` for the coefficients in increasing degree. There is
a nonzero real polynomial `H` in these 33 variables such that the same
nonempty set `U = {v | v₃₂ ≠ 0 and H(v) ≠ 0}` has both properties below.

* `d(6) = 32` if and only if every target in `U` is represented exactly by
  at least one of the three circuit families in the degree-32 classification.
* `d(6) = 30` if and only if at least one target in `U` is represented by
  none of the three families. Every such target is the center of an open
  ball disjoint from all exact degree-32 outputs using at most six products.

`common_open_decides` proves both equivalences for the original real targets
with arbitrary nonzero leading coefficient. It uses an exact reduction of
each family's 35 real weights to 33 real weights and a common exceptional
polynomial. The proof gives no explicit `H` or missed target. A miss at a
target of unknown membership in `U` leaves the density question open.
[Formal statement and proof](../MatrixFormal/MatrixCertificates/MultiplicationGenericExact.lean)

## Testing only targets with a fivefold root

It suffices to test the targets `x⁵r(x)` for all real polynomials `r` of
degree exactly 27. The value `d(6) = 32` holds if and only if the exact
outputs of the three charts with coefficients 0 through 4 equal to zero
are dense in this slice. Here the approximating polynomials also have all
five low coefficients exactly zero. Consequently `d(6) = 30` holds if and
only if some nonempty relatively open subset of this slice contains no
such output. A gap in a single chart would still require checking the other two.
[Intrinsic density and relative-hole theorems](../MatrixFormal/MatrixCertificates/MultiplicationFivefoldSlice.lean)

For a degree-32 target `p`, put `μ = −p₃₁/(32p₃₂)`. The real polynomial
`p'''(x) − (x−μ)p''''(x)` has degree 29 and hence a real root `t`.
Subtracting `p''''(t)(x−μ)⁴/24` cancels the third and fourth derivatives
there. Subtracting the Taylor quadratic of the remainder gives a zero of
multiplicity at least five. To transfer approximations back, each actual
chart provides its own centroid quartic and the three quadratic readout
terms. Their coefficients converge under this construction. This first
gives an ambient-closure test. Input translation preserves each chart,
including at degenerate source weights. After the centroid-quartic and
quadratic corrections and an input translation, the global equivalence
between closure membership and exact membership pulls back to the set
where a single polynomial in 28 slice parameters is nonzero. The proof
establishes that this polynomial is nonzero but does not give explicit
coefficients for it.
[Ambient test](../MatrixFormal/MatrixCertificates/MultiplicationFivefold.lean) · [Translation of each chart](../MatrixFormal/MatrixCertificates/MultiplicationWireTranslation.lean)

### Testing a proposed open gap

The three shapes have a common rule for checking a proposed gap. In
normalized weights let \(K=O_3-gO_4\), where \(O\) is the degree-eight
register and \(g\) is the cubic coefficient of the normalized quartic.
Outputs on the fivefold slice with \(K=0\) in a normalized witness lie
on a proper algebraic hypersurface. For \(K\ne0\), eliminating the five
low readout weights gives 28 explicit polynomial numerators \(N_j\),
with \(N_j=Kp_{j+5}\) for \(0\le j\le27\).
[Guard theorem](../MatrixFormal/MatrixCertificates/MultiplicationFivefoldOcticGuard.lean) · [Numerator equations](../MatrixFormal/MatrixCertificates/MultiplicationFivefoldSOS.lean)

Fix a center \(y\) in these 28 coefficient coordinates with \(y_{27}\ne0\)
and a radius \(\varepsilon>0\). For each shape, a certificate consists of
a nonzero polynomial \(h\) and finitely many polynomials \(f_i\) satisfying
\[
 h^2\left(\sum_{j=0}^{27}(N_j-Ky_j)^2-\varepsilon^2K^2\right)=\sum_i f_i^2.
\]
Lean proves that three such identities at the same center and radius imply
\(d(6)=30\). They would exclude regular outputs throughout the ball and
all three chart images on a nonempty relatively open subset of it. The
certificate theorem is conditional. No triple of identities is known here.
[Decision theorem](../MatrixFormal/MatrixCertificates/MultiplicationFivefoldSOS.lean)

One proposed ball has been eliminated from consideration. Its center has
five zero low coefficients and uses the coefficients of degrees 5 through
32 from \((X+131/256)^{32}+(X+131/256)^{31}\). An explicit rational
square16 circuit has the same five exact zeros and differs from the center
by less than \(2^{-97}\) in every coefficient. Its sum of squared errors is
less than \(2^{-160}\), so it lies strictly inside the proposed Euclidean
ball of radius \(2^{-80}\). Its normalized weights also satisfy \(K<-9\).
The required square16 certificate at this center and radius is therefore
impossible. [Rational witness](../MatrixFormal/MatrixCertificates/FivefoldBallWitness.lean) · [Lean exclusion of the proposed certificate](../MatrixFormal/MatrixCertificates/FivefoldBallNoSOS.lean)

## Exact cost and limits at degree 31

Fix any real polynomial \(q\) of degree exactly 31. It requires seven
nonscalar products to compute exactly. Nevertheless, \(q+sX^{32}\) is
an exact six-product output for every sufficiently small nonzero real \(s\),
of either sign. Every lower coefficient of \(q\) is held fixed.
Consequently the entire hyperplane of polynomials of degree at most 31
lies in the coefficient closure of the **exactly degree-32** six-product
outputs in \(\mathbb R^{33}\). MF-25 uses same-degree approximants in its
definition of \(d(6)\). [Formal statement and proof](../MatrixFormal/MatrixCertificates/MultiplicationDegree31Border.lean)

## Both tails of every cubic-coefficient line

Fix the 32 noncubic coefficients of a real polynomial of degree 32, including
its nonzero leading coefficient. Every sufficiently large positive or negative
value of the cubic coefficient then gives an exact six-product output.
The proof verifies a 33-dimensional coefficient cube around a rational
polynomial of the form `x³² + κ x³`. A signed input dilation gives an
explicit sufficient threshold for each choice of the fixed coefficients.
The bounded interval between the two tails is where a possible omission
on that line remains to be decided. [Certificate and threshold](degree32/cubic/README.md) · [Lean proof](../MatrixFormal/MatrixCertificates/MultiplicationCubicTail.lean)

## Straight lines through the monomial

Let `q` be any real polynomial of degree at most 32 whose cubic coefficient
is nonzero. For all sufficiently small nonzero real `t`, the polynomial
`x³² + t q(x)` has degree 32 and an exact six-product program. The two signs
of `t` are both allowed. If `q` has degree 31, the same line is also covered
for all sufficiently large `|t|` by the degree-31 result above.

In the full 33-dimensional coefficient space, the ordinary tangent cone of
the exact degree-32 outputs at `x³²` is the whole space. This rules out an
open cone of missing ordinary directions there. It leaves open a gap that
narrows between directions as it approaches the monomial.
[Ray and tangent-cone theorems](../MatrixFormal/MatrixCertificates/MultiplicationMonomialRays.lean)

## Exact coverage for even polynomials of degree 32

Every real polynomial of degree exactly 16 can be evaluated using at most
five nonscalar products. If `p` has degree exactly 32 and all its odd
coefficients vanish, then `p(x) = q(x²)` with `q` of degree 16. Computing
`x²` first gives a six-product upper bound for every such `p`.
[Lean statements](../MatrixFormal/MatrixCertificates/Degree32EvenResult.lean)

The construction for degree 16 uses monic polynomials `C,D` of degrees 4
and 6 and polynomials `B,E` of degree at most 2. An anchor for the output
`D(C(D+B)+E)+256` is given by

```text
C = (y²+2y+2)²
D = (y⁴−4)(y²−2y+2)
B = 0
E = 32(y²+2y+2).
```

This gives `y¹⁶` exactly. The Lean proof varies the gate weights and a
free scalar on the final product. It verifies an invertible derivative
at 17 distinct evaluation points, which determine a polynomial of degree
at most 16. The inverse function theorem gives a neighborhood of `y¹⁶`,
and real input and output scaling then reach every polynomial of degree
exactly 16.
[Gate construction](../MatrixFormal/MatrixCertificates/Degree32EvenProgram.lean) · [Rank certificate](../MatrixFormal/MatrixCertificates/Degree32EvenCert.lean)

## Why the certificate covers every degree-30 polynomial

The six products have pivot degrees 2, 4, 8, 10, 20 and 30. Their operands are monic linear combinations of earlier gates. There are 27 input weights and eight final output weights, all scalar, so selecting or varying these weights costs no additional polynomial products. The file [chart definition](../MatrixFormal/MatrixCertificates/MultiplicationThirty.lean) specifies their order and defines the coefficient map Φ by ordinary convolution. Coordinates 0 through 30 include the leading coefficient.

Write M for the coefficient vector of x³⁰. The [certificate](degree30/certificate.json) fixes four of the 35 parameters and varies the other 31 within radius r = 2⁻³¹ of their listed dyadic centers c. It supplies a rational square matrix R. For each target y with max |yᵢ − Mᵢ| ≤ 2⁻⁵⁶ we solve Φ(c+x) = y with ‖x‖∞ ≤ r. The notation c+x here inserts the 31 offsets in the indicated coordinates of c. Consider the map

    H(x) = x − R(Φ(c+x) − y).

Compute interval enclosures for all coefficients and for their changes on this box. A constant contributes zero change. For two inputs x,z and scalar registers u,v, expand u(x)v(x) − u(z)v(z) as (u(x)−u(z))v(x) + u(z)(v(x)−v(z)). Thus the coefficient changes equal J(x,z)(x−z) for some matrix J whose entries lie inside the computed intervals. This finite-difference identity suffices even without a derivative argument.

The independent one-file verifier uses integers with denominator 2⁸⁰; each multiplication rounds its lower endpoint downward and its upper endpoint upward. It obtains

| Quantity | Verified upper bound |
|---|---:|
| ‖I−R J(x,z)‖∞ | 150535536026752455641 / 2⁸⁰ |
| ‖R(Φ(c)−M)‖∞ | 3066595643 / 2⁸⁰ |
| Worst-case ‖H(x)‖∞ | 75482991212 / 2⁸⁰ |

The last numerator is smaller than 562949953421312, the numerator of r with the same denominator. H is a contraction mapping the closed box to itself. The rational preconditioner is invertible: its integer numerator matrix has full rank modulo 101. At its fixed point Φ(c+x)=y.

For arbitrary real p(x) of degree 30, divide by its nonzero leading coefficient a. Then qₛ(x)=p(sx)/(a s³⁰) is monic. Its finitely many lower coefficients tend to zero as s tends to infinity. For sufficiently large positive s the coefficient vector belongs to the verified cube, hence qₛ has a six-product program. Substituting x/s and multiplying the output by a s³⁰ recovers p with the same budget.

## Which degrees can occur

Record a finite superset S of the degrees of the elements in each available linear space; zero is counted as degree 0. A product of positive factor degrees a,b has degree a+b. When this is a new degree a linear combination cannot cancel its leading term against an old output. If the sum is already in S a cancellation can create a lower degree. The stronger rule used here keeps track of previously multiplied pairs of degrees. If the same pair was used before, subtract suitable scalar multiples of the earlier factors. Let P(a) be the greatest member of S below a, with default zero. The difference of the new product and a multiple of the old product has degree at most max(P(a)+b, a+P(b)). All resulting degrees are therefore in S or below this bound. The [Lean proof](../MatrixFormal/MatrixCertificates/MultiplicationDegree.lean) verifies this rule over any field and checks every branch through six gates.

The resulting list consists of 0 through 28, and 30, 32, 33, 34, 36, 40, 48, 64. In particular no polynomial of degree 31 occurs, irrespective of coefficients. Degree 29 is excluded as well. A five-gate program producing any degree-30 polynomial could be extended by multiplying its output by x. This would produce a degree-31 polynomial in six gates. Consequently every real polynomial of degree exactly 30 requires precisely six nonscalar multiplications.

## What the degree-32 Jacobian proves

Jarlebring and Lorentzon's reduction (4.14) uses degrees 2, 4, 8, 12, 20, 32. Among 34 scalar parameters fix parameter 29 (zero-based indexing) at the given sample. The 33 remaining parameters have a square coefficient Jacobian whose determinant is 53 modulo 101. A second calculation samples at 0,…,32 and uses finite differences modulo 101². The sampled determinant is 66; the Vandermonde determinant relating the two calculations is 87 modulo 101. Full rank gives real local coverage, so this chart has full coefficient dimension. Establishing density throughout the real coefficient space requires an additional argument. Over the complex numbers a dominant polynomial map has constructible image containing a Zariski open dense subset, giving same-degree complex density at 32.

## Reproduction

From this directory run the following commands with Python 3:

    python degree30/verify.py
    python jacobian32.py
    python sample_check.py

NumPy and SciPy are used only in the optional search: run python degree30/discover.py 3 candidate.json, then python degree30/prepare.py candidate.json regenerated.json. The rational verifier reads the distributed certificate independently of the search. Lean build targets are recorded in the project documentation.

## Sources and scope

- [MF-25 at the checked catalog revision](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/3de4136c98c213ce2ee322256b305e85d37c1d92/matrix-functions-and-stability/MF-25/README.md) gives 24 ≤ d(6) ≤ 32 for this real same-degree closure and d(5)=20. The upper bound 32 used here is from that source.
- [E. Jarlebring and G. Lorentzon, SIAM Journal on Applied Algebra and Geometry (2026)](https://doi.org/10.1137/25M1779036) describes the degree-30 real and degree-32 complex numerical constructions, its parameter reductions and the distinction between exact and closure targets. Their ambient closure permits degree changes that the MF-25 definition excludes.
- [The two-product-savings MATLAB scheme (2026), equation (24)](https://arxiv.org/html/2607.28286v1) uses seven products at degree 30. Its numerical stability assumptions and product budget differ from the existence claim here.
- No monetary award for MF-25 was identified. Earlier work may contain overlapping results. Claims of publication priority require a wider literature review.
