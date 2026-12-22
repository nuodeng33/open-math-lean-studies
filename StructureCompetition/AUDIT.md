# Proof and review ledger

## 2026-12-22. Foundations

**Dependency.** [INTRINSIC](INTRINSIC.md) uses semialgebraic finiteness,
local path connectivity, Hardt's theorem, elementary topology and normed
spaces. The three theorems have no dependency on a numerical run, a Lean
file or a statement about a multiplication budget.

**Checks.** A separate model context inspected Theorems 1–3 including the
Hardt hypotheses, restriction of a proper quotient above a component and
the asymmetric-cone case. The text now specifies Euclidean auxiliary balls
and menus of *at most* the prescribed size. Additional direct tests include
open maps with disconnected sheets, a cubic with splitting turning points
and the distinction between all norms and smooth norms.

**Scope.** These are model-assisted arguments and model-assisted audits.
They have no claimed human peer review or end-to-end formal verification.
Intrinsicness here is relative to the stated effective data and allowed
continuous variation. The output set alone cannot identify these strategies.
The minimax inequality, finite-cover principle, semialgebraic finiteness
and triviality theorem are background. A literature comparison is required
before any priority claim.

## 2026-12-22. How much survives all presentations

[STABLE-CORE](STABLE-CORE.md) applies the existing Glaeser refinement
bound of [Sokantika and Thamrongthanyalak, §3.5](https://doi.org/10.4064/BA8130-10-2017).
The dimension bound applies to arbitrary definable fibers. We checked
the definition and the quantifiers in the paper. The optimization over
presentations and its attaining construction are additional arguments.
A separate model context checked the proof, including the nonproper
case. An early sharpness attempt incorrectly supposed the whole seam
would disappear. The corrected family identifies copies at just one
marked lift, whose disappearance was checked separately. The final
argument for every $r$ was then independently reread.

[SYMMETRIC](SYMMETRIC.md) uses elementary spectral theory, the
submersion theorem and the two preceding notes. A separate model
context rederived the independence and spare-slot arguments. It also
checked the raw-coordinate contrast and supplied the inverse-matrix
test with two vanishing weights. The rank bound, best spectral
truncation and inertia law are standard. The counts depend on the
strategy rule. The stable set calculation uses orthogonal spectral
completion including zero atoms. No covering conclusion about
arbitrary raw matrix factorizations is inferred from the effective
data model.

## 2026-12-22. Spectral inverse model

[MATRIX-POLYNOMIAL](MATRIX-POLYNOMIAL.md) depends on STABLE-CORE and
elementary matrix analysis. The positive gap survives the presentation
minimum, unlike the rank-one data model. Independent model contexts
checked the collision perturbation on a repeated eigenspace, the
strictly feasible word condition, interval witnesses, the critical
degree construction and the operator norm argument. For the sphere
one must retain an endpoint witness. Section 5 treats this distinction.
A check against primary matrix functions and the differential test is
in §6. The formula counts closed images required over a target family,
not the number of roots of a single matrix equation.

[CUBIC-MENUS](CUBIC-MENUS.md) uses the spectral model and the subspace
bound in SYMMETRIC. Two derivations of the flat-prefix reduction use
convexity in spectral mass or concavity of required mass in the
prescribed loss. The prefix length may shrink, so imposing uniform
magnitude at the original number of above-threshold entries would
be unjustified. At integer thresholds the strict inequality defining
an eigenvalue outside the band is essential. The sharpness proofs
are classical, with no sampling premise.

## 2026-12-22. Cubic rate and computation

[CUBIC-TRANSITION](CUBIC-TRANSITION.md) depends on [the integer
formula](CUBIC-MENUS.md) and [the spacing lemma](SPACING.md).
An independent context recovered the critical scale and piecewise
threshold by a separate scalar maximization. A tentative constant
missing a factor at zero drift was discarded. Keeping the constraint
on the two lengths is essential for negative drift. The fixed
subcritical formula additionally uses a compactness argument and
the endpoint limits of the scalar minimization. A cross-check
restricted the zero-band comparison with the signed model to
$n\ge2$, as the effective single-slot cone is connected.
The exact arithmetic [run](check-cubic.txt) checks the implementation,
without being used to infer the asymptotic limit.

## 2026-12-22. Proper realization

[PROPER-CORE](PROPER-CORE.md) strengthens STABLE-CORE by realizing
the optimum over all presentations with a single proper surjection
having compact contractible fibers, even when the maximal open
restriction fails local closedness. The proof uses compatible
semialgebraic triangulation, projection and dimension theory. It
does not require triangulating the map. A proposed single compact
piece could lose a lift at its own boundary. The final proof uses
$\dim L+1$ nested compact pieces and a polynomial relation among
their distances. Independent contexts checked the uniform power
argument and the shell induction. The barycentric version uses
$r_i=0$ as the active test and $r_i=h_i=0$ on the compact pieces.
It gives explicit strong deformation retractions. These retractions
concern spaces, without any claim of preserving the value of the
computation along the homotopy. This is a classical argument using
existing triangulation and Glaeser theory. Its precise relation to
other resolution constructions still merits literature review.

## 2026-12-22. Binary mode in a full tensor

[BINARY-MODE](BINARY-MODE.md) uses a self-contained proof of the
binary case of Calderón completion, orthogonal compression and
finite-dimensional spectral theory. The numerical global ratios
are prior results. We checked [the two equations and the qualification
on rectangular dimensions](https://arxiv.org/pdf/1707.02569#page=7).
Two independent model contexts checked the classification, including
possible ties and the odd square exceptional orbit. A separate
derivation checked the square-root trace estimate, the free choice
inside the eigenvalue-one block, the principal-angle constants and
the two sharp orders in §§5–6. The exact script verifies only the
explicit examples. The theorem concerns the norm ratio on the
whole nonzero tensor space, with **no symmetry restriction**.
The local question with symmetric tensors is a separate problem.

## 2026-12-22. A proper homogeneous system

[ANGULAR](ANGULAR.md) uses STABLE-CORE. The only candidate in the
plane has zero winding and angular range exactly one turn.
The explicit sextic, its exact error and its lower degree obstruction
were independently checked by factorization and ordinary
differentiation. The original coefficient perturbation can retain
branches even when the minimum over presentations becomes zero.
[WEIGHTED-CUBE](WEIGHTED-CUBE.md) passes to products. We rederived
the distance identity, reviewed the fourth moments and finite-vertex
union bound, and compared the geometry to Kondo et al., Eq. (186).
The decoder restriction matters. The explicit logarithmic upper
term improves the specific cited construction, with no optimality
claim. The first shell test generator included the zero vector in
dimension two, outside the sign lemma. It now uses strictly positive
square indices and checks nonvanishing. [Reproduction](check-angular.txt)
passed on all 90 valid tests. The general proof uses no sampling
assumption.

## 2026-12-22. Binary forms in all degrees

The [main proof](BINARY-CLASSIFICATION.md) uses a rotation, Gaussian
moments, contact separation and [Reznick's binary sign test,
Theorem 3.2](https://reznick.web.illinois.edu/hdfv3.pdf#page=8).
The numerical global ratio and the balance criterion are from
[Agrachev, Kozhasov and Uschmajew](https://arxiv.org/pdf/1904.00488).
Neither is claimed as an original discovery. Two model contexts
tested the argument with different reductions. Important checks
were the twisted closing sign, deleting one term before the sign
test, the support of size two in degree three and the even radial
strict local maximum. The real-root proof only needs real roots
with multiplicity. Nonvanishing of the final derivative ensures
no intermediate directional derivative was zero.

[BINARY-BALANCE](BINARY-BALANCE.md) obtains the list by comparing
two supports, allowing zero net coefficients and unlisted contacts.
It yields a second local classification. The dual characterization
uses the earlier paper's Theorem 1.13. The number counts orbits
up to scaling and orthogonal changes, without assuming different
orbits have different numerical ratios.

The earlier estimates [on critical directions](BINARY-FORMS.md),
[one inactive direction and arcs](BINARY-CODIM-ONE.md), [the compactness
proof](BINARY-ASYMPTOTIC.md) and [an explicit high-degree bound](BINARY-EFFECTIVE.md)
are retained for independent comparison. They are redundant for the
all-degree theorem. An earlier curvature calculation had a factor-of-two
error. The final finite proof uses a direct convex secant, avoiding the
differentiated estimate entirely. The [symbolic replay](check-binary-forms.txt)
and [Arb checks](check-binary-effective.txt) pass locally and cover
the specific identities and constant margins only.

## Moment comparison

The proof of (1) and (5) of [MOMENT-COMPARISON](MOMENT-COMPARISON.md)
was checked independently by the nearest direction of a least
eigenvector. The alternative proof via optimal unbiased sampling
gives the same normalization. The signed decomposition in (10)
needs the strict inequality $R_K<1$ to force the negative part
to vanish. The rank-one gauge and equality of maxima have known
counterparts in resource theory, cited in §5. The
[translation obstruction](../MultiplicationBudget/general-degree/TRANSLATION-ORDER.md)
has separate hypotheses on the polynomial model. It does not
imply the local convexity conjecture.

## Simultaneous translates

[TRANSLATED-MATRICES](TRANSLATED-MATRICES.md) was checked
independently in both the rank-one and general cases. The
essential count is $k+j-h\le2k$ even if the pivots or the nonzero
entries on a given antidiagonal have gaps. The coordinate complement
is used by congruence. The test is on the annihilator of the
range, without assuming an orthogonal coefficient basis. The
rank-one example attains the excluded endpoint $\kappa=2$.
The [application](../MultiplicationBudget/general-degree/MOMENT-ASCENT.md)
also requires two-sided cubic tails of the sending family. Its
closedness proof is for a finite fixed list only.

## Isolated gaps

An independent check of [the comparison model](ISOLATED-GAPS.md)
verified the two head slopes, the intersection of the two old
spaces, the degrees and prices of all two-gate continuations
and the extra logarithmic test. The real extension from 44
to 56 has full dimension. The calculation can also use
$k=4,a=1,z=1,g=0,Q=X^{44}+X^{42}+X^{41}$ and $D=T+X^4$,
giving determinant 80 modulo 101 in the same row convention.
The finite-slope claim applies after normalization of a nonzero
third drop. The original quadratic fold is an additional
operation, absent from MF-25. No cost assertion for that problem
is derived from this countermodel.

## Condition numbers of comparison families

[Moment comparison §6](MOMENT-COMPARISON.md) uses finite conic
reduction in dimension $\dim\operatorname{Sym}(Y)+2$, a compact
cover and an elementary univariate polynomial root estimate after
semialgebraic projection. The family may depend on the direction
and the accuracy. The defect estimate tests the cost-weighted sum
with the actual weights, including unbounded ones. Scaling singleton
generators down and their input weights up gives the counterexample
to an unweighted rule. The exponent depends on the family and
candidate directions, and this is a conditional comparison.

## Shared readouts

[SHARED-READOUT](SHARED-READOUT.md) uses the spherical zone theorem
for a lower bound on arbitrary lists. The limit with a fixed common
space follows from two singular values on a circle and compactness.
The [individual realization](../MultiplicationBudget/general-degree/PENCIL-SELECTION.md)
uses a certified weak point and two simple real root ends. The
[obstruction](../MultiplicationBudget/general-degree/ONE-DIRECTION-SHARED.md)
allows every ordered program including a fourth product of degree
16 and a sixth product of degree 64. In the independent check the
base points required special care. Both quadratic and linear
directions can occur, and the perturbation identity controls all
base points at once. The lower endpoint of six for individual
targets is stated for general prescribed degree-44 outputs and
same-degree approximation to a degree-24 member. No optimality
of this particular pencil among all weak inverses is asserted.
