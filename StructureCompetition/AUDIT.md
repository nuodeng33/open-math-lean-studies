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
