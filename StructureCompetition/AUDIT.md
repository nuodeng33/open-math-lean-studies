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
