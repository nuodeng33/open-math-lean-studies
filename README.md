# O3: Identifiability and sample complexity of nonnegative dictionary learning

This project adapts Minrui Xu's formalization. The original mathematical exposition is [v1, 10.5281/zenodo.25079690](https://doi.org/10.5281/zenodo.25079690). The deposited [v2, 10.5281/zenodo.25295554](https://zenodo.org/records/25295554) preserves that exposition and supplies the original end-to-end Lean 4.24 reproduction ZIP. That exact ZIP has Zenodo MD5 `cf3291c9b00241db5481ffecebbc37ad` and independently calculated SHA256 `069306ccb994e318c8c2a401630c4f0d4af4c290612d8c78b8145f7d20df62de`. Zenodo lists the archive under **CC BY 4.0**; this adaptation retains it, as well as original author's credit. The [fixed GitHub source tree](https://github.com/nuodeng33/open-math-lean-studies/tree/3f64333b89b684544f574144e7d41503013deb8b/NeuralNetworkResearch/release/lean-2026-12-16/mais-o3) contains the original source package.

The nine underlying real algebraic elimination sources are credited to the published original [upstream development](https://github.com/nuodeng33/open-math-lean-studies/tree/942a443e9148528cafe9153993db879b139eb929/NeuralNetworkResearch/Formal); `QETools` adapts a finite tuple binder used in O4. The earlier research snapshot is historical, not the exact input of this Lean port. Mathlib and its dependencies are separately pinned upstream packages, with their own licensing intact.

This project ports the original 90 modules to Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. It adds a small split-definition helper for compatibility. Exact solver, hypotheses, numerical constants, and theorem declarations are retained. In particular the general-law criterion is limiting; the real region tests apply to finite data with arbitrary finite nonnegative masses and positive penalty, and the named-input algorithms require names for all packed coordinates, and the rare-solo event provides a lower bound on the full failure probability.

## Three disjoint Comparator scopes

- Core (`comparator.o3.core.json`, 61 endpoints): radial and finite ray/finite-grid results, rank-based sufficient conditions, live merging, sampling results and a Gaussian obstruction.
- Matched examples (`comparator.o3.examples.json`, 16 endpoints): all four specified examples from §4.
- Finite algebraic decisions (`comparator.o3.algebraic.json`, six endpoints): real region tests, finite algebraic decisions and an exact minimum-value name for an unnormalized objective.

All three configurations point to the original `O3Release` solution. Each contains its own statement-only Challenge; proof placeholders there are not imported by the solution. The union is exactly the original 83 checked names. The 4.37 port replay used Lean `--trust=0` and the pinned standard axioms; local source and type checks are not a claim of official Palomar verification. This revision compares only the six algebraic theorems. The two other selections are reviewed separately.

AI assisted exploration, proof development, verification, and porting under the author's direction. This is not a statement of human peer review.

## Exact algebraic decisions for a finite data set

The [six selected theorems](comparator.o3.algebraic.json) in §3 use quantifier elimination to answer two questions about **all** globally optimal dictionaries and a third about the value they attain. All names below belong to `Dictionary.QE`.

### Inputs and objective

Take a finite index set $A$ with measurable singletons, observations $Y_i\in\mathbb R^n$ and a finite nonnegative measure $\nu$ on $A$. Repeated observations are allowed. Put $p_i=\nu(\{i\})$. These masses need not sum to one. All six theorems assume a reference dictionary $V$ of $m$ unit columns, a strictly positive coding penalty $\lambda$ and real parameters $\varepsilon,\delta$. The [packed inputs](ChallengeAlgebraicAudit.lean#L683) are the observation coordinates, masses, reference coordinates and these three scalars. The reference dictionary may contain repeated vectors.

For another dictionary $U$ with the same width and unit columns, the objective is the unnormalized weighted sum

$$
  \sum_{i\in A}p_i \inf_{z\ge0}
  \left(\tfrac12\|Y_i-Uz\|^2+\lambda\sum_j z_j\right).
$$

A global optimum minimizes this objective over all such $U$. A learned slot is [live](ChallengeAlgebraicAudit.lean#L80) if on a measurable set of observations with positive mass, each observation has **some** minimizing nonnegative code using that slot with strictly positive coefficient.

**Dependence on total mass.** Multiplying every mass by $c\ge 0$ multiplies every objective value and the minimum by $c$. In particular, doubling the masses doubles the minimum. Positive rescaling preserves the optimal dictionaries and live slots. At zero total mass the minimum is zero, every dictionary is optimal, and no column is live because there is no positive-mass set. The universal live-merge test is then false. Normalization to a probability measure is optional when the total mass is positive.

### Real input tests

Each of the first three results characterizes exactly when the corresponding eliminated polynomial sign test returns true. At this stage the inputs are real. The theorems impose no algebraicity condition.

- [`recovery_region`](ChallengeAlgebraicAudit.lean#L736) asks whether every optimum allows a permutation matching its columns to the reference columns, with each signed inner product at least $1-\varepsilon$. The permutation can depend on the optimum.
- [`merge_region`](ChallengeAlgebraicAudit.lean#L739) asks whether every optimum has a live column $w$ and distinct reference indices $i<k$ for which some $a,b\ge\delta$ satisfy $\|w-aV_i-bV_k\|\le\varepsilon$ and both inner products of the reference vectors with $w$ are at most $1-\delta$. The two indices may contain **equal vectors**. The real margin $\delta$ bounds the coefficients from below and limits alignment with each reference atom. At $\varepsilon=\delta=0$, the unchanged live atom $V_i$ can qualify using coefficients $1,0$. A strictly positive $\delta$ forces both contributions to be positive and rules out coincidence with either reference vector. A negative $\delta$ allows negative coefficients in this test. The coding variables $z$ remain nonnegative.
- [`attained_region`](ChallengeAlgebraicAudit.lean#L742) adds a real input $r$. The test holds exactly when there is a global optimum whose objective equals $r$.

### Rational names and the minimum value

The last three results require a valid [name](ChallengeAlgebraicAudit.lean#L504) for **every** packed real input. This includes every observation and reference dictionary coordinate, every singleton mass, the positive penalty and both tolerances. A name consists of a nonzero rational polynomial and two rational endpoints. Within the open interval determined by those endpoints the polynomial vanishes at precisely the named number.

- [`finite_decisions`](ChallengeAlgebraicAudit.lean#L750) proves that the two Boolean computations on these names return true exactly in the respective recovery and live-merge cases above.
- [`algebraic_minimum`](ChallengeAlgebraicAudit.lean#L756) gives an optimal dictionary. Binding the named data in the attained-value test leaves one free real variable. Its accepted root set is the singleton containing the optimal value, and this value is algebraic over the rationals. At least one output name is accepted. A name passes the [acceptance test](ChallengeAlgebraicAudit.lean#L540) exactly when it names this value.
- [`exact_output`](ChallengeAlgebraicAudit.lean#L767) proves that a successful name occurs in a [fixed enumeration](ChallengeAlgebraicAudit.lean#L718) of rational polynomial and endpoint data. The first successful index, selected by `Nat.find` from this existence proof, gives a name for the objective of **every** optimum. It returns a name of the value, leaving the minimizing dictionary unspecified.

The final output guarantee is proof-level. The selection makes no claim about running time, extraction of a general executable root-isolation program, or a decision procedure for arbitrary infinite laws.
