# Reproducing the O45 and O51 preprints

The fixed MAIS submissions are at [19f0533](https://github.com/nuodeng33/open-math-lean-studies/tree/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch), with discussions on [O45 issue 62](https://github.com/Math-for-AI-Safety/MAIS/issues/62#issuecomment-7594020159) and [O51 issue 65](https://github.com/Math-for-AI-Safety/MAIS/issues/65#issuecomment-7594021318). The development proof audit incorporated into this branch is [7c49b39](https://github.com/nuodeng33/open-math-lean-studies/commit/7c49b3974af0a01b127b6d7cde67c307a8201808). The scope below refers to the development files.

The manuscripts give exact constructive descriptions of the full parameter sets. They use, respectively, a polynomial sign decision procedure and finite algebraic-root comparisons. The scripts replay the listed certificates and identities. They do not enumerate the connected cells of the complete parameter spaces.

## O45

Read [the paper](MAIS-O45/MAIS-O45.pdf) or its [Markdown source](MAIS-O45/SOLUTION.md). Section 1 derives the cyclic adjacent-kernel recurrence and the Hall test at the *attained* optimal gain. Section 3 gives a real quantifier elimination algorithm including repeated or vanishing polynomial factors. Section 2 verifies both quantifiers of transfer and proves that both training optima are attained.

- [MAISO45](Formal/MAISO45.lean) checks the two-ray finite coding problems, the adjacent-sector theorem, Hall's obstruction, the optimizer recovery test at the attained value, and the large-penalty failure regime.
- [MAISO45Transfer](Formal/MAISO45Transfer.lean) proves `overcomplete_transfer_witness` for the physical probability law and all recovery quantifiers in Part 2. It proves both training minima exist. Every penalized optimum has optimal interpreting dictionaries, all of which recover, and each unpenalized optimizer admits an optimal nonrecovering dictionary of width three.
- [MAISO45OptimalDictionaries](Formal/MAISO45OptimalDictionaries.lean) proves attainment and that every optimizer has distinct unit atoms for \(0<S<1\) and \(0<\tau<\sqrt 2\). [MAISO45CyclicCover](Formal/MAISO45CyclicCover.lean) constructs the adjacent-sector cover for every distinct unit dictionary of width at least two.
- In [MAISO45Integrals](Formal/MAISO45Integrals.lean), `optimalDictionary_eq_sum_sectorKernel` connects the cyclic cover to the original unit-ball problem at every optimizer. The individual population kernels split into the origin, axes and area. The origin contributes zero. The module also verifies the polynomial primitive on each axial interval between cuts.
- [MAISO45ClippedArea](Formal/MAISO45ClippedArea.lean) proves `squareIntegral_eq` and `maskedSquareIntegral_eq`. Finite affine guards, with strict and weak boundaries, determine vertical strips on which polynomial primitives evaluate the integral. [MAISO45AreaKernel](Formal/MAISO45AreaKernel.lean) applies this formula to all four quadrant densities and four half-axis masses. Its `optimalDictionary_eq_sum_evaluatedKernels` checks the equality for every optimizer, with the sector selector assigning boundary points once. [MAISO45Kernel](Formal/MAISO45Kernel.lean) separately checks the reference-triangle monomial integral. The width-independent bound for the polygon construction is established in the manuscript.
- [MAISPolynomialSigns](Formal/MAISPolynomialSigns.lean) proves `exists_satisfying_iff_queries`, the univariate feasibility test using leading signs and finitely many Tarski queries. The proof handles constants, zero polynomials and repeated roots, and verifies the exact sign-count inversion.
- [MAISRealSignature](Formal/MAISRealSignature.lean) proves invariance of the diagonal signature and the contributions of the real and complex trace factors. [MAISHermiteQuery](Formal/MAISHermiteQuery.lean) proves the Euclidean formula for removing repeated factors, `hasSignature_hermite`, and the remainder formula for the matrix entries. [MAISSymmetricElimination](Formal/MAISSymmetricElimination.lean) proves that automatic pivot selection and Schur complements compute the signature, including singular forms and zero diagonals. The theorem `rationalFeasible_correct` connects the rational-coefficient rule to feasibility over the reals. Lean can execute the matrix routine on rational matrices. Mathlib's polynomial representations here are noncomputable, and the SymPy replay runs the fixed-coefficient arithmetic separately.
- [MAISRealQuantifierElimination](Formal/MAISRealQuantifierElimination.lean) proves `Formula.eliminate_correct` for rational-coefficient polynomial formulas over the reals. Its output is a finite tree of polynomial sign tests in the free parameters. The proof covers symbolic degree selection, long division, GCD, Hermite matrices, and successive existential and universal quantifiers.
- [MAISO45RecoveryDecision](Formal/MAISO45RecoveryDecision.lean) encodes distinct unit directions and injective recovery matchings, selects the greatest attained gain, and verifies the large-penalty rejection. `holds_gainGraph` converts a finite sign computation with rational arithmetic into a polynomial graph.
- [MAISO45ClipBranch](Formal/MAISO45ClipBranch.lean) proves exact symbolic square integration for affine guards and assembles the Boolean masks. [MAISO45StripArithmetic](Formal/MAISO45StripArithmetic.lean) checks the binomial antiderivatives for both affine bounds. [MAISO45SymbolicCuts](Formal/MAISO45SymbolicCuts.lean) checks the interior cut ordering and removal of duplicates. `card_criticalCuts_le` bounds the number of candidate abscissae of the real slicer by \(n+(n+2)^2\) for \(n\) affine guards.
- [MAISO45GainGraph](Formal/MAISO45GainGraph.lean) checks the determinant predicates for a cyclic cover and links the exact symbolic kernels to the original population gain. The theorem `antipodalRecovery_decide` verifies the generated polynomial-sign test for every \(d\ge4\), \(0<S<1\), and positive coding half-penalty \(\tau\), including rejection at and above \(\sqrt 2\). It holds for \(\varepsilon<1\), which includes the paper's tolerance range. The Lean construction uses vertical slicing and directly quantifies the fixed-width dictionary. Section 1 of the paper gives the triangle-based kernel construction and the bounded-state chain recurrence. The proof verifies the finite symbolic construction without evaluating the full generated sign tree at large widths.

From the repository root:

```sh
python -B NeuralNetworkResearch/verify_adjacent_kernel.py
python -B NeuralNetworkResearch/MAIS-O45/check_transfer.py
python -B NeuralNetworkResearch/MAIS-O45/check_planar_recovery.py
python -B NeuralNetworkResearch/MAIS-O45/verify_hermite.py
```

Expect 248 exact pointwise comparisons, 14 exact population comparisons, passing transfer and planar checks, and seven rational-coefficient Hermite cases. The Hermite replay also checks that the balanced O51 stationary polynomial has exactly one root in the stated interval. The first two commands need only Python's standard library. The last two use SymPy.

## O51

Read [the paper](MAIS-O51/MAIS-O51.pdf) or its [Markdown source](MAIS-O51/SOLUTION.md). Sections 3–4 build every clipping polynomial from the corner formula and compare attainable stationary values. Section 5 proves why a threshold limit must produce either an admissible stationary root or a zero-weight endpoint, and gives the coexistence and jump tests.

- [MAISO51Sign](Formal/MAISO51Sign.lean) proves that every mixed optimizer of the original physical loss has opposite signs. [MAISPhaseSymmetry](Formal/MAISPhaseSymmetry.lean) excludes equal magnitudes at unequal importance, and [MAISO51LocalBoundary](Formal/MAISO51LocalBoundary.lean) checks the directional coefficients.
- [MAISO51Moments](Formal/MAISO51Moments.lean) proves the physical clipped moments, the normalized P/Q identities, and smoothness across clipping levels. [MAISO51Candidates](Formal/MAISO51Candidates.lean) checks the closed clipping guards and branch agreement, the ambient stationary equations, and the compactness-based threshold and secant arguments under their displayed hypotheses.
- [MAISO51Phase](Formal/MAISO51Phase.lean) locates every mixed optimizer in a guarded stationary system and proves both implications between the cutoff equations and mixed ties. [MAISO51Attainment](Formal/MAISO51Attainment.lean) proves the clipped conditional variance bound, continuity, a uniform compact bound near the pure baseline, and attainment for all nonnegative penalties when \(I>0\) and \(0\le S<1\).
- In [MAISO51Threshold](Formal/MAISO51Threshold.lean), `phase_value_attained` combines attainment with the greatest-candidate equality for positive penalties in the interior sparsity range. Lean proves the strict ceiling \(\Lambda<B\) using the active dropped row near a pure tie, the pure/mixed statements on the open sides of the cutoff, `threshold_root_iff_mixed_tie`, and the physical left-secant bound with the maximum interference of threshold minimizers.
- [MAISO51PureLocal](Formal/MAISO51PureLocal.lean) gives the exact physical retained-row loss near a pure axis and a uniform bound on its cubic clipping correction. It proves strict local minimality above the endpoint and constructs a negative-cross physical perturbation below it.
- `threshold_isGreatest_with_localEndpoint` proves (15) for the unique admissible root of (12). It discharges the local hypotheses of the generic `threshold_isGreatest` theorem.
- [MAISStationaryValues](Formal/MAISStationaryValues.lean) proves that the value elimination ideal contains a nonzero polynomial. [MAISO51FiniteValues](Formal/MAISO51FiniteValues.lean) proves finiteness of both guarded lists, existence of rational isolating intervals, and equivalence of the symbolic partial equations to ambient stationarity.
- [MAISO51CandidateElimination](Formal/MAISO51CandidateElimination.lean) encodes the exact chamber guards and stationary equations, then uses the verified real quantifier elimination compiler to eliminate the three chart coordinates. The theorems `mem_gainValues_iff` and `mem_cutoffValues_iff` prove that extracting and filtering the roots of the specialized sign polynomials gives exactly the original lists. In the physical interior, `selectedGain_realized` proves the selected gain is attained by a global minimizer for every positive penalty, and `thresholdFromRoots_eq` proves that the local quadratic and the same root filter recover the physical cutoff. Theorems `selectedGain_eq_iff_global` and `thresholdFromRoots_mem_cutoffValues_iff` identify the global minimizers and detect mixed coexistence at a positive cutoff.
- The paper also gives a Gröbner-basis and cylindrical algebraic decomposition recipe for real-algebraic inputs. The Lean proofs above use the alternative sign-test rule, with noncomputable Mathlib polynomial and real-root representations. The Python replays below check exact finite examples.

From the repository root, with SymPy available:

```sh
python -B NeuralNetworkResearch/MAIS-O51/verify_global_structure.py
python -B NeuralNetworkResearch/MAIS-O51/verify_stationary_selector.py
```

Expect 150 exact geometric moment comparisons from the first script and 219 further rational comparisons, 512 first-derivative compatibility identities, and the local coefficient and cutoff checks from the second. At \(I=1,\ S=9/10\), the stationary-root witness returns a certified lower bound on \(\lambda_c\). The [solver replay](MAIS-O51/FINITE-ROOT-REPLAY.md) gives separate resource-bounded examples.

## Lean, papers and submission

The Lean project pins Lean 4.24.0 and the mathlib revision in its manifest. With Elan and Lake installed, use:

```sh
cd NeuralNetworkResearch/Formal
lake exe cache get
lake build
lake env lean --trust=0 MAISO45Integrals.lean
lake env lean --trust=0 MAISO45ClippedArea.lean
lake env lean --trust=0 MAISO45AreaKernel.lean
lake env lean --trust=0 MAISO45SymbolicCuts.lean
lake env lean --trust=0 MAISO45StripArithmetic.lean
lake env lean --trust=0 MAISO45ClipBranch.lean
lake env lean --trust=0 MAISO45GainGraph.lean
lake env lean --trust=0 MAISO45RecoveryDecision.lean
lake env lean --trust=0 MAISPolynomialSigns.lean
lake env lean --trust=0 MAISRealSignature.lean
lake env lean --trust=0 MAISSymmetricElimination.lean
lake env lean --trust=0 MAISHermiteQuery.lean
lake env lean --trust=0 ../MAIS-O45/verify_hermite.lean
lake env lean --trust=0 MAISPolynomialBranches.lean
lake env lean --trust=0 MAISParametricPolynomials.lean
lake env lean --trust=0 MAISParametricSignature.lean
lake env lean --trust=0 MAISParametricElimination.lean
lake env lean --trust=0 MAISRealQuantifierElimination.lean
lake env lean --trust=0 ../MAIS-O45/verify_quantifier_elimination.lean
lake env lean --trust=0 MAISO51PureLocal.lean
lake env lean --trust=0 MAISO51Threshold.lean
lake env lean --trust=0 MAISStationaryValues.lean
lake env lean --trust=0 MAISO51Candidates.lean
lake env lean --trust=0 MAISO51FiniteValues.lean
lake env lean --trust=0 MAISO51CandidateElimination.lean
lake env lean --trust=0 O5KernelCheckpoint.lean
```

The [integrated replay](O45-O51-INTEGRATION-REPLAY.txt) records the verified source and named axiom sets. The [main research replay](https://github.com/nuodeng33/open-math-lean-studies/blob/47da76f1a7eb10ded8ebd3fed85fc8d053354dd2/NeuralNetworkResearch/audit/INTEGRATION-REPLAY.txt) retains the independent engineering audit. The target files print the axioms of the main checked lemmas. The expected list uses only `propext`, `Classical.choice`, and `Quot.sound`. The manuscripts identify the parts established by classical proofs.

Build each PDF directly from its corresponding LaTeX source with Tectonic:

```sh
tectonic NeuralNetworkResearch/MAIS-O45/MAIS-O45.tex
tectonic NeuralNetworkResearch/MAIS-O51/MAIS-O51.tex
```

The O51 LaTeX build uses the adjacent [vector phase slice](MAIS-O51/certified-phase-slice.pdf). To regenerate it, run `python -B NeuralNetworkResearch/MAIS-O51/plot_certified_slice.py` with ReportLab installed.

The manuscripts use Minrui Xu's existing byline and ORCID format, with the same two-sentence AI assistance disclosure as the earlier papers. The [MAIS contribution guide](https://github.com/Math-for-AI-Safety/MAIS/blob/main/contributing/solutions.md) asks for a PDF or preprint on the existing issue for each problem. The discussion threads are [O45, issue #62](https://github.com/Math-for-AI-Safety/MAIS/issues/62) and [O51, issue #65](https://github.com/Math-for-AI-Safety/MAIS/issues/65).
