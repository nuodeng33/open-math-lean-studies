# Reproducing the O45 and O51 preprints

The manuscripts give exact constructive descriptions of the full parameter sets. They use, respectively, a polynomial sign decision procedure and finite algebraic-root comparisons. The scripts replay the listed certificates and identities. They do not enumerate the connected cells of the complete parameter spaces.

## O45

Read [the paper](MAIS-O45/MAIS-O45.pdf) or its [Markdown source](MAIS-O45/SOLUTION.md). Section 1 derives the cyclic adjacent-kernel recurrence and the Hall test at the *attained* optimal gain. Section 3 gives a real quantifier elimination algorithm including repeated or vanishing polynomial factors. Section 2 verifies both quantifiers of transfer and proves that both training optima are attained.

`MAISO45.lean` checks the pair coding values and `adjacentSector_exact` for short, major and antipodal sectors. It identifies the population gain with the integral of two-ray gains given a covering by adjacent sectors, checks `not_recovers_iff_hall` and `population_optimal_recovery_iff`, and proves `largePenalty_nonrecovering_optimum`. The scalar section verifies one-atom optimality and padded non-recovery under the weak-column conditions. The polygon integrals, unrestricted maximizing dictionary reduction, quantifier elimination and the remaining training and transfer steps are given in the manuscript.

From the repository root:

```sh
python -B NeuralNetworkResearch/verify_adjacent_kernel.py
python -B NeuralNetworkResearch/MAIS-O45/check_transfer.py
python -B NeuralNetworkResearch/MAIS-O45/check_planar_recovery.py
```

Expect 248 exact pointwise comparisons, 14 exact population comparisons and passing transfer and planar checks. The first two commands need only Python's standard library. The planar script uses SymPy.

## O51

Read [the paper](MAIS-O51/MAIS-O51.pdf) or its [Markdown source](MAIS-O51/SOLUTION.md). Sections 3–4 build every clipping polynomial from the corner formula and compare attainable stationary values. Section 5 proves why a threshold limit must produce either an admissible stationary root or a zero-weight endpoint, and gives the coexistence and jump tests.

`MAISO51Global.lean` checks the original sparse-uniform objective's opposite-sign chart and scale expansion, the best pure objective, the profiled gain, the mixed-ray cutoff and its unique tie scale. The candidate maximum and tie comparison theorem takes feasibility and completeness as hypotheses. `MAISPhaseSymmetry.lean` independently verifies exclusion of balanced opposite weights at unequal importance. `MAISO51LocalBoundary.lean` verifies the local quadratic coefficients and their minimum. The sign-selection argument, clipping-chamber moment calculation, proof of stationary-value finiteness, and global threshold limit are in the manuscript.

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
lake build MAISO45 MAISO51Global
```

The target files print the axioms of the main checked lemmas. The expected list uses only `propext`, `Classical.choice`, and `Quot.sound`. The manuscripts identify the parts established by classical proofs.

Build each PDF directly from its corresponding LaTeX source with Tectonic:

```sh
tectonic NeuralNetworkResearch/MAIS-O45/MAIS-O45.tex
tectonic NeuralNetworkResearch/MAIS-O51/MAIS-O51.tex
```

The O51 LaTeX build uses the adjacent [vector phase slice](MAIS-O51/certified-phase-slice.pdf). To regenerate it, run `python -B NeuralNetworkResearch/MAIS-O51/plot_certified_slice.py` with ReportLab installed.

The manuscripts use Minrui Xu's existing byline and ORCID format, with the same two-sentence AI assistance disclosure as the earlier papers. The [MAIS contribution guide](https://github.com/Math-for-AI-Safety/MAIS/blob/main/contributing/solutions.md) asks for a PDF or preprint on the existing issue for each problem. The discussion threads are [O45, issue #62](https://github.com/Math-for-AI-Safety/MAIS/issues/62) and [O51, issue #65](https://github.com/Math-for-AI-Safety/MAIS/issues/65).
