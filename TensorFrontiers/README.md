# A counterexample to border Comon's conjecture at minimal border rank

**Minrui Xu** · [ORCID 0009-0004-9123-7093](https://orcid.org/0009-0004-9123-7093)

[Clopen v1](https://clopen.solutions/submissions/a-counterexample-to-border-comons-conjecture-at-minimal-border-rank/v1/) · [Zenodo v1](https://doi.org/10.5281/zenodo.25659580) · [Files and checksums](Publication/README.md) · [OpenProblemsInNLA #484](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/484)

[Preprint](TR10/Paper/tr10.pdf) · [LaTeX](TR10/Paper/tr10.tex) · [Lean proof](Lean/TensorFrontiers/TR10.lean) · [Verification](Verification/README.md) · [Rational array](TR10/Sparse/README.md)

For every integer $m\ge9215$ there exists a concise symmetric cubic $T_m$ with rational entries and complex border ranks

$$
   \underline R(T_m)=m < \underline R_{\rm sym}(T_m)\le4m.
$$

All $m$ variables are essential. The ordinary border rank is the smallest possible for such a cubic. This refutes [TR-10](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/948b4acd40fdc5ff849adb5a64266d2e43eb4f77/tensor-computations/TR-10/README.md) and the specialization in [Mańdziuk and Ventura, Conjecture 1.1](https://arxiv.org/abs/2411.05721v2). The proof gives a strict gap. The exact symmetric border rank and the least possible dimension remain open here.

[Pullagurla, 16 December 2026](https://doi.org/10.5281/zenodo.25287230), Theorems 1 and 27, reports examples with flattening rank $m$, ordinary border rank $m+1$ and symmetric border rank $m+2$ for $m\ge90$. Section 21 leaves the minimal case open. This work concerns that minimal case. There is no claim of priority for the general negative answer.

## Inspect the proof

All names below are relative to `TensorFrontiers.TR10`.

| Statement or computation | Entry point |
|---|---|
| Original universal question, with both least ranks and all entrywise limits | [`answer`](Lean/TensorFrontiers/TR10/Entrywise.lean) |
| Explicit rational tensor in dimension 9215 | [`Concrete.ranks`](Lean/TensorFrontiers/TR10/Concrete.lean) |
| Concise examples of minimal border rank in every dimension above the threshold, including 9215 | [`Stability.every_dimension`](Lean/TensorFrontiers/TR10/Stability/Every.lean) |
| Removal of a new cube from an arbitrary symmetric approximation | [`Stability.cancel`](Lean/TensorFrontiers/TR10/Stability/Cancel.lean) |
| Uncompressed cubic on 10643 coordinates | [`Cubic.Instance.counterexample`](Lean/TensorFrontiers/TR10/Cubic/Counterexample.lean) |
| Ordinary approximation by a polynomial degeneration | [`Cubic.Upper.Data.upper`](Lean/TensorFrontiers/TR10/Cubic/Upper/Data.lean) |
| Normalization without bounds on the coefficients | [`Cubic.escape_of_symBorder`](Lean/TensorFrontiers/TR10/Cubic/Normalize.lean) |
| Contradiction for an arbitrary symmetric sequence | [`Cubic.Local.Certificate.no_escape`](Lean/TensorFrontiers/TR10/Cubic/Local/Certificate.lean) |
| Equality when the budget is at most the order, and a differential criterion | [`HighDegree.lean`](Lean/TensorFrontiers/TR10/HighDegree.lean) |
| A sufficient contraction condition | [`Binding.lean`](Lean/TensorFrontiers/TR10/Binding.lean) |
| Separation of ordinary and power dictionaries | [`finite_ordinary_advantage`](Lean/TensorFrontiers/TR10/Competition.lean) |

In the base example the flattening determines the limiting projective directions and prevents collisions. Any symmetric approximation would force three products of scales to have a common leading term. The resulting equation contradicts a nonzero period in the finite data. For the extension by a new unit cube, one approximating direction must converge to the new axis. A linear map depending on that direction kills its term exactly and tends to the original coordinate projection. This argument tolerates unbounded weights.

## Reproduce it

Use Python 3.11 or later and Lean 4.37.1. From this directory run

```sh
python3 -B Verification/check_record.py
cd Lean
lake exe cache get
python3 -B verify.py --fresh
```

Read the [verification guide](Verification/README.md) for the build flags, dependency checks, audit coverage and trust assumptions. The [certificate](TR10/Certificate/README.md) also provides exact entry queries. For a check from the compressed array alone, run `python3 -B TR10/Sparse/minor.py` from this directory.

To compile the paper, change to [TR10/Paper](TR10/Paper) and run `pdflatex -no-shell-escape tr10.tex` three times. The source includes the certificate checker from the neighboring directory and the positive results from [low-rank.tex](TR10/Paper/low-rank.tex).

## Relation to earlier work

The main rank separation has a direct proof. The finite dictionary result additionally uses Proposition 7.1 of Minrui Xu and Zemao Wang, [*Structural Competition in Computation*](https://doi.org/10.5281/zenodo.25578336), and the companion Lean library. It gives a finite collection of ordinary dictionaries of 9215 directions whose uniform error is below that of every finite collection of power dictionaries with the same number of directions per dictionary. The [dependency audit](Verification/axioms.txt) traces the use of `StructureCompetition.tendsto_W_atTop`, `W_inf_le_W` and `RealProjection.Control.lift`.

Appendix C proves equality up to the order by analyzing the differential of evaluation on a limiting span. [Pullagurla, 23 December 2026](https://doi.org/10.5281/zenodo.25544780) reports a stronger numerical range through the order plus two. This appendix records the argument and formalization, with its own hypotheses stated separately.

OpenAI models assisted with the mathematics, writing, code and review. The linked reports describe AI source checks. Independent human review is welcome.
