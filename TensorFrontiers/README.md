# Exact best rank-one approximation ratios for real tensors

**Minrui Xu** · [ORCID 0009-0004-9123-7093](https://orcid.org/0009-0004-9123-7093)

[Clopen v1](https://clopen.solutions/submissions/exact-best-rank-one-approximation-ratios-for-real-tensors/v1/) · [Zenodo v1](https://doi.org/10.5281/zenodo.25659620) · [Files and checksums](Publication/README.md) · [OpenProblemsInNLA #485](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/485)

[Preprint](TR19/Paper/tr19.pdf) · [LaTeX](TR19/Paper/tr19.tex) · [Lean theorem](Lean/TensorFrontiers/TR19/Answer.lean) · [Verification](Verification/README.md) · [Small formats](Verification/small-table.txt) · [Proof details and finite checks](Verification/reader-notes.md)

## The all-formats result

[TR-19](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/948b4acd40fdc5ff849adb5a64266d2e43eb4f77/tensor-computations/TR-19/README.md), also [OP-00131](https://clopen.solutions/OP-00131/), asks for the exact minimum of the spectral-to-Frobenius norm ratio over nonzero real tensors for every order $d\ge3$ and every list $2\le n_1\le\cdots\le n_d$.

The answer is an algebraic number specified by finite arithmetic. Given the dimensions, `solve` returns a list of integers, in increasing order of exponent, and two rational numbers $0<L<U$. The polynomial $P$ defined by the list is nonzero. It has exactly one real root $s$ in $[L,U]$, with $L<s<U$. Then

$$
 \tau(n_1,\ldots,n_d)=\sqrt{s}.
$$

The proof gives the uniform lower inequality and a Frobenius-unit tensor attaining the bound. The code computing the data uses no optimization or root oracle. The proof uses elimination of real variables, explicit bounds on degrees and coefficient sizes, a separation argument for distinct roots and a finite rational grid.

**Computational scope.** This is a finite rule with very large worst-case size bounds. For the format $(5,5,5,5)$, an early intermediate integer of the general branch alone needs more than $10^{600}$ bits. We did not run this enumeration. The driver deliberately skips it. A practical formula for every dimension would be a further result.

## Direct formulas and computations

Put $M=1/\tau^2$. For three ordered sides $2\le a\le b\le c$ with $a\le4$ or $c\le8$, one has

$$
 M(a,b,c)=\#\{(i,j):0\le i<a,\ 0\le j<b,\ i\mathbin{\mathrm{XOR}}j<c\}.
$$

The three-mode results include an additional periodic family for $a\le8$. The four-mode formula counts zero-XOR tuples. In the box from two through eight the direct formulas cover all 84 ordered triples and 206 of 210 ordered quadruples. The six improvements over the elementary four-mode slicing bound give $29,41,43,46,50,134$. See [the full run](Verification/small-table.txt) and [examples involving large dimensions](Verification/examples.txt).

| Format | Proved interval for $M$ from the construction and slicing |
|---|---|
| $5,5,5,5$ | $[89,95]$ |
| $5,5,5,6$ | $[101,105]$ |
| $5,5,5,7$ | $[113,115]$ |
| $5,5,6,6$ | $[118,120]$ |

These are the four remaining cases for the small four-mode XOR formula. The intervals alone do not determine the ratios. All four fall under the general algebraic rule. No assertion that $M$ must be an integer is used.

For odd $p>1$ the bound $M(k,p,p)\le k(p-1)+1$ is sharp exactly when $k\le\max(\rho(p-1),\rho(p+1))$, with $\rho$ the Hurwitz–Radon function. There are also exact sharpness criteria for additional modes and strict finite-budget comparisons for dictionaries of rank-one lines.

## Check the formal statements

All declarations below are relative to `TensorFrontiers.TR19`.

| Mathematical assertion | Source and declaration |
|---|---|
| Complete formulation using entry sums, unit vectors, Horner evaluation and the two sharp inequalities | [Answer.lean](Lean/TensorFrontiers/TR19/Answer.lean) · `entrywise` |
| Attained minimum and greatest uniform constant | [Answer.lean](Lean/TensorFrontiers/TR19/Answer.lean) · `answer` |
| Total arithmetic fallback using integer lists and rational endpoints | [Arithmetic.lean](Lean/TensorFrontiers/TR19/Effective/Arithmetic.lean) · `Effective.arithmetic_correct` |
| Isolation from the actual projected family | [Certificate.lean](Lean/TensorFrontiers/TR19/Isolation/Certificate.lean) · `Isolation.tr19` |
| Three-mode formulas | [Answer.lean](Lean/TensorFrontiers/TR19/Small/Answer.lean) and [Periodic.lean](Lean/TensorFrontiers/TR19/Small/Periodic.lean) |
| Four-mode formula | [Table.lean](Lean/TensorFrontiers/TR19/Xor/Table.lean) · `Xor.table` |
| Simultaneous zero theorem | [Sphere.lean](Lean/TensorFrontiers/TR19/Hopf/Many/Sphere.lean) · `Hopf.Many.zero_property` |
| Odd square slices and higher orders | [OddCriterion.lean](Lean/TensorFrontiers/TR19/OddCriterion.lean) and [Reduction.lean](Lean/TensorFrontiers/TR19/Reduction.lean) |
| Dictionary thresholds, strictness and convergence | [Competition.lean](Lean/TensorFrontiers/TR19/Competition.lean) · `competition` |

## Reproduce the results

Use Python 3.11 or later and Lean 4.37.1. From this directory run

```sh
python3 -B Verification/check_record.py
cd Lean
lake exe cache get
python3 -B verify.py --fresh
```

The verifier compiles in a new location, audits the project declarations, runs the driver, checks its small-format table by a separate enumeration, replays the local modules and replays from an empty kernel environment. See the [guide](Verification/README.md) for prerequisites and exact scope. To query the fast path separately in a normal Lake build, run these commands in `Lean`.

```sh
lake build
lake env lean --run Query.lean 5 5 5
lake env lean --run Query.lean 5 5 6 7
lake env lean --run Query.lean --small
```

Compile the manuscript with three runs of `pdflatex -no-shell-escape tr19.tex` from [TR19/Paper](TR19/Paper).

## Connection with the monograph

The work uses [*Structural Competition in Computation*](https://doi.org/10.5281/zenodo.25578336) by Minrui Xu and Zemao Wang and its companion library.

- The binary-mode classification of Theorem 9.1 supplies the structure of the extremal planes in the odd square slice argument.
- The real projection library supplies `StructureCompetition.RealProjection.Control.lift` in the proof of the all-formats result.
- Proposition 7.1 gives convergence of finite menus to the unrestricted approximation error.

The [proof dependency report](Verification/axioms.txt) traces these uses through the theorem bodies. The manuscript also discusses earlier work on real root elimination, restricted octonion products, skew matrices and odd maps on sphere products.

OpenAI models assisted with derivations, writing, checking and code. The accompanying reports are AI source reviews. Independent human review is welcome.
