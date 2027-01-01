# TR-19: exact best rank-one approximation ratios for real tensors (Palomar adaptation)

Original preprint: https://doi.org/10.5281/zenodo.25659620 (Minrui Xu)
Original question: https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/948b4acd40fdc5ff849adb5a64266d2e43eb4f77/tensor-computations/TR-19
Original fixed source: nuodeng33/open-math-lean-studies @ 5a64c8609e4ea1d3e6c877152539b670daa7e941; author report af7604dce5aae054518df6bce046b079e877c9d4; proof build revision 92d1e60703e638c4e5b4d7116225c2938e44863c.

## Which inputs are certified?

**Sort the side lengths into nondecreasing order before calling [`solve`](statement/TR19PalomarChallenge.lean#L320).** Both general results concern real tensors of order $d\ge 3$ with $2\le n_1\le\cdots\le n_d$. When keeping track of tensor entries, permute the modes to follow the same order. A side of length one lies outside the two statements. The program uses the positions of the dimensions and does no sorting.

For example, the sorted input $(2,4,9)$ takes the first branch of [`quick`](statement/TR19PalomarChallenge.lean#L261) because $2\cdot4\le9$. It returns the linear polynomial $8s-1$, whose root is $1/8$. For the unsorted input $(4,9,2)$ that branch fails. The triple shortcut uses truncated natural subtraction, so the gap is zero and the count is $32+1=33$. Its polynomial $33s-1$ has root $1/33$ and gives no certified value for this format.

## What the five statements establish

The Frobenius norm is the square root of the sum of the squared entries. The spectral norm is the supremum of the absolute contraction against one Euclidean unit vector in each mode. Write $\tau$ for the infimum of the spectral norm divided by the Frobenius norm over nonzero real tensors in the format. The [Comparator](comparator.tr19.json) selects the following names in `Palomar.TR19`.

1. [`palomar_answer`](statement/TR19PalomarChallenge.lean#L325) proves that the output decodes to a nonzero integer polynomial and a closed interval with positive rational endpoints. There is exactly one real root $s$ in the interval, strictly between its endpoints, and $s=\tau^2$. Its positive square root is the **attained minimum** of the ratio and the largest constant $C$ for which every tensor satisfies $C\lVert T\rVert_F\le\lVert T\rVert_{\mathrm{spec}}$. Some tensor of Frobenius norm one realizes equality.
2. [`palomar_entrywise`](statement/TR19PalomarChallenge.lean#L334) spells out sharpness using entries. For every tensor $T$, some choice of unit input vectors makes the absolute contraction at least $\sqrt{s}\lVert T\rVert_F$. Conversely, one tensor $U$ of Frobenius norm one has absolute contraction at most $\sqrt{s}$ for **every** choice of unit vectors, with equality for some choice. Here $s$ is the unique interval root obtained by evaluating the returned coefficient list.
3. [`Small.palomar_exact_three`](statement/TR19PalomarChallenge.lean#L352) gives $\tau=1/\sqrt{S(a,b,c)}$ for every $2\le a\le b\le c\le8$. The [score](statement/TR19PalomarChallenge.lean#L69) $S(a,b,c)$ counts pairs of zero-based indices $0\le i<a$, $0\le j<b$ whose **bitwise exclusive OR** $i\mathbin{\mathrm{xor}}j$ is less than $c$.
4. [`Small.palomar_periodic`](statement/TR19PalomarChallenge.lean#L355) gives the same score formula for $2\le a\le b\le c$ with $a\le8$ and the residue and gap test below. The larger two sides have no fixed upper bound.
5. [`Xor.palomar_table`](statement/TR19PalomarChallenge.lean#L360) gives $\tau=1/\sqrt{N}$ for 206 of the 210 nondecreasing quadruples $2\le a\le b\le c\le d\le8$. Count the zero-based index quadruples whose low three bits have XOR zero to obtain $N$. The [four omissions](statement/TR19PalomarChallenge.lean#L101) are $(5,5,5,5)$, $(5,5,5,6)$, $(5,5,5,7)$ and $(5,5,6,6)$. Both general results apply to all four.

### Which triples pass the periodic test?

Let $r$ be the remainder of $b$ upon division by eight, let $g=c-b$ and put $t=\min(8,r+g)$. For the sorted triples with $2\le a\le8$ in item 4, [`Small.regular`](statement/TR19PalomarChallenge.lean#L83) means **at least one** of the following holds.

- $a\le4$.
- $r\le1$ or $r\ge6$.
- $t\ge7$.
- $r=2$ and $t=2$.
- $a\le6$ and either $r=2$ with $t\ge5$, or $r=3$ with $t=6$. The restriction on $a$ applies to both alternatives.

The block size is eight because $i<a\le8$, so XOR with $i$ changes only the low three bits of $j$. In each complete block of eight consecutive indices starting at a multiple of eight, every result stays inside that block and is below $c$. The last partial block has $r$ indices, and its low bits must give a result below $t$. This yields the [short count](statement/TR19PalomarChallenge.lean#L72)

$$
S(a,b,c)=8a\lfloor b/8\rfloor+S(a,r,t).
$$

For $(8,10,11)$ one has $r=2$ and $t=3$. None of the five alternatives holds. The count is still defined, but the periodic theorem gives no value for the ratio here. The general polynomial and interval theorem still applies.

The executable rule has shortcuts and a finite arithmetic fallback. This package makes no claim of evaluating its general enumeration, of practical running time, or of a reciprocal square-root formula in every format. The five claims are the selected scope. Independent human peer review is not claimed.

## Proof and source checks

The standalone independent Challenge contains the entire concrete original computational specification, with exactly five intentional theorem holes. The proof-only Core has the identical definition-producing prefix in the independent Palomar.TR19 namespace. The original-algorithm bridge proves every concrete model and executable definition equivalent to the preserved original, including the complete returned polynomial, interval, and identified root. The actual five named wrappers consume the original exact results, without weakening the model or quantifiers.

All 241 necessary original source files are byte-identical to the pinned original source. The local strict proof closure (244 modules = 241 original + Core, Bridge, Solution) passed Lean 4.37.1 trust=0 warnings-as-errors and independent fresh kernel replay; all 244 project object hashes before/after matched. All five endpoint axiom reports and 59 bridge theorem axiom audits depend on only the standard three axioms or fewer. The isolated stock Lean Lake.Check.compareAt type and concrete-definition dependency comparison passed for 13,563 constants, zero mismatches; this is separate from the full official mechanical Comparator/preflight. Fixed Mathlib and its eight transitive Git packages are pinned in lake-manifest.json. All 245 Lean source files, including Challenge, correspond exactly to the locally verified candidate source.

The responsible author authorized this exact isolated Lean code closure and adapter under Apache-2.0. The original article and unrelated repository content retain their original licenses.
