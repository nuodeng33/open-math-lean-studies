# TR-19 independent AI source review

26 December 2026 · Scope, quantifiers and exact determination

I compared the supplied upstream TR-19 statement with the frozen Lean 4.37.1 sources. I verified all 274 entries in `sources.sha256`. Its SHA-256 digest is `f8d455fcc0bb079cfb389360cc78511be1a98fa9aa7e73ec47d0028cec7bf5cb`.

**Finding.** I found a uniform finite rule for the sharp constant in every requested format. The output represents $\tau^2$ by a nonzero integer polynomial and a rational interval containing a unique real root $s$ strictly between positive endpoints. The answer is $\sqrt{s}$. I count this as exact determination under the wording of TR-19, which specifies neither a closed form nor a complexity bound.

## Norms and quantifiers

`Model.lean` uses all real arrays, sums every squared entry once, and takes the absolute contraction over independently normalized real vectors. Compactness gives the spectral maximum. Homogeneity reduces minimization over nonzero tensors to the Frobenius unit sphere. In `Answer.lean`, `answer` states both the attained minimum and the greatest valid constant. In `entrywise`, for every tensor $T$, including zero, some unit input tuple gives absolute contraction at least $\sqrt{s}\,\|T\|_F$. Conversely, for one fixed Frobenius-unit tensor, every unit input tuple gives absolute contraction at most $\sqrt{s}$, with equality for some tuple. The hypotheses cover all nondecreasing dimensions at least two and all orders at least three.

## Dependence on the dimensions

I traced `solve` through `Effective.dispatch` and `Effective.arithmetic`. A successful shortcut gives $mX-1$ with $m>0$. The general branch works independently for positive dimensions. `valid_projection` discharges the intermediate `ValidBound` hypothesis. In `Formula.lean`, elimination handles the universal input block inside the existential tensor block. The resulting threshold set is $[\tau^2,\infty)$. Local sign stability forces a nonzero projected polynomial to vanish at that endpoint. `project_bound` and `ratio_root` give explicit degree and coefficient bounds.

The computation multiplies all nonzero polynomials in that finite box. The proof considers pairs of factors and roots $x,y$ of their product. Projecting $z(x-y)=1$ and applying a Cauchy root bound gives a uniform bound on $|z|$. Its reciprocal supplies a rational root separation $\delta$. The factor $X$ also ensures separation from zero. The normalized integer grid has positive denominators. Rounding the minimizing tensor and, separately, the maximizing inputs gives a two-sided error strictly below $\delta/2$ at the chosen resolution. In `enumerate_correct`, a single rational grid value selects an interval of width $\delta$. Repeated roots cause no ambiguity. The real extrema and root tests enter the proof. The output calculation uses only the dimensions and needs no oracle for roots or gaps.

## Checks and limits

I independently transcribed the shortcut tests and counted zero-XOR tuples for ordered sides from two to eight. The shortcut integers matched the counts for all 84 triples and 206 of 210 quadruples. The remaining four triggered the general branch. This checks arithmetic consistency only.

For $(5,5,5,5)$, `Examples.arithmetic_branch` establishes branch selection. The first bound for input elimination uses `splitBound` at index $2(625+20+4+6)=1310$. That integer alone requires over $10^{600}$ bits since $b_0=1$ and $b_{j+1}\ge 2b_j^3$. `Query.lean` skips general enumeration.

A source scan found no explicit project axioms or admitted proofs. I did not run Lean or its axiom audit, evaluate the general branch, independently verify every geometric shortcut, or assess historical priority.
