# The complete high projection at 32 and 44 and the shape of a possible gap

Use [PLANE-GAPS](PLANE-GAPS.md). A high block consists of degrees $5,\ldots,n$ in ordinary coordinates. A general high block means outside a proper real algebraic set, with leading coefficient nonzero. Equivalently we can prescribe the monic centered normalization and use degrees $5,\ldots,n-2$ there. Put $A=Y_4,B=Y_3$ after centering.

**Theorem.** At 44 a general high block admits **only horizontal second-gate readout directions**, even taking the full real closure before fixing the block. Any nonempty full gap at such a block is a finite union of whole strips
$$
                       A\in\mathbb R,\qquad b_-<B<b_+ .
$$
Both endpoints are finite, and a nonempty strip persists with a smaller fixed interval on an open neighborhood of high blocks. The result at 32 is different. Every nonhorizontal line at a general high block must come from one of two histories or its limits. Both supply actual tilted lines over nonempty open sets of high blocks. The exceptional words, writing products as sums of operand degrees, are
$$
 \begin{array}{c|cccccc}
  &2&4&6&\text{fourth}&16&32\\ \hline
  &1+1&2+2&4+2&6+6&12+4&16+16\\
  &1+1&2+2&4+2&6+4&10+6&16+16 .
 \end{array}                                                       \tag{1}
$$
Each word has codimension exactly one. Neither can on its own close a nonempty open gap of the dominant histories. We do not know whether any actual open gap exists.

## 1. One extra dimension of loss

For a fixed history, a true high block has an affine family of outputs of dimension at least four over it. We can vary the quadratic and lower terms, and the second effective gate independently. Thus for a history to be dense in the algebraic sense on the $n-4$ high coordinates its total output dimension must be at least $n$. The same argument applies for a high projection with nonempty real interior. Histories with smaller total dimension contribute only on a proper algebraic set of high blocks, including after taking closure. No full-rank test is needed to omit them.

Use the prefix prices of [BELLMAN §§1–2](BELLMAN.md). Those are bounds for all flags with the stated pivots, by counting coefficients over a field or bounding fiber dimensions. For $m$ effective products the dimension is at most
$$
                       m^2+2-\ell-h ,
$$
where $\ell$ is the total recorded loss and $h$ counts final pivots above the requested degree. Thus require $\ell+h\le m^2+2-n$. This adds exactly **one unit** to the usual limit in [SYNTHESIS](SYNTHESIS.md). Shorter programs have dimension at most $(m-1)^2+2<n$. If the last pivot is greater than $n$ it drops out of every degree-$n$ output, also giving a shorter program. We do allow an older pivot above $n$ and a last pivot below $n$. No monotonicity of the sequence of pivot degrees is imposed.

The finite recursion in [high_readouts.py](high_readouts.py) starts at $D=\{1\}$ and adds each possible fresh pivot returned by the price inequalities. Prune only for the preceding loss limit and for $\max(D) 2^{\text{remaining}}<n$. Keep the ending if $n$ is a pivot and the last pivot is at most $n$. The entire list before the next test has 21 words for 32 and 13 for 44. These numbers are upper lists and do not count actual dominant histories.

## 2. A rule propagating the common center, including cancellations

First translate to make the second effective quartic centered. Every word surviving §1 has this quartic. Mark a degree as good when the following test proves that every monic vector of that degree has next coefficient zero. Start with just the quartic marked. When adding $z$ remove the mark of $z+1$ if present. Never mark $z$ if $z-1$ is already present.

For a fresh product sum $z=a+b$ mark $z$ if $a,b$ are marked. For a repeated sum first supplied directly by the same pair, subtract the two actual monic products. For factors $U,V$ and $U',V'$ of the corresponding degrees, use
$$
                 UV-U'V'=(U-U')V+U'(V-V').
$$
Let $x<a,y<b$ be the largest old lower degrees, including zero. If $a,b$ are marked, the first summand is harmless for marking $z$ whenever $x+b\le z-2$, or $x+b=z$ and $x$ is marked. In the latter case a difference of degree below $x$ has degree at most $x-2$ since marked pivots lack a predecessor one unit lower. Use the same rule on $a+y$ for the second summand. These tests guarantee that no term of degree above $z$ remains and the coefficient at $z-1$ is zero. Old readouts of smaller degree cannot change that row. All untested cases are allowed to remain unmarked. Each assertion concerns the actual old spaces, so it also applies to reduced bases.

At 44 all thirteen words mark the final degree. At 32 eighteen of the twenty-one mark it. For a marked final degree the original quartic tilt $t$ satisfies
$$
                       t=\frac{4Y_{n-1}}{nY_n}.
$$
This follows by undoing the translation, and persists in any limit at nonzero leading coefficient. It also describes the free shear in [FIFTH-SLICE §1](FIFTH-SLICE.md).

Two of the three unmarked words at 32 are (1). The third ends $6+2,8+8,16+16$. By the root lemma of [SYNTHESIS §1](SYNTHESIS.md) the residue of its monic square root vanishes, since pivot 8 lacks a preceding 7. This is already a nonzero condition on the high projection, using degrees $15,\ldots,32$ only. It is therefore discarded at a general high block.

For the two words (1) the [replay](high-readouts-replay.txt) computes the differential on rows $5,\ldots,32$ by exact polynomial arithmetic modulo 127. Both ranks are 28 and the tilt differs from the final center at the witness. These tests certify real submersions by lifting the integer coordinates. Four independent low readouts give total rank at least 32. The upper bound is 32 by §1 or the nondominance in SYNTHESIS. This proves both the necessity of keeping these two words on the high projection and the asserted codimensions. The implementation uses Python with python-flint. A separate [standard-library check](high_readouts_cross.py) recomputes the prices by testing each truncation degree directly and checks all lower pivot candidates in the center propagation. Reverse differentiation at other integer inputs gives the same two high ranks modulo 1009 and tilt numerators $-14$.

## 3. Uniform strips and a sharper seventh-budget comparison

Take high blocks outside the closed proper algebraic exceptions in §1 and §2. At 44, every point in the full closed image at such a block belongs to a whole horizontal line. Indeed, for converging outputs take a subsequence with the same history. Its second direction converges after centering, and the low readouts can be changed on the approximants. The actual input parameters need not converge. The missing cubic entries thus form an open semialgebraic subset of the real line and both tails are attained by [CUBIC-LINE](CUBIC-LINE.md). A compact subinterval of an omitted interval at $A=0$ persists for nearby high blocks by closedness and compactness. Stay off the same exceptional locus. The omission then holds simultaneously for all real $A$, which proves the strip assertion. At 32 the two extra histories each have a section of dimension at most one for general high blocks. The polynomial line argument of PLANE-GAPS shows that they add at most finitely many whole lines. Even these lines can be ignored for detecting whether some open gap exists, but the vertical positions of individual targets within the gap require care.

For the full degree-44 error on the fivefold-root section we obtain
$$
                   \mathcal E_{44}\le C(e_{44}^{[5]})^{2/41}.       \tag{2}
$$
Indeed use the union of the thirteen closed images from §1 in place of the dominant union in [FIFTH-SLICE §§1–2](FIFTH-SLICE.md). It is stable under the quartic shear and the same affine changes. Equation (4) there gives a point of bounded norm in $S_{44}$ at distance at least $\rho=c\mathcal E_{44}^{41/2}$ from that union. The other histories have high blocks in a fixed proper algebraic set. On the section the high-block projection is an isometry onto the full high space. A subball of radius $c'\rho$ in the relative half-radius ball therefore avoids the exceptional high blocks, by the polynomial norm argument of [SEVEN-COMPETITION §1](SEVEN-COMPETITION.md). Its center is at least $c'\rho$ from every exceptional approximant even in ambient norm. This proves (2).

The same conclusion for this **specific** high-block proof at 32 would require controlling the two genuine tilted families (1). The general estimate of FIFTH-SLICE already handles them by a different argument. Neither (2) nor the uniform strips establish an implication between the errors at distinct budgets.
