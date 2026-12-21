# Recovering the extremal degree and the surviving histories together

For $m=1,\ldots,11$ the following procedure finds the algebraic boundary
from scratch. It uses the actual registers as a filtration for the upper
bound, and extracts real multiplication programs from surviving paths.
There is no input list of target degrees or circuit words. At six, seven
and eleven products it also classifies **all** histories that can be
dominant at the boundary, up to swapping operands. At six these are
exactly the A, B and C endings found in the degree-32 project.

The method applies at other budgets with a one-sided stopping rule.
If the upper and constructive tests do not meet, the remaining candidates
are unresolved. It does not presume that an extremal price can be attained
or that an open real image is dense.

## 1. A root obstruction common to several histories

Work in characteristic zero. Suppose at a cut the entire space is
$E+\langle H\rangle$, where E has maximum degree $e\ge 2$, contains 1,
has no pivot $e-1$, and H is a monic product of two monic degree-e
elements of E. Put $h=2e$. Define the increasing filtration
$$
 \mathcal F_j=\sum_{i=0}^j H^{j-i} E^i ,
$$
where powers of spaces mean spans of products and $E^0$ consists of
constants. It satisfies $\mathcal F_j\mathcal F_k\subseteq\mathcal F_{j+k}$.

**Root lemma.** If monic $Y\in\mathcal F_n$ has degree $nh$ with $n>1$,
the coefficient of $X^{-1}$ in its monic formal $n$-th root at infinity
vanishes. This is a proper equation on the target alone.

Translate the variable so that every element of E has zero coefficient
at $e-1$. This works because the subspace below the top degree ends
at most at $e-2$. Then $H_{h-1}=0$. Write
$Y=H^n+\sum_{i=1}^n H^{n-i}U_i$ with $U_i\in E^i$. In the binomial
series for the root the first correction $U_1/n$ is polynomial.
The terms of total index two have the form $H^{-1}V$ with $V\in E^2$,
so their $X^{-1}$ coefficient vanishes as well. All terms of larger
total index $j$ have degree at most $(1-j)h+je=(2-j)e\le-2$.
The residue is unchanged by translation, as is seen on individual
Laurent monomials. In the original target coordinates the residue
contains $Y_{nh-h-1}/n$ plus terms in strictly higher coefficients.
This proves properness. For a nonmonic target divide by its leading
coefficient and clear denominators.

There is a test using only a path of triples $(a,b,z)$ of operand
degrees and new pivots. Start with weight one on the positive pivots
through the cut. At a later gate store the new vector after eliminating
only the old pivots above z. Give it weight
$$
 \max\left\{
 \max_{d\le a}w(d)+\max_{d\le b}w(d),\
 \max_{z<d\le a+b}w(d)
 \right\},                                                       \tag{1}
$$
using zero for an empty maximum and assigning weight zero to constants.
Indeed the raw product lies at the first level shown, and only old
vectors in the second range can be subtracted. All weights are upper
bounds for filtration levels. To apply the root lemma require
$r=nh$ and $w(d)\le n$ for all final pivots $d\le r$. No higher pivot
can occur in a degree-$r$ readout. The argument permits arbitrarily
large intermediate degrees.

## 2. Recovering programs from the upper graph

Let $U_m=\min(2^m,m^2+1)$. At successive integer losses $s=0,1,\ldots$
test the thresholds $U_m-s$ jointly for the remaining budgets by the
[degree-set recurrence and reverse cut](BELLMAN.md). A terminal state
records the source set, its last transition and the requested degree.
The cheapest stored prefix is used only to identify that source set.

For a retained terminal transition undo the forward merging. Starting
with loss allowance $m^2+1-r-h_{>}-\ell_{\rm last}$, where $h_{>}$ is
the number of pivots above r, try deleting each possible last-added
pivot $w\ne1$ from the source set. Reinsert it by every edge of the
one-step rules, subtracting its loss, and continue recursively.
Memoize by degree set and allowance. The $i$-th positive pivot in
increasing order, indexed from zero, is at most $2^i$ since the first
$i$ products already furnish $i+1$ such pivots. This gives a safe
early exit. The recursion may reinstate paths that would fail a more
specific suffix test. It never loses a possible dominant history.
Remove paths excluded by (1).

On the remaining paths try the free-parameter construction of
[BELLMAN §5](BELLMAN.md#5-paired-lower-witnesses). Require that each
label actually match the proposed transition. On repetition the old
head must have been made by the same pair, and the new pivot must be
the largest permitted by cancelling the common leading product. When
this label is fresh, its leading coefficient is generically nonzero.
Indeed at least one factor has a freely variable lower coordinate
giving this label when multiplied by the opposite head. Its multiplier
is the product of two nonzero leading coefficients. The induction
starts with $X$. Thus the open leading-coefficient conditions hold
simultaneously with any nonzero Jacobian minor, even if measured at
different points. A full coefficient Jacobian at one specialization
modulo a prime larger than r certifies a real open set. Failure of a
minor never certifies exclusion.

At the first level with a path remaining, one such minor suffices to
certify the maximum. Each larger degree has already failed the
necessary conditions. The search treats an exact number of irredundant
products with last added pivot at most r. A shortest program must have
this property. Strict increase of the returned maxima, checked at the
end, excludes any contribution at or above these maxima from shorter
programs by induction. In particular this also deals with redundant
gates. The two smallest budgets can equivalently be settled at once
by the doubling bound and their displayed witnesses.

## 3. Results and exactly where classification stops

Run `python -B synthesize.py`, optionally with `--show` for every
surviving triple sequence. The default uses the elementary growth
estimate. Running again with `--jump` uses the [terminal refinement](BELLMAN-JUMP.md)
and yields the same counts. The lower test uses seed 1 and prime 127
for all budgets. See the [two runs](synthesis-replay.txt) and the
[separate fixed-witness check](bellman-replay.txt).

| Products | $d_{\rm alg}$ | Last transitions | Paths restored | After root lemma | Certified dominant |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 1 | 1 | 1 | 1 |
| 2 | 4 | 1 | 1 | 1 | 1 |
| 3 | 8 | 1 | 1 | 1 | 1 |
| 4 | 12 | 3 | 3 | 3 | 3 |
| 5 | 20 | 5 | 5 | 5 | 5 |
| 6 | 32 | 4 | 6 | 3 | 3 |
| 7 | 44 | 1 | 1 | 1 | 1 |
| 8 | 56 | 38 | 58 | 57 | 23 |
| 9 | 72 | 16 | 20 | 18 | 7 |
| 10 | 88 | 67 | 176 | 176 | 10 |
| 11 | 108 | 2 | 2 | 2 | 2 |

The original lower test in this table only constructs the direct
histories. The [complete analysis at eight](EIGHT-FLAGS.md)
excludes 25 of the 57 and certifies 9 more, giving 32 in total.

At six all paths start with $2,4,8$ by successive doublings.
Three tails are
$$
 \begin{array}{c}
 (8,8,16),(16,8,24),(24,8,32),\\
 (8,8,16),(8,8,12),(16,16,32),\\
 (8,8,16),(8,4,12),(16,16,32).
 \end{array}
$$
They all end at weight four with $h=8$. Hence they lie on the
same [fourth-root hypersurface](../degree32/function-field-abc/DIRECT-MF-19/QUARTER-JUMP.md).
That hypersurface can be important for closures despite having no
interior. The other three all next use $(8,4,12)$ and end with
$$
 A:\ (12,4,16),(16,16,32),\qquad
 B:\ (12,8,20),(20,12,32),\qquad
 C:\ (12,12,24),(24,8,32).
$$
At seven the common four-gate prefix is followed by
$(12,12,24),(12,12,20),(24,20,44)$, as in [SEVEN-FLAG](SEVEN-FLAG.md).

At eleven the two histories have the following first six triples.
$$
 \begin{aligned}
 I:\ & (1,1,2),(2,2,4),(4,4,8),(8,1,9),(9,9,18),(9,9,17),\\
 II:\ & (1,1,2),(2,2,4),(4,2,6),(6,6,12),(12,6,18),(12,6,16).
 \end{aligned}
$$
With $c=1,2$ respectively, both then have
$$
 (18,18,36),(18,18,36-c),(36,36,72),(36,36,72-c),(72,36,108).
$$
All repeated pairs in these histories attain their maximal new
labels. Each result about histories concerns generic coefficient
vectors. There are finitely many histories at each fixed budget, so
all discarded histories together are contained in a proper algebraic
set. For six, seven and eleven the density problem therefore reduces
to the union of exactly the displayed histories. **It remains a
question about their joint real image.** No assumption about equality
of the algebraic and real maxima enters the search.

The code [synthesize.py](synthesize.py) accepts optional positive
budget, prime and state-cap arguments. It can terminate without an
answer, including when a cap is reached. The path restoration is not
claimed to have polynomial complexity.
