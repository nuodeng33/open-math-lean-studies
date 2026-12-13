# O1 — a seven-fourths conditional overhead bound

Use the original aligned PA hypotheses of
[the signed suffix assembly](SIGNED-SUFFIX-BOUND.md#3-from-the-jobs-to-a-proof-length-estimate),
including the finite-slot proof templates, actual all-tautologies
rule, literal string abbreviations and fixed-width aligned coding.
For the [pooled arithmetic](POOLED-PATH-CHECKS.md) use the
rectangular matrix upper bound specified below. Set
$m=\Theta((k+2)/\log_2(k+4))$ after packing and
$L=\lceil\log_2(m+2)\rceil$.

**Theorem.** Under those hypotheses the written proof cost is
\[
       F(k,n)=O\big((k+2)^{7/4}\log_2^{17/4}(k+4)\big)
                                                               \tag{1}
\]
uniformly in the sentence-length limit $n$. The same bound
holds with $k$ replaced by the last available reflection
price $R(k,n)$. This remains an upper bound with a gap to
the lower comparison, conditional on the specified PA
implementation. It is not a compilation of those templates.

The earlier [two-round argument](REPRESENTATIVE-DESCENTS.md)
relied on a strict power saving in the number of representatives
in the first round. At the parameters of (1) the power saving
there is zero. We use geometric thinning over logarithmically
many rounds, retaining a single adaptive pool and a bounded
number of arithmetic proof families.

## 1. A pool with a quarter power of requests

Write $N=\Theta(m)$ for the padded order of the degree-reduced
graph. For the [spectral verifier](SPECTRAL-PATH-COUNTS.md)
take
\[
  H=\lceil N^{3/8}\rceil,\qquad d,s=O(N^{5/8}),\qquad
                  G=O(N^{1/4} L)
\]
where $G$ is the number of requests. These are dimensions
of the same two correction systems for all requests. The
normalization and bit bounds apply with $H\gg\log N$,
$d=O(N/H)$, $\sum_j t_j=O(N)$ as in
[the pooled version](POOLED-PATH-CHECKS.md#1-checking-many-calls-on-one-graph).

The only new external multiplication input is the upper
bound in OpenAI's
[rectangular exponent theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L48-L62)
over the rational field. See also the
[model and statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/107.md).
For the dimension weights $1,p,p$ with $p=5/8$, in any order,
the required arithmetic exponent is at most
\[
        1+p+\frac{((1+p)p-p)^2}{4p^2}
                          =1+p+p^2/4=441/256<7/4.             \tag{2}
\]
We use no lower bound on matrix multiplication. The cited
theorem is an external input. This repository does not
rebuild its Lean dependencies.

Indeed the pooled digit products have dimensions
$N,d,O(GH)$ in some order. Split the $O(GH)$ dimension
into $O(L)$ pieces of length $O(N^{5/8})$, adding the
answers if splitting the summation coordinate. Apply
[the fixed rational block argument](RECTANGULAR-DIGIT-PRODUCTS.md#1-the-external-matrix-input-and-bit-costs)
to (2). To be explicit, take a large fixed base $b$
which is an eighth power. A division-free arithmetic
program for sizes $b,b^{5/8},b^{5/8}$ yields a rational
bilinear algorithm by keeping bidegrees through $(1,1)$.
Only the two cross products at a multiplication wind up
as new products of linear forms. The constant overhead
fits the strict exponent gap. Choose a padded rank strictly
between $b^{13/8}$ and $b^{7/4}$, clear the fixed
denominators and recurse on this same format. At depth
$O(\log N)$ the input, linear combinations, outputs and
exact scaling factors use $O(\log N)$ bits because the
digit inputs are bounded and each level has fixed integral
coefficients. The additions at one level of each subproblem
are linear in the size of its largest array up to a constant.
Thus Boolean operations including all logarithmic factors
fit $o(N^{7/4})$. No fast algorithm over approximate reals
or scalar-cost assumption for long integers is used.

For clarity the remaining charges in
[the scalar calculation](REPRESENTATIVE-DESCENTS.md#1-arithmetic-at-the-new-exponents)
also fit, using the same integer multiplication exponent
$1.005$ on scalar words and square block exponent $2.4$.

* The short dyadic matrix $Z$ times all $G$ input columns
  costs $O((d+G)^2 G^{.4}H^{1.005}L^2)$ gates after padding
  $G$ to order $N^{1/4}L$. Its power before logs is
  $5/4+.4/4+(3/8)(1.005)=1.726875$. The final short dot
  products are cheaper. Single-call normalizations use
  $O((d+1)^2 H^{1.005})$ up to logarithms.
* For each long term use the actual $t_j$ and disjoint
  lanes in the shifted digits. Only the two final long
  products per direction are charged at their true width.
  Since $\sum_j(t_j+H+L)=O(N)$, the balanced dyadic
  sum and long terms over all slots cost
  $O(G(N^{1.005}+NL))$. The irregular final digit has a
  separate lane. As before round once after summation.
* The short triangular checks, digit recombination and
  mask selection cost $O(GNH L^2+Nd)$, of power $13/8$
  before logs. A bounded number of generic verifiers
  and combining circuits fit the same budget.

Use [the single-slot comparison and solved-prefix induction](POOLED-PATH-CHECKS.md#2-totality-and-adaptive-calls).
In particular if the mask generator depends on earlier
answers, all proposed answers are inputs to one acyclic
generator. Every acceptance check runs on ordinary bits,
and a solved prefix in PA extends using the single-call
theorem. The Boolean test and arithmetic proof cost
$O(m^{7/4})$ in gates and units for the numerical part
plus the charge for the mask generator. The comparison
with the generic verifier is made at one arbitrary slot,
not copied $G$ times.

Set the local and near window sizes of
[the one-row checks](POOLED-PATH-CHECKS.md#3-local-guards-bracket-summaries-and-dynamic-interval-hits)
to a power of two $b_0\asymp m^{3/4}$. The local scans
cost $O(mb_0 L+m^{3/2}L)$, with $O(1+m/b_0)$ exact
groups and $O(m(1+m/b_0)L)$ wide routing. This covers
the path guards, bracket summaries and dynamic hits.
The name tests are given next.

## 2. Geometrically decreasing lists of comparisons

Use the [bands of variable width](POOLED-PATH-CHECKS.md#4-adaptive-bands-for-first-differences)
with cap $w=\lceil m^{1/4}\rceil$ on both light width
and light population. An exponent of population above
the cap constitutes its own heavy band. There are
$O(m^{3/4})$ bands. Each light opportunity has key
$(X,Y,\log_2 Q,\lfloor4(B_0-t)/Q\rfloor)$ as in the
[overlap argument](FIRST-DIFFERENCE-BANDS.md#2-descents-at-geometric-scales).
There are at most $K m w^2=O(m^{3/2})$ possible keys
over all bands. Opportunities on one descent have
distinct keys. In each key partition **all original
users** into at most three classes with common correction
\[
                         d_i-C_i.                            \tag{3}
\]
Here $d_i$ is the first discrepancy, and the base $C_i$
is either the later entrance origin or the absolute
split $B_0$, as prescribed by that class. The subscript
labels a comparison, and the base depends also on
the particular opportunity.

Pad to at most $m$ original requests. At level $t=0$
use them all without an incoming opportunity. At every
subsequent level a record denotes an original comparison
and one designated incoming opportunity on its full descent.
Maintain at most $m/2^t$ records. The designation says
which base must be saved when replaying this comparison.
Let
\[
                R_t=\lceil D\,2^t m^{1/2}L\rceil
\]
with $D$ fixed sufficiently large. Only light opportunities
**strictly after** the incoming one are eligible, or all
for the initial records.

Select keys meeting the first $R_t$ eligible opportunities
of every record with at least that many. This takes at most
$O(m^{3/2}L/R_t)$ keys by the union bound. Explicitly use
probability $\min(1,4\ln(m+2)/R_t)$ per key, so the
probability of any miss is less than $1/2$, and allow
twice the expected size. When there are no long records
take the empty selection. With $D$ large enough the number
of selected keys times three is at most $m/2^{t+1}$.
Each record stops at the first eligible selected key or
finishes at the leaves. For every occupied class at a
stop choose a representative **among the records stopping
there**, with this stop as its new incoming opportunity.
Use only those representatives at the next level, and
store a pointer for each stopping record.

Consequently the record counts halve as upper bounds.
There are $O(L)$ levels. The actual incoming prefix of a
representative is inherited from a previous record. Thus
through the current stop, or to completion, a record at
level $t$ has paid at most
\[
            \sum_{h=0}^t R_h=O(2^t m^{1/2}L)
\]
light opportunities **from the original roots**, even
if some earlier incoming designations are now ignored.
Replaying this prefix is essential for recovering its
base. Heavy bands cost one digit bit each and light
nonopportunities have zero digit. With $O(L)$-bit
instruction fields per band, a record takes at most
$O(2^t m^{3/4} L)$ bits. This bound includes the stop,
incoming designation, original roots and outgoing pointer.
For large $t$ the paid digit array can always be capped
at $O(m)$ bits, the sum of the band widths. More
explicitly keep heavy single bits separately, and use
$O(\min(m^{3/4},2^t m^{1/2}L))$ slots of $w$ bits
for the light digits. The incoming base type, path
orientation and split identifier are separate fields
from those of the outgoing stop. The whole
table at each level costs $O(m^{7/4}L)$ bits.

## 3. Evaluation and proof price

Given one initial index, follow one pointer per level.
Use a safe default record after termination. At each
level select the actual record by a one-hot read of
the whole table. Reconstruct its path from the roots
using the ordinary rounded descent with exact restarts,
and use the stopping probe only at the outgoing stop.
At the incoming opportunity save the prefix mask for
the designated base, either just before the band on
the later path, or through the designated right turn
on the earlier path. This turn is visited in the ordinary
traversal, since the incoming opportunity is earlier
than the outgoing one. Use an exact masked sum for the
saved base. These are exactly the
[two kinds of capture](REPRESENTATIVE-DESCENTS.md#3-one-arbitrary-pair).
When the record terminates, use its true discrepancy at
the final leaf as its outgoing value.

Write $B_t$ for the outgoing value (base or terminal
discrepancy) and $U_t$ for the saved incoming base
when $t>0$. Equation (3) gives the original answer as
\[
                     B_0+\sum_{t=1}^{t_*}(B_t-U_t),          \tag{4}
\]
where $t_*$ is the last visited level. In (4) the symbol
$B_0$ denotes the first record's outgoing value. Use
signed $O(m+L)$-bit arithmetic, allowing for all $O(L)$
summands. Even self-pointers between levels cause no
cycle. The first comparison is recovered without listing
any full-width class corrections.

For each level the table read costs its size up to an
$O(L)$ routing allowance. Digit positions in the selected
record may use an $O(m)$-bit packed array. Even scanning
all that array once per band at $O(L)$ gates per bit,
routing each bit to its requested position by a shift
network or aligned block selection, costs $O(m^{7/4}L)$.
Group the bands into batches of width at most $b_0+w$
with the [original interior probes](FIRST-DIFFERENCE-BANDS.md#3-rounded-descent-with-exact-restarts).
The descent and wide routing at one level cost
$O(m b_0 L + m(1+m/b_0)L)$ gates. Saving a turn mask
uses one traversal with a cutoff flag, not one fresh
path per band.

Across all levels there are $O(m^{1/4}L)$ exact requests.
Their masks depend only on earlier numerical answers,
including off the promises by the default choices.
The entire replay is one mask generator in §1. Its
charge is at most $O(m^{7/4}L^3)$, allowing another
logarithm for routing at each level. In particular
the levels do not introduce a growing number of
dependent PA verifier families. The unique discrepancy
is tested at all earlier positions and at its claimed
position by [the existing name proof](FIRST-DIFFERENCE-BANDS.md#4-the-pa-proof-and-the-name-comparison).
These implications are actual tautologies on the complete
guarded laws by the external construction above. PA uses
totality of the one accepted computation, before testing
positions. Neither the sampling argument nor the external
matrix bound is a new PA axiom.

Even allowing $O(m^{7/4}L^4)$ units for these one-row
tests, the [simultaneous literal price](TRIE-FORK-OFFSETS.md)
is $O(m^{7/4}L^5)$. The original assembly and $O(L)$ per
identifier give written cost $O(m^{7/4}L^6)$. Packing
gives (1), since $6-7/4=17/4$. Replacing $k$ by $R(k,n)$
preserves the set of eligible sentences.

## 4. Checks and limitations

Run `python -B verify_geometric_representatives.py`.
The test compares the telescoping sum with the expanded
words, including chains of eight pointers, both types of
base, unequal origins, and changing representatives.
It separately recomputes a prefix to check the incoming
base. In the circuit that mask is saved during the
ordinary descent. The small tests choose a range of
samples to exercise the identity rather than estimating
an asymptotic hitting probability. They also check the
exponent arithmetic using exact rational numbers.
The [pooled replay](verify_pooled_path_checks.py) checks
the common arithmetic identities, and
[the fork replay](verify_trie_fork_offsets.py) checks
the shared literal routine. These tests do not implement
the cited matrix algorithm or certify an Enderton proof.
