# O1 — first differences with a second anchor inside the band

Work with [the geometric representative lists](GEOMETRIC-REPRESENTATIVES.md)
and all of their implementation hypotheses. Write
$L=\lceil\log_2(m+2)\rceil$. The following prices concern
the check of **one arbitrary row** of the original
[arithmetic interface](CIRCUIT-INTERFACE-CONVERSION.md#2-verifying-a-circuit-by-a-single-choice-of-row).
They do not include the simultaneous literal evaluator.

**Theorem.** All one-row checks there cost
$O(m^{867/500}L^4)$ finite-slot units. Here $867/500=1.734$.
For the name comparison the static advice has
$O(m^{5/3}L^3)$ bits. The improvement in advice comes
from reducing the number of possible opportunity keys
within a length band. We still use exact numerical
restarts and the external rectangular multiplication
input of [the preceding bound](GEOMETRIC-REPRESENTATIVES.md#1-a-pool-with-a-quarter-power-of-requests).
The overall bound for $F$ also depends on the separate
joint price.

## 1. A later origin inside the band

Use the [greedy length bands](POOLED-PATH-CHECKS.md#4-adaptive-bands-for-first-differences)
with cap $w=\lceil m^{1/3}\rceil$ on both light population
and light width. Heavy bands are singleton exponents.
There are $O(m^{2/3})$ bands. Write $S=2^u$ for the bottom
length of the current band. In an original comparison
let $d$ be the true zero-based first difference and
$t$ the later of the two entrance origins, resolving
ties consistently. Both paths go to $d$. Put $q=d-t$.
For a heavy band or $q<2S$, the ordinary band digit
$\lfloor q/S\rfloor$ takes one bit. The only paid
opportunities are now light bands with $q\ge2S$.

For such an opportunity follow the **later** path until
the first node $Y$ with at least one of the properties

1. its length is at most $32m q$,
2. the true traversal turns right there and the left
   length is at least $q/(32m)$.

The node exists on the path by the leaf condition.
Take its origin $t'$ before following its own outgoing
edge. The preceding right turns advanced the origin by
at most $q/32$ altogether, since there are at most $m$
turns. Thus
\[
   0\le t'-t\le q/32,\qquad 31q/32\le q'=d-t'\le q.
\]
In particular $Y$ has length greater than $S$ and no
greater than the entrance length. It is still in the
band. Put $Q=2^{\lfloor\log_2 q'\rfloor}$.
**Each $Y$ admits only $O(L)$ possible values of $Q$.**
In case 1 its length is between $Q$ and $128mQ$.
In case 2 its left length is at least $Q/(32m)$
and at most $q'<2Q$, since the right turn is taken.
Both give multiplicative ranges of polynomial size
on a static length. This is the reason for using $t'$
in place of $t$.

On the **earlier** path take the first right turn with
absolute split $B_0>t'$, at node $X$. This turn exists
in the band: otherwise one reaches a shorter word
with origin at most $t'$ and length below $S$, unable
to contain $d$. The occurrence of $X$ starts at or
before $t'$ and contains $d$. Apply the
[overlap lemma](FIRST-DIFFERENCE-BANDS.md#1-a-shared-formula-for-overlapping-comparisons)
with key
\[
              (X,Y,\log_2 Q,\lfloor4(B_0-t')/Q\rfloor).
\]
In split-relative coordinates the start of $Y$ is
$t'-B_0$ in $X$, the agreement lasts $q'$ and the next
letter differs. The bucket has eight possibilities
and enforces a span at most $Q/4$. Thus each key still
has at most three classes with common $d-C$, where
$C$ is either $t'$ or $B_0$. For light populations
$n_j$ the total key count is
\[
                 O(L\sum_j n_j^2)=O(mwL).
\]
No charge of an entire band width per pair of rules
is needed for the dyadic exponent.

## 2. Reaching and replaying the two anchors

At a selected stop take first the probe $t+Q/2$ on
the later path. It lies inside $Y$ at distance at
least $Q/3$ from its left endpoint since
$t'-t\le q'/31<2Q/31$. Its distance from the right
endpoint is at least $Q/2$ since $Y$ contains $d$.
Stop just **before** the recorded rule $Y$. Its origin
$t'$ is now available on the running grid. On the earlier
path take the probe $t'+Q/2$ and follow it down to $X$,
then take the designated right turn there. This probe
has both margins at least $Q/2$ in $X$. Both traversals
therefore tolerate the [rounding bound](FIRST-DIFFERENCE-BANDS.md#3-rounded-descent-with-exact-restarts)
$S/128$ per origin or split, since $Q\ge S$. In
particular the first probe only selects the true path
to $Y$. It contributes no shift to the origin used
by the second probe. Retain the two turn masks for
the exact choice of base.

At a representative's incoming designation perform
an **ordinary** traversal through that band with its
paid digit. The later path visits $Y$ before or at
its last node in the band, so its mask strictly before
$Y$ can be saved. The earlier path's mask through
the right turn at $X$ can be saved as before. The
incoming and outgoing designations are in different
bands. Store both IDs, orientation and base type.
Use at most a constant number of passes through each
band even if which path goes first is selected dynamically,
by performing both orders in parallel and multiplexing.
For non-stop bands keep the original grid update.

## 3. Thinning and numerical price

Use [geometric thinning](GEOMETRIC-REPRESENTATIVES.md#2-geometrically-decreasing-lists-of-comparisons)
with $R_t=\lceil D\,2^t w L^2\rceil$ at level $t$.
Indeed the selected key count is $O(mwL^2/R_t)$, so
with $D$ large the next level has at most $m/2^{t+1}$
records. A level-$t$ record needs at most $O(2^t w L^2)$
paid light opportunities including all its original
prefixes, each using at most $w$ bits. Include one bit
for each low digit and $O(L)$ instruction bits per
band. Thus each table costs $O(m^{5/3}L^2)$ bits,
or $O(m^{5/3}L^3)$ in total. Each selected record
needs at most $O(m)$ actual digit bits because the
band widths sum to $O(m)$. Even rescanning all of them
for every band fits $O(m^{5/3}L)$ gates per level
with logarithmic-cost shift routing. The telescoping
recovery of the discrepancy is unchanged using the
new bases.

Take local group size and descent batch width
$b\asymp m^{.734}$, rounding up to a power of two.
There are $O(m^{.266}L)$ adaptive calls across the
levels. For the [pooled verifier](GEOMETRIC-REPRESENTATIVES.md#1-a-pool-with-a-quarter-power-of-requests)
use graph order $N=\Theta(m)$, digit width
$H=\lceil N^{.367}\rceil$ and $d,s=O(N^{.633})$.
All decimals denote exact rational numbers.
The digit matrix dimensions are $N,N^{.633},N^{.633}$
up to constant factors and splitting $O(L)$ blocks.
The [same rational matrix theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L48-L62)
at $p=.633$ gives
\[
                 1+p+p^2/4=1.73317225<1.734.
\]
Use a sufficiently large fixed base that is a thousandth
power to implement the rational block recursion with
integral side lengths. Use the square special case
$9/4<2.3$ with strict slack for the short dyadics.
Their power, using the old scalar exponent $1.005$,
is at most
\[
         2(.633)+.3(.266)+.367(1.005)=1.714635<1.734 .
\]
Indeed split the $d$-square by $G$-column product into
square blocks of side $G\asymp N^{.266}L$. Each level's
fixed rational coefficients cost only $O(H+L)$ bits
per entry after clearing denominators. Single-call
normalization is smaller. The triangular and digit
bookkeeping power is $1+.367+.266=1.633$, the pooled
long terms at most $.266+1.005$ before logs. All
arithmetic logarithms fit the strict gaps.

Use the single solved-prefix induction for the common
pool, with sequential masks and defaults as in the
[earlier evaluation](GEOMETRIC-REPRESENTATIVES.md#3-evaluation-and-proof-price).
The original local path and bracket checks and the
near part of the dynamic hit test use $O(mbL+m^{3/2}L)$
gates, with $O((1+m/b)mL)$ for wide routing and
$O(1+m/b)$ calls. Per level the grid price is
$O(mbL)$ since $w\le b$. The $O(L)$ levels, record
selection and routing all fit $O(m^{1.734}L^4)$
units. No new arithmetic induction over a sampling
argument or over matrix exponents is used.

## 4. Finite checks

Run `python -B verify_second_anchor.py` with assertions
enabled. It replays both probes at each selected stop,
tests both exact origins and checks the class correction
against the true first discrepancy. The large example
has a short right turn before the new anchor and a
second right turn large enough to select the anchor.
The smaller examples test exact restarts, rounded
lengths and ordinary descent up to a stop. The script
also checks the exponent inequalities as rationals.
It does not implement the fast multiplication theorem
or compile the PA proof templates.
