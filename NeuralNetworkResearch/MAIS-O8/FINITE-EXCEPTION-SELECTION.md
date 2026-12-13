# O8 — ordinary width-one selection outside finite exceptional sets

Use the absolute coin-line encoding, $m=1$, independent
Gaussian initialization at **any** positive scale, and
**fixed** $0<\varepsilon\le1$. Take a sufficiently small
fixed step $\eta>0$ depending on $L,\varepsilon$ before
sampling the initialization. All assertions below are at
that step, with no limit in $\eta$.

**Length scope.** The result below holds for
\[
                         L\ge4.                              \tag{1}
\]
At lengths four through six the earlier proofs for
[length four](LENGTH-FOUR-SELECTION.md) and
[lengths five and six](L56-SELECTION-REDUCTION.md)
already give existence without any exceptions. The
[additional analysis of lengths seven and eight](L78-SELECTION.md)
also removes the exceptions for existence and the rational
first-death formula there. The lists below retain their
original definitions for reproducibility.

## 1. Statement

For each length in (1) there are explicitly enumerable finite
sets of rational diversities $E_+\subseteq E_{\rm all}$.
These are sufficient exclusion lists. No failure of existence
at a listed diversity is asserted. Let $D_t$ be the event of
first training death at time $t$ with positive frozen probe,
and put $X_*=(1,\lceil L/2\rceil,0)$. Let $\mathcal B$ be the
event of a bounded, never-dead trajectory with eventually
positive readout, infinitely many training-mask changes and
$u_\infty\cdot X_*\ge0$.

1. For every real $\varepsilon\notin E_+$ the strict probe
   indicator is almost surely eventually constant and
   \[
        \bar q_\varepsilon(1,\sigma,L,\eta)
                       =\sum_{t\ge0}\Pr(D_t)+\Pr(\mathcal B).
                                                               \tag{2}
   \]
   In particular this covers **every irrational** diversity
   at these lengths. No procedure for computing the second
   term in full generality is claimed.
2. For **rational** $\varepsilon\notin E_+$ the second term
   vanishes. Only the sum of first-death probabilities remains.
3. For **rational** $\varepsilon\notin E_{\rm all}$ the
   stronger result holds that every survivor is almost surely
   unbounded. The two-sided [finite decision procedure](POSITIVE-DIVERSITY-FINITE-DECISION.md#2-finite-computation)
   therefore computes the sum to arbitrary absolute accuracy
   on computable inputs under this step promise. This third
   assertion also holds for **every real**
   \[
        0<\varepsilon<\delta_L,\qquad
        \delta_L=\frac{L}{L+(L^2+1)(1+2L^2)} .               \tag{3}
   \]
   Section 5 gives larger explicit ranges at several lengths.
   We do not give a numerical sufficient step here.

## 2. The finite lists

Enumerate all nonzero directions normal to two distinct
training inputs by their cross products, taking both signs.
Keep one copy of each oriented ray and discard those with
no strictly active input. For a representative $u$, put
$U_i=u\cdot x_i$, $J=\{i:U_i>0\}$ and $F=\{i:U_i=0\}$.
At a zero-readout limit of this kind, balance requires
\[
 B+(W-1)T=0,\qquad B=\sum_{i\in J}y_i U_i,\qquad
 T=\sum_{i\in J:\ c_i=L}U_i,\quad W=1+L(1-\varepsilon)/\varepsilon .
                                                               \tag{4}
\]
Indeed the readout increments tend to zero, so the limiting
rectified signed sum is zero. When $T=0$, either no diversity
works or the ray is persistent ($B=0$). For $T>0$ use the
single solution in $(0,1]$ if present. Each such solution
is rational, since the original normals are integral.

For a nonpersistent solution write $w_i=W$ on the top
and $1$ otherwise, $G=\sum_{i\in J}w_i y_i x_i$ and
$G_S=G+\sum_{i\in S}w_i y_i x_i$ for $S\subseteq F$.
Discard this direction from the lists whenever **any**
of the following three tests passes.

* For one tied label sign, orient it positively, multiplying
  all gradients by that same sign. Use the
  [positive-tie test](POSITIVE-MULTIPLE-TIES.md#1-statement-and-geometry).
  Concretely require $G\cdot x_i>0$ for every tie in this
  orientation, and a common $\zeta=\pm1$ giving
  $\zeta u\cdot(G_S\times x_i)>0$ for every tie and subset.
  Indeed in the plane $u^\perp$ this places every gradient
  on the required side of every tie. The empty subset gives
  positivity along the chosen perpendicular to $G$ and
  all gradients have positive projection on $G$. Each minimum
  determinant is obtained by including all negative increments.
* For mixed signs use the [signed projection test](TIED-MASK-POTENTIAL.md):
  $y_i G_S\cdot x_i>0$ for every tie and subset. It suffices
  for each tie to include exactly the ties of opposite sign.
* For two mixed ties try both simultaneous orientations.
  Call the positive input $P$ and negative one $Z$. In that
  orientation require $G=aP-bZ$ with $a,b>0$, both input
  projections positive on every mask, and
  $w_P\|P\|^2>w_Z P\cdot Z$. These are the
  [two-gate hypotheses](MIXED-DOUBLE-POSITIVE-PROJECTIONS.md)
  with the [weak-return improvement](WEAK-RETURNS-AND-CURVATURE.md#consequence-for-the-mixed-two-gate-theorem).
  The two coefficients are obtained by the positive definite
  Gram system. The lowest projections are at the subset
  containing $Z$ alone.

Each test excludes infinite reversals at that ray outside
a null set for sufficiently small step. Each also gives
a strict, mask-independent sign for the projection on
each particular tie. Therefore for either eventually fixed
readout sign, every tied gate would be strictly monotone
on a tail and could not recur.

Put the remaining isolated parameters in $E_{\rm all}$,
and those with at least one remaining direction satisfying
$u\cdot X_*\ge0$ in $E_+$. The tests concern directions,
so a passing direction cannot cancel a failure at another
direction at the same diversity.

## 3. Persistent rays and the verdict

By [the all-length classification](PERSISTENT-CLASSIFICATION.md),
using the tied angle tests at both extreme masks,
every persistent ray with multiple ties has mixed signs.
The following two tables contain every exception to the
signed projection test and the two possible top ties.
This step includes all probe signs.

| Direction | Lengths in scope | Reversal exclusion |
|---|---|---|
| $(9,-1,-4)$ | from 5 | two-gate test with reversed labels |
| $(44,-3,-5)$ | 11 | two-gate test with reversed labels |
| $(54,-4,-7)$ | from 11 | two-gate test with reversed labels |
| $(88,-5,-8)$ | 11 | [top tie](L11-PERSISTENT-TOP.md) |
| $(135,-7,-10)$ | from 17 | [exceptional pair](PERSISTENT-MIXED-135.md) |

In addition to the rows above, the following cases
complete the persistent list that requires separate treatment.

| Direction | Length | Reversal exclusion |
|---|---:|---|
| $(16,-1,-4)$ | 4 | [length-four persistent case](LENGTH-FOUR-SELECTION.md) |
| $(10,-1,-3)$ | 5 | [persistent pair](L56-PERSISTENT-RAYS.md) |
| $(12,-1,-2)$ | 8 | [short windows](PERSISTENT-SHORT-WINDOWS.md) |
| $(37,-2,-3)$ | 13 | [short windows](PERSISTENT-SHORT-WINDOWS.md) |
| $(35,-2,-3)$ | 14 | [short windows](PERSISTENT-SHORT-WINDOWS.md) |
| $(105,-5,-7)$ | 16 | [short windows](PERSISTENT-SHORT-WINDOWS.md) |

For the first three rows of the first table the script
below checks the exact
Gram and projection inequalities of §2. The first and third
strict and tied sets are fixed from lengths five and eleven
respectively, with no top point involved. For fixed signs
[the classification, §7](PERSISTENT-CLASSIFICATION.md#7-a-consequence-for-eventual-signs)
leaves only the following cases, all with eventual
negative sign and one changing positive-label gate.
The other positive ties stay on and the negative ties off.

| Direction | Changing $(p,c)$ | Oriented projections off, on | Slope fraction |
|---|---|---|---|
| $(10,-1,-3)$ | $(1,3)$ | $11,0$ | $1$ |
| $(12,-1,-2)$ | $(2,5)$ | $2,-28$ | $1/15$ |
| $(135,-7,-10)$ | $(5,10)$ | $42,-84$ | $1/3$ |

These are the negatives of the last two entries in
the corresponding rows of the classification's angle
table, in common units. As in the single-tie argument
below the transverse gradient is nonzero. Thus the
[rational switching theorem](ODD-RETURN-WINDOWS.md)
excludes these basins too, even at irrational diversity.

For infinite reversals we have [convergence](REVERSAL-ENDPOINTS.md)
and [alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md)
outside null sets. There is a strictly active input.
[The one-gate theorem](ONE-RECURRENT-GATE.md) disposes
of all paths with fewer than two recurrent gates.
With two or more, the limit lies on one of the enumerated
rays. Outside $E_+$ only strictly negative limiting probe
gates can remain on this event, giving an eventually
zero indicator. Outside $E_{\rm all}$ there is no such
reversing survivor almost surely.

For eventually fixed signs use the
[all-length probe verdict](PROBE-TIES-ALL-LENGTHS.md#3-consequence-for-one-neuron).
This includes the zero limiting probe. Dominated convergence
gives (2). A bounded survivor of fixed sign converges with
nonempty strict active set and recurrent masks outside null
sets, by the [bounded survivor reduction](POSITIVE-DIVERSITY-FINITE-DECISION.md#1-excluding-all-bounded-survivors).
At rational diversity, the remaining single training tie
also has a null basin for **either** sign. Indeed if the
eventual sign is $s$, the tied input must have opposite
label by the [finite potential](ALL-DIVERSITY-ORIGIN-MASKS.md).
For $G$ in original orientation the two projections on it,
after multiplication by $s$, differ by $-w_X\|X\|^2$.
Recurrence requires
\[
                 0\le\alpha=\frac{sX\cdot G}{w_X\|X\|^2}\le1 .
\]
The transverse component $sG-\alpha w_X X$ has strictly
positive projection on $s(0,-1,1)$ by the strict active
set and opposite label. Hence the rational switching
theorem applies. For positive readouts one could also
use the [ratio bound](SINGLE-SWITCH-SIZE.md).

This proves the second assertion and the rational part
of the third. Indeed an unbounded survivor has eventually
fixed sign by the reversal endpoint theorem and passes
the [permanent activity test](FINITE-ACTIVITY-TESTS.md#1-a-finite-test-for-one-live-unit-amid-arbitrary-other-units)
after finite time. At width one its eventual verdict is
zero. Training death is absorbing. These two certificates
are precisely the two cases used in the earlier interval
procedure. All step conditions can be met by finite minima
at fixed data. No density of the limiting directions or
curvatures was assumed.

## 4. A real interval with only rational switching fractions

Suppose (3) holds, so $W-1>(L^2+1)(1+2L^2)$.
The cross-product representative in §2 has integral
heights of absolute value at most $2L^2$ by the
two-dimensional determinant of point differences.
Thus $|B|\le2L^4$ and $T>0$ would give $T\ge1$,
contradicting (4). There are no isolated rays.

Consider a single training tie on a bounded fixed-sign
tail. If $X$ is off the top but any strict top input
is active, then $X\cdot G$ exceeds
$(W-1)-L^2(1+2L^2)> \|X\|^2$ by positivity of all input
products. This contradicts the slope bound above.
If $X$ is on top and there is a strict top input the same
estimate gives $X\cdot G>0$, impossible since $s=-1$.

It remains to rule out a top tie with the rest of the top
row off. Write $u=(b,a,g)$. Balance and no strictly active
top input imply $g<a<0$ by the reflection and shifted-pair
argument of [the classification, §2](PERSISTENT-CLASSIFICATION.md#2-direction-and-a-first-finite-reduction).
That argument needs no second tie. Hence $X=(1,0,L)$,
$b=-Lg$. On the row of coin coordinate $j<L$ all positions
$0\le p\le L-j$ off the diagonal are active, since
$0<a/g<1$. The active positions form a prefix with the
diagonal omitted. The signed count is at least
$\min(L-j+1,2j-L)$: before reaching the diagonal count
the initial positives, and afterwards take the entire
row for the minimum. Thus
\[
 X\cdot G\ge\sum_{j=1}^{L-1}(1+Lj)\min(L-j+1,2j-L)>0 .
\]
Indeed splitting at $\lfloor(2L+1)/3\rfloor$, twice this
sum at $L=3n,3n+1,3n+2$ respectively equals
\[
 \begin{split}
 3n^4+15n^3-15n^2+5n-2,\qquad
 3n^4+19n^3+6n^2+4n,\qquad
 3n^4+23n^3+23n^2+9n ,
 \end{split}
\]
strictly positive. Again $s=-1$ is impossible.
Consequently no top input is tied or active on a remaining
single-tie tail, and $\alpha$ is rational regardless of
$\varepsilon$. This proves the third assertion.

## 5. Examples and exact reproduction

An independent AI audit reproduced the counts over all
3,680 isolated directions at lengths 7, 9, 10 and 11.
The last column gives a sufficient upper endpoint
for **two-sided computation at every real diversity strictly
below it**. In fact below the first top-dependent sector
the same conclusion holds at every real diversity outside
$E_{\rm all}$. The last column is the smaller of the first $E_{\rm all}$
element and the first possible top-dependent sector from
the single-tie calculation.

| $L$ | Isolated diversities before tests | Size of $E_+$ | Size of $E_{\rm all}$ | First top-dependent sector | Open upper endpoint |
|---:|---:|---:|---:|---:|---:|
| 7 | 222 | 12 | 50 | $29/75$ | $7/58$ |
| 8 | 402 | 20 | 81 | $24/73$ | $4/61$ |
| 9 | 654 | 38 | 136 | $333/1216$ | $1/21$ |
| 10 | 1048 | 56 | 198 | $51/182$ | $10/279$ |
| 11 | 1525 | 100 | 285 | $88/353$ | $11/610$ |

Also $1/50$ and $1/5$ are outside $E_{\rm all}$ in
every displayed row, including length eleven where both
are above the stated interval. Both therefore have
the two-sided algorithm. At $\varepsilon=1$ the probe
test gives (2) with no bounded contribution in every
displayed row. These are fixed-step promises as in §1.

Run `python -B verify_o8_isolated_sieve.py`, or add
`--length 7 --detail` to list individual rays, unresolved
parameters and sector intervals at length seven. The angular
sweep in [the fast list calculation](ANGULAR-LISTS.md)
reproduces the two finite lists and extends the checks
at $1/50$ and $1/5$ through length seventeen.
For the sector test use every open sector of every training
tie plane, including negative probes. For each of the
two orientations of $X\times(sG)$ impose the strict signs
of the sector and the two weak slope inequalities.
After multiplying by $\varepsilon$ all tests are affine.
Intersect with $(0,1]$ using exact fractions. The strict
transverse projection proved in §3 guarantees a nonzero
cross product on any relevant sector. Without a strict
top point or top tie the fraction is constant and rational.
