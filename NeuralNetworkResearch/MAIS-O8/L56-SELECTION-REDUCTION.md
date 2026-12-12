# O8 — width one at lengths five and six

Consider the original logistic problem with fixed $0<\varepsilon\le1$,
$\sigma>0$, width one, and a sufficiently small **fixed** positive
step depending on length and diversity. The reduction isolates
eight parameter/ray pairs, treated below by three additional proofs.

**Theorem.** At lengths five and six for every such diversity, the
strict positive-probe indicator is almost surely eventually constant.
The ordinary probability limit is
\[
 \sum_{t\ge0}\Pr(\text{first training death at }t,\ f_t(X)>0)
       +\Pr(\mathcal B),
\]
where $X=(1,3,0)$ and $\mathcal B$ is the event of a bounded
never-dead trajectory with eventually positive readout, infinitely
changing masks and nonnegative limiting probe preactivation.
At length five this last term vanishes unless $\varepsilon$ belongs
to one of
\[
 [125/132,125/129],\qquad [235/298,235/256].
\]
At length six the corresponding necessary intervals are
\[
 [216/227,27/28],\quad [75/137,75/116],\quad
 [50/111,15/28],\quad [24/25,1],\quad [666/755,9/10].
\]
In particular at either length and $\varepsilon=1/50$ or $1/5$
the result is exactly the first-death sum. No effective truncation
modulus or general evaluation of $\Pr(\mathcal B)$ is claimed.

**Subsequent strengthening.** The [rational switching and endpoint
analysis](ODD-SWITCH-RETURN.md#6-zero-slopes-and-the-probability-consequence)
proves $\Pr(\mathcal B)=0$ for every fixed rational diversity in the
two lengths at sufficiently small fixed steps. The interval analysis
below is needed for that result and still applies to real diversities.

## 1. Reduction to a finite set of limit directions

Use [the all-length probe verdict](PROBE-TIES-ALL-LENGTHS.md)
for the event of eventual readout sign, including its exact probe
ties. On the remaining event
[the endpoint theorem](REVERSAL-ENDPOINTS.md) and
[alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md) show that
outside a null set the signs eventually alternate, the readout
tends to zero and $u\to u_*\ne0$ with
\[
 H(u_*)=\tfrac12\sum_i\omega_i y_i[u_*\cdot x_i]_+=0,
 \qquad Q_\infty=\tfrac\eta4\sum_i\omega_i[u_*\cdot x_i]_+^2>1 .
\]
Thus at least one input is strictly active at the limit. The
[fixed-mask null theorem](ZERO-DIVERSITY-FINITE-DECISION.md)
requires at least one training tie. Only directions with
$u_*\cdot X\ge0$ need exclusion: on the others the probe is
permanently inactive on a tail.

## 2. A single limiting tie

If only one input $x$ ties, use the oriented scalar $y_x a$
and gradients $k_0,k_1$ on the off and on branches. They are
independent for all such sectors at these lengths. The
[sector test](verify_o8_period_two.py) checks noncollinearity
for all nonempty sectors on the tie plane by intersecting the two
affine equations for the transverse gradient with $(0,1]$.
At a zero slope apply the [arbitrary-length zero-slope proof](GENERAL-ZERO-SLOPE.md).
At two slopes of the same strict sign use the
[middle-range](PERIOD-TWO-EXCLUSION.md) and
[near-critical](LENGTH-FOUR-NEAR-CRITICAL.md) single-gate
arguments. The geometry and coefficient estimates in these
arguments use only independence, strict slopes of the indicated
sign and fixed data. They do not require any length-four
classification after those tests.

It remains to test $x\cdot k_0<0<x\cdot k_1$. Use the
[affine single-tie enumeration](BOUNDED-OFFSETS-AND-DIAGONAL.md).
Within a fixed sector the two balance equations (tie and zero
correlation) select an oriented cross product affine in
$\varepsilon$. The sector inequalities, probe inequality and
weak opposite-slope tests are affine. This gives 33 and 57
interval pieces before the probe test, leaving five and nine
respectively after it. On each retained interval $k_0\cdot k_1>0$:
this is a quadratic evaluated at the two endpoints and at its
interior minimum if present. Zeros at excluded endpoints do not
authorize any conclusion at those endpoints.

By [the opposite-slope theorem, §4](SINGLE-TIE-AND-PERSISTENT-RAY.md#4-opposite-gate-slopes)
the only remaining curvature case is
$2(2-Q_\infty)=\eta^2\min_j\|k_j\|^2$. For unequal norms, §1 of
[the neutral argument](NEUTRAL-OPPOSITE-SLOPES.md) uses just
opposite slopes and a strictly positive inner product. For equal
norms the same argument in §2 applies if, with
$V=\tfrac14\sum_i\omega_i[u_*\cdot x_i]_+x_i$ and
$l_j=k_j-\|k_j\|^2x/(x\cdot k_j)$,
\[
 k_0\cdot V<k_1\cdot V<0,\qquad l_0\cdot V>0>l_1\cdot V.
\]
Indeed the term $112-966\kappa$ there is replaced by
$2|k_1\cdot V|-\kappa|k_0\cdot V|$, positive for sufficiently
small step at the neutral equality. The ratio of these products
is independent of the scale of $u_*$. The proof uses the same
hidden correction $-\eta a^2 V$ after simultaneous label and
readout reversal. The sign tests hold at every equal-norm case:

| Length | Tied $(p,c)$ and diversity |
|---|---|
| 5 | $(2,1)$ at $250/261$, $(0,3)$ throughout, $(3,4)$ at $21/23$, $(5,4)$ at $235/277$ |
| 6 | $(2,1)$ at $432/451$, $(5,4)$ at $150/253$, $(6,4)$ at $300/613$, $(4,5)$ at $396/401$, $(6,5)$ at $320/323$ |

To check this, after removing the positive factor in $k_1-k_0$,
equality of norms is the linear equation $x\cdot(k_0+k_1)=0$.
In the identically equal case the ray and all used weights are
constant up to positive scale. The calculations use exact rational
arithmetic. This completes the single-tie reduction.

## 3. Multiple ties

The full cross-product tests for the two lengths use 314 and 640
oriented rays. At each length five are supporting directions.
The persistent rays are $(9,-1,-4)$ at both lengths, together
with $(10,-1,-3)$ at length five. Their infinitely reversing
basins are null by [the persistent-pair proof](L56-PERSISTENT-RAYS.md).
At any other ray, balance is a nonidentically zero affine equation
in diversity, hence has at most one root. Restrict to a nonempty
strict set and a nonnegative limiting probe preactivation. We obtain

| Length | Isolated rays | Positive ties only | Two mixed ties with positive projections | Remaining |
|---|---:|---:|---:|---:|
| 5 | 33 | 24 | 6 | 3 |
| 6 | 73 | 52 | 16 | 5 |

For each positive-only case apply the
[positive multiple-tie theorem](POSITIVE-MULTIPLE-TIES.md).
The geometric checks require 488 and 1,232 mask/input pairs
respectively. The [mixed double-tie argument](MIXED-DOUBLE-POSITIVE-PROJECTIONS.md)
and [weak scalar word bound](SCALAR-SWITCH-ENTROPY.md)
apply to every entry of the subsequent column. They include the
separate algebraic unit test, not just a slope comparison.

The remaining $(\varepsilon,u_*)$ up to positive scaling are

| Length | Diversity | Ray |
|---|---|---|
| 5 | $1/3$ | $(-3,1,0)$ |
| 5 | $15/31$ | $(-2,1,0)$ |
| 5 | $100/119$ | $(-5,2,1)$ |
| 6 | $9/20$ | $(-3,1,0)$ |
| 6 | $6/11$ | $(-2,1,0)$ |
| 6 | $6/7$ | $(32,-2,-5)$ |
| 6 | $72/83$ | $(-5,2,1)$ |
| 6 | $9/10$ | $(21,-1,-3)$ |

All six rows on the rays $(-3,1,0),(-2,1,0),(-5,2,1)$
are excluded by the [mixed fan argument](L56-MIXED-FANS.md).
For the last direction an [independent argument](L56-OBLIQUE-TRIPLE.md)
uses a concave projection. At length six the two other directions
are handled by the [signed gates at $6/7$](L6-SIX-SEVENTHS.md)
and the [monotone functional at $9/10$](L6-NINE-TENTHS.md).
Each exclusion is a null-set assertion at its indicated endpoint.

Thus at every parameter considered here infinite reversals give a zero
indicator on a tail almost surely. Dominated convergence gives the
stated ordinary probability limit. The step is chosen before the
initialization, taking a minimum over finitely many data-dependent
bounds, including the compact-cover argument in the scalar word
lemma. No practical step threshold is inferred from the symbolic
sieves alone.

## 4. When the bounded contribution vanishes

On $\mathcal B$ the origin is excluded by
[the all-diversity mask theorem](ALL-DIVERSITY-ORIGIN-MASKS.md),
and nonzero supporting faces by
[the bounded endpoint argument](BOUNDED-OFFSETS-AND-DIAGONAL.md).
The limiting correlation vanishes, since the readout tends to
zero and the readout increments tend to zero. The
[persistent classification](PERSISTENT-CLASSIFICATION.md) excludes
positive-readout recurrence on all persistent multiple ties.
In the positive-only isolated cases the label-matched finite
potential precludes infinite switching. In the covered mixed
doubles both limiting gate projections are strictly positive on
every mask. Both gates therefore eventually move strictly upward,
also impossible for recurrence. This also handles the six mixed fans
by their projection tables. On the $6/7$ ray, the two signed gates
of the corresponding proof have strictly positive projections on
every mask, giving the same conclusion. On the $9/10$ ray the
second actual gate has projections of opposite signs on masks 00
and 01. We keep this endpoint among possible contributions.
For one limiting tie the finite
potential requires a negative label, and both slope inequalities
in the affine enumeration are necessary. Taking the union of the
remaining positive-readout intervals and adjoining $9/10$ at
length six gives the stated necessary ranges. No positive measure of this event has been assumed.

## 5. Reproduction

Run with Python 3 and SymPy, assertions enabled:

~~~text
python -B verify_o8_lengths_56.py
python -B verify_o8_switch_entropy.py
python -B verify_o8_persistent_classification.py
python -B verify_o8_mixed_fans.py
python -B verify_o8_length_six_pairs.py
~~~

These verify finite enumeration, signs, algebraic tests and the
classification inputs. The asymptotic, entropy and zero-measure
arguments are classical.
