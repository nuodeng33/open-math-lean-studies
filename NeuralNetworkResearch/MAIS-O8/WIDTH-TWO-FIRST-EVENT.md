# O8 — an ordinary probability reduction with two live rows

Fix width two, $L\ge4$, positive diversity and sufficiently
small fixed positive step, under the original Gaussian law.
Let $I_k=\mathbf1_{\{f_k(X_*)>0\}}$. Use the
[permanent tests](FINITE-ACTIVITY-TESTS.md) and
[series (7)](UNCOVERED-ERROR-COUNT.md#3-a-signed-series-of-finite-time-probabilities)
for $p_*=\Pr(\text{no negative test ever and }Z_{\rm dead}>0)$.
In this expression $Z_{\rm dead}$ is the final sum of the
probe logits of training-dead rows, including the case of
an empty sum.

Let $H$ denote the event that **at no time** does either
row die or pass a permanent test. Write $J$ for the event
that exactly one row eventually dies, its probe gate
is off at death, and the surviving row remains bounded.
Then
\[
                 q_\varepsilon(k)
       = p_*+\Pr(H,\ I_k=1)+\Pr(J,\ I_k=1)+o(1).              \tag{1}
\]
In particular $\liminf q_\varepsilon(k)\ge p_*$ without
any exception list for the diversity. This uses the full
Gaussian law, with no truncation of the initial radius.

For every positive diversity at $4\le L\le8$, or
for positive diversity outside the
[length-specific finite list](FINITE-EXCEPTION-SELECTION.md#1-statement)
$E_+$ at any other length, the $J$ term tends to
a constant $p_J$, the probability of $J$ with eventual
strict positive probe. At rational diversity in this
range $p_J=0$.
Thus **existence of the ordinary limit is equivalent to
convergence of the single nonnegative sequence**
\[
                     r_k=\Pr(T>k,\ I_k=1),                    \tag{2}
\]
where $T$ is the first time either row dies or passes
a permanent test, with $\min\varnothing=\infty$.
In these cases the value, if it exists, is
$p_*+p_J+\lim r_k$. The term $r_k$ is a finite-time
probability computable to arbitrary accuracy for computable
parameters. This does not yet supply a tail rate for
either limit.

## 1. After the first event

On any permanent-test event there is at most one untested
live row. The [one remaining row theorem](ONE-REMAINING-ROW.md)
and [test equivalence](UNCOVERED-ERROR-COUNT.md#2-why-the-locked-scale-must-reach-logarithmic-size)
give the verdict $b_\infty$ counted by $p_*$. Complete
training death gives exactly the same verdict. On $H$ and
$J$ we have $b_\infty=0$. In particular the surviving
bounded row in $J$ cannot pass a permanent test: with
one survivor and bounded parameters the active residual
has a positive lower bound, precluding a bounded locked
live row.

It remains to check one death and one never-tested live
row. From the death time onward it follows the autonomous
one-row update, because the frozen row has zero training
output. It must be bounded. Indeed an unbounded fixed-sign
row would pass the test, and for an infinitely reversing
row the [unforced estimate](OUTSIDE-LOGIT-FORCING.md)
applies with $l=0$. Its readout tends to zero. For fixed
eventual sign use the bounded monotone separator coordinate
and the active mass lower bound. For infinite reversals
use [the square sums with zero charge](SQUARE-ROOT-RESIDUAL-ERRORS.md#1-absorbing-the-square-root-error).
The live probe logit therefore tends to zero. If the dead
probe gate is active, the single frozen contribution is
nonzero off a finite-time null set and determines the
verdict. Otherwise we are in $J$. This proves (1) by
dominated convergence on the complement of $H\cup J$.

## 2. The single-row exceptions and the finite event

At each fixed death time the state has an absolutely
continuous law, also after restricting to the indicated
first-death event as a subprobability. Its marginal
on the surviving coordinates is absolutely continuous.
A null event under a nondegenerate one-row Gaussian
is Lebesgue null. Consequently the one-row
[first-death results](FINITE-EXCEPTION-SELECTION.md)
including [lengths seven and eight](L78-SELECTION.md)
transfer to every such reset. In the stated rational
cases the positive verdict on a bounded survivor has
probability zero. Take a countable union over times
and either identity for the dead row. In the stated
real range the same one-row results give almost-sure
eventual constancy on $J$, without requiring zero
positive probability. Dominated convergence gives
$\Pr(J,I_k=1)\to p_J$, including the rational conclusion.

Since $H=\{T=\infty\}$, the discrepancy between (2)
and $\Pr(H,I_k=1)$ is at most $\Pr(k<T<\infty)\to0$.
Finite-time computability uses the same absolute
continuity and strict comparisons as for the individual
permanent tests. A probe with both gates off is an
identically zero region and is counted as false.

## 3. Further localization

Still at unrestricted positive diversity, every path
in $H$ has recurrent strictly negative training margins,
up to a null set. Otherwise [the nonnegative result](NONNEGATIVE-TRAINING-PROBE.md)
forces either death or unbounded eventual-sign rows,
which would pass the tests. On the unbounded part of
$H$ both rows must reverse infinitely often with
divergent individual squared hidden movement by
[the two-row obstruction](TWO-INFINITE-MOVEMENTS.md):
its alternative unbounded fixed-sign row would pass
a permanent test. On the bounded part without this pair
the parameters converge and the probe tends to zero.
For $I_k=1$ infinitely often there, some row must have
nonnegative limiting probe gate and positive readout
infinitely often. This last tie or vanishing-readout
case still needs a strict probability analysis.
