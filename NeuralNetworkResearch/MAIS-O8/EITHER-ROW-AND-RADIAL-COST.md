# O8 — bounding either row and localizing the two high costs

Use the notation, data and hypotheses of the
[one-row high-excursion estimate](DOMINANT-ACTIVATION.md).
There are two surviving rows after the last death, both
readouts reverse infinitely often and neither vanishes
at a finite step. Take $L\ge4$ and $0<\varepsilon\le1$.
Here $Z_j$ is the maximum rectified training gate on
row $j$, $A=\|a\|$, $N$ is the joint parameter norm,
$g=\Delta a/\eta$ and $R$ is the residual on the active
union. Write
\[
     Z_-=\min(Z_1,Z_2),\qquad Z_+=\max(Z_1,Z_2),\qquad
     V=\frac{\sum_j a_j^2 R_j}{A^2R},\qquad
     W_j=\max_{y_i a_j<0} z_{ji}.
\]
Set $S_k=\|\Delta a_k\|^2+\sum_j\|\Delta u_{j,k}\|^2$.

**Theorem.** Fix $K\ge1$ and $0<\rho<1/4$. There is a
finite $K'>K$ depending on these and the data. For any
fixed $D_0>K'$ there are $M_0,C$ and an upper step bound
such that at each sufficiently small fixed step
\[
       \max_{k\le n}N_k^2+\sum_{k<n}S_k
           \le C_{\rm init}+C\eta\sum_{k<n}P_k               \tag{1}
\]
on every horizon, with $C_{\rm init}$ a trajectory
constant. Below $A=M_0$ set $P=0$. At $A\ge M_0$ use
the two **disjoint** costs
\[
 P=
   \eta A^2R\,\mathbf1_{\{Z_->KA,\ V<\rho\}}
   +2\eta(a\cdot g)_+\,
       \mathbf1_{\{KA<Z_-\le K'A,\ Z_+>D_0 A,\ V\ge\rho\}}.    \tag{2}
\]
Consequently the parameters converge to a finite balanced
zero-readout endpoint if $\sum P<\infty$. In particular
it suffices that **either row**, possibly a different one
at each step, has $Z_j\le K A$ at all sufficiently late
high states. Its own readout need not be the larger one.

The positive radial term is confined to a fixed finite
range of $Z_-/A$. One can require $Z_+/A$ to exceed
an arbitrarily large fixed constant by decreasing the
step bound. This does not allow sending $D_0$ to infinity
at a single fixed step.

## 1. The radial estimate at small coverage

The [large-readout decrease](TWO-REVERSERS-LARGE-READOUTS.md)
implies that $a\cdot g>0$ at sufficiently high states
requires $Z_+>D_0 A$. We may increase $D_0$ in the proof,
since this only shrinks the second cost. Take it large
enough for [(5) of the one-row estimate](DOMINANT-ACTIVATION.md#22-a-wrong-gate-at-the-largest-activation-scale)
with $b=1$ whenever $Z_+>D_0 A$. Thus at such a
positive step the row attaining $Z_+$ has a wrong gate.
If $Z_-\le K'A$, the margin there is at most $K'A^2$
since the other row can contribute at most $A Z_-$.
This gate belongs to the active union, so with
$\omega_*=\min_i\omega_i$,
\[
 R\ge\omega_* /(1+\exp(K'A^2)),\qquad
 a\cdot g=\sum_i\beta_i m_i\le R\log(1/R)\le C_{K'}A^2R .     \tag{3}
\]
For the middle inequality use $m_i\le\log(\omega_i/\beta_i)$
on that union and Jensen's inequality with weights
$\beta_i/R$. Inactive inputs have margin zero. This proves
(3) even when no residual has a constant lower bound.

Call a state covered when $Z_-\le KA$. At every
uncovered state with $Z_-\le K'A$, above the cutoffs,
\[
                 (A'^2-A^2)_+\le \|\Delta a\|^2+C P .         \tag{4}
\]
Indeed the exact increment is $2\eta a\cdot g+\|\Delta a\|^2$.
Use (3) when $V<\rho$ and the second term of (2) otherwise.

## 2. Cheap intervals

Use the proof of [the high interval lemma](DOMINANT-ACTIVATION.md#3-a-cheap-high-interval)
with the new definition of coverage and budget
$Q=\|\Delta a\|^2+P^0$, where $P^0$ omits the cutoff
$A\ge M_0$ in (2). We give the changes, including why
(4) is needed only on a restricted part of the proof.

Choose the rise factor $F>6$ of
[§3.4 there](DOMINANT-ACTIVATION.md#34-the-rise-and-fall)
using $K$ and the data. Set $c=1/(2F)$ and $D=2F^2$.
Consider potential violations with
\[
    cM\le A\le DM,\qquad \eta\to0,\quad M\to\infty,\quad
                           \sum Q=o(M^2).
\]
Endpoints obey the same amplitude bounds. All the
following constants can depend on $c,D$. The estimate
on any consecutive uncovered stretch still holds. Namely,
its residual duration $\sum\eta R$ is bounded, and a
stretch starting late (elapsed ordinary time tending
to infinity from the start of the full interval) loses
at most $o(M^2)$ in squared readout radius. Indeed on
that stretch (2) contains the entire low-$V$ charge of
[the residual-clock proof](RESIDUAL-CLOCK-FIRST-PASSAGE.md#3-finite-high-readout-segments-on-the-residual-clock).
The late-window argument of [§3.1](DOMINANT-ACTIVATION.md#31-uncovered-intervals-and-late-states)
only uses the small sum of squared readout increments
for compactness on the preceding ordinary windows.
Neither argument requires positive radial variation.

**Cost of a band.** With no covered pre-step, the
residual duration bound gives $\sum\|\Delta u\|^2
=O(\eta M^2)$, which suffices by the imbalance identity.
Otherwise the alternatives of [§3.2](DOMINANT-ACTIVATION.md#32-there-is-a-bounded-row)
hold. If both maxima are $O(M)$ anywhere, the reverse
projection and forward stopping proof there propagate
this bound, and the large-readout decrease suffices.
Otherwise, on a subsequence, one fixed row $j$ covers
whenever there is coverage. Two different witnesses
would give both bounds by propagating the later one
backwards. The bound on uncovered durations now gives
$Z_j=O(M)$ everywhere and $\min Z_l/M\to\infty$ for
the other row $l$, where this minimum is over time.

No ordering of the readouts was used. In this last
case [§3.3](DOMINANT-ACTIVATION.md#33-the-bounded-row-stays-significant)
still gives $|a_j|/M$ bounded below on late suffixes
of the sequence. Indeed otherwise the other row has
a wrong height at least $\gamma cM/2$ by its activation
scale and carries magnitude at least $cM/2$. The bounded
row contributes $o(M^2)$ and the negative margin persists
on the preceding unit window by vanishing normalized
oscillations, contradicting the vanishing hinge integral.
This is exactly where the significance of the bounded
row is obtained. Its fixed sign on late suffixes, the
separator estimate and the forced partner estimate
therefore prove the same uniform bound
\[
                 \Delta I+c_*\sum S_k\le C\eta M^2
\]
on sufficiently cheap bands as in (7) there.

**Excluding a rise and fall.** Suppose $A$ starts at
$M$, reaches $FM$ or more and ends at most $2M$.
The first crossings of $3M$ and $FM$ are late, since
$\Delta A^2\le 2\eta/e+\|\Delta a\|^2$. There must be
a covered pre-step at or after the first $FM$ crossing.
Otherwise the uncovered late stretch loses a fixed
fraction of $M^2$. The last such covered pre-step has
$A\le(2+o(1))M$ by the same argument after its step
and $\max\|\Delta a\|=o(M)$.

Now take a row witnessing this last cover. On the
preceding interval its hidden squared norm can increase
**backwards** from the witness by at most
$(D^2+1)M^2$, since the imbalance increases backwards
by at most $\sum\|\Delta a\|^2$. The reversed
[active projection estimate](DOMINANT-ACTIVATION.md#32-there-is-a-bounded-row)
bounds its gate maximum throughout this earlier part by
\[
          C_{\rm proj}((K+B^2)D+\sqrt{D^2+1})M .
\]
Here the $B^2D$ allows the last forward step across an
activation boundary at $\eta\le1$, and $C_{\rm proj}$
depends only on the finite grid. Choose $K'>K$ larger
than this coefficient divided by $c$. This fixes $K'$
before the choice of $D_0$, the scale cutoff and step.

In particular (4) holds at every uncovered pre-step
from the first $3M$ crossing up to the first subsequent
$4M$ crossing. So some pre-step in this part is covered:
otherwise the total positive radial increment is
$o(M^2)$ instead of at least $(7-o(1))M^2$. The argument
uses (4) only on this rise. Now the two covered states
bracket the peak, with respective gate bounds $4KM$
and $3KM$ on the same row in the one-bounded-row case.
The constant-sign estimate (2) of the one-row proof
bounds its readout and gates between them by $C_4 M$,
where $C_4$ is independent of $c,D,F,K'$. The other
row at the peak has wrong contribution of magnitude
at least $\gamma(F-C_4)^2 M^2$. As in §3.4 there,
$\gamma(F-C_4)^2>2C_4^2+1$ was imposed in choosing $F$,
contradicting the late-window hinge estimate. In the
both-bounded case the rise is already impossible.

This proves both uniform conclusions by the same
contradiction with sequences of vanishing relative
budget. The [global band summation](DOMINANT-ACTIVATION.md#4-global-first-passage)
requires only these two conclusions, nonnegativity of
the added cost and inclusion of $\|\Delta a\|^2$ in
$Q$. Above $M_0$ the budget coincides with the one
just tested. Entering steps from below and low intervals
are treated separately as there. This proves (1) and
the stated convergence consequence.

## 3. A mixed sufficient condition

Fix $0<b,\alpha\le1$. Suppose that at each sufficiently
late high state at least one of the following holds:
\[
     Z_-\le KA,\qquad\text{or}\qquad
     \exists j:\ |a_j|\ge bA,\quad W_j\ge\alpha Z_+.          \tag{5}
\]
Then at sufficiently small fixed step both parameters
and readouts converge as in (1). For example the second
alternative includes comparable maxima when the row
of largest readout has a wrong gate of height at least
a fixed fraction of its own maximum. The alternatives
may hold on different steps.

To prove this choose $\rho$ with
$\sqrt\rho<\min(b,\alpha/4,1/4)$ and $\rho<\omega_*/4$.
If $V<\rho$, the smaller readout is less than $\sqrt\rho A$
since $R_1+R_2\ge R$. Thus in the second alternative $j$
must have the larger readout and the margin at its
wrong maximizer is strictly negative. This implies
$V\ge\omega_*/4$ since $\beta_i\ge\omega_*/2$, $R\le1$
and $a_j^2\ge A^2/2$. Hence the first cost in (2) vanishes.

After fixing $K'$ take $D_0$ so large that
$\alpha D_0>K'$ and $b\alpha D_0>K'+1$. In the second
cost's range the witness in (5) must attain $Z_+$ and
its partner has maximum at most $K'A$. The wrong margin
is then at most $-(b\alpha D_0-K')A^2$. Its residual
is at least $\omega_*/2$ while all positive contributions
to $a\cdot g$ total at most $1/e$. Thus $a\cdot g<0$
above a fixed cutoff and the second cost vanishes too.
This proves the claim.

Condition (5) has not been proved on arbitrary trajectories.
The residual term in (2) may still accumulate when both
gate maxima are large and the smaller readout carries
most of the residual on its exclusive inputs. The positive
radial term on the separate range may also accumulate.
The ordinary fixed-step probability limit on full Gaussian
support is not inferred from these results.

## 4. Verification

Independent AI review checked the reversed projection,
order of constant choices, active-union inequality and
the two uses of the late uncovered bound. The
[finite replay](verify_o8_either_row.py) runs with
`python -B verify_o8_either_row.py`. It checks 2,560
log-scale entropy comparisons (610 with $-\log R>1000$),
27 low-coverage and 36 radial exclusions with rational
test data, and 21,760 backwards square comparisons.
These are algebraic checks. They do not validate the
long-time statements by simulation or provide an explicit
step cutoff.
