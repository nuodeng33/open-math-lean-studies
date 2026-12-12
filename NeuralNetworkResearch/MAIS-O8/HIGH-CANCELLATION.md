# O8 — reducing the remaining high cost to opposite signs and cancellation

Use the data, abbreviations and two infinitely reversing
survivors of [the repeated excursion estimate](REPEATED-HIGH-EXCURSIONS.md),
with nonzero finite-time readouts. In particular $L\ge4$,
$0<\varepsilon\le1$, $Z_j$ is row $j$'s maximum training
activation, $Z_-=\min_j Z_j$, $A=\|a\|$, $N$ the parameter
norm and $S$ the sum of squares of that step's parameter
increments. Recall
\[
 W_j=\max_{y_i a_j<0}z_{ji},\quad
 V=\frac{\sum_j a_j^2 R_j}{A^2R},\quad
 R_j=\sum_{z_{ji}>0}\beta_i,\quad
 R=\sum_{i:\exists j,\ z_{ji}>0}\beta_i,\quad
 \mathcal E=\sum_i\omega_i[-m_i]_+ .
\]
Use $j$ for the row of larger readout magnitude, breaking
ties by index, and $l$ for the other. A charged state
below never has a tie. The grid constant $\gamma>0$
is from [the finite shallow-gate estimate](MACROSCOPIC-WRONG-GATE.md#1-a-one-row-finite-estimate).

**Theorem.** Fix any $K\ge1$, $0<\rho<\omega_*/4$ and
$\xi>0$, where $\omega_*=\min_i\omega_i$. There exist
$M_0,C$ and a positive upper step bound depending only
on the data and these parameters such that for every
sufficiently small fixed step and every horizon,
\[
 \begin{split}
 \max_{k\le n}N_k^2+\sum_{k<n}S_k
    &\le C_{\rm init}+C\eta^2\sum_{k<n}A_k^2R_k
                                                \mathbf1_{\mathcal X_k},\\
 \mathcal X=\{A\ge M_0,\quad Z_->K A,\quad
      V<\rho,\quad 0<\mathcal E\le\xi A^2,\quad W_j>\gamma|a_j|\}.
                                                               \tag{1}
 \end{split}
\]
A finite accumulated cost implies convergence to a finite
balanced zero-readout endpoint. In particular it suffices
that these conditions never occur together on a tail.
Compared with the previous estimate, one need not pay for
either a large normalized negative margin or a shallow wrong
gate on the larger-readout row. Section 4 gives the geometric
implications on the remaining inputs.

## 1. The clock away from two exceptional cases

Call a state covered if $Z_-\le K A$ and shallow if
$W_j\le\gamma|a_j|$. Enlarge $K$ as needed in the
proof, which only decreases the right-hand cost. Put
$P^0=\eta A^2 R\mathbf1_{\mathcal X^0}$ where
$\mathcal X^0$ drops just the lower cutoff on $A$,
and $Q=\|\Delta a\|^2+P^0$.

On fixed bands $cM\le A\le DM$ with $0<c<1<D$,
consider sequences with $\eta\to0$, $M\to\infty$
and $\sum Q=o(M^2)$. The assertions about uncovered
stretches from [the excursion proof, §1](REPEATED-HIGH-EXCURSIONS.md#1-inputs-at-a-fixed-high-scale)
now apply on stretches with **neither covered nor shallow**
pre-steps. In particular their hidden squared increment sum
is $O(\eta M^2)$, and a stretch starting late loses
$o(M^2)$ at most in squared radius. Late means elapsed
ordinary time from the start of the full band tending
to infinity.

Here is why the further hinge restriction is harmless.
In [the exclusive clock proof](EXCLUSIVE-INPUT-CLOCK.md)
write $E=\mathcal E/M^2$. In its bounded-clock argument
every positive-hinge run still has bounded ordinary
duration, since $R\ge\omega_*/2$ there. If one has
duration bounded away from zero, include the preceding
step when available, starting with $E=o(1)$ as there.
Ordinary compactness gives both constant limiting hidden
paths and $\sum\eta E=o(1)$ on this run. Thus the
omitted steps with $\mathcal E>\xi A^2$ have total
ordinary duration at most $\sum\eta E/(\xi c^2)=o(1)$.
The separator contradiction is unchanged. Once all such
runs have vanishing duration, the proof of strict gain
also needs negligible **total** omitted clock duration.
For this, consider just the nonempty positive-hinge runs,
including their preceding step whenever present. These
step intervals are disjoint and have bounded total ordinary
duration, since each preceding step adds at most the
length of its run, and on the runs $R\ge\omega_*/2$.
The [ordinary two-time inequality (6)](RESIDUAL-CLOCK-FIRST-PASSAGE.md#1-a-two-time-inequality)
on such an interval $[s,t)$ of ordinary duration $d$
gives
\[
       \sum_{s\le k<t}\eta E_k
            \le d(E_s+1/(eM^2))+C d^2+
                              \tfrac12\sum_{s\le k<t}\|\Delta r_k\|^2
\]
where $r=a/M$. The maximum $d$ tends to zero, and
$E_s=0$ except possibly at the initial state with
$E_0=o(1)$. Summation proves $\sum\eta E=o(1)$ on the
whole bounded-clock piece. This gives the missing
negligible duration even with many runs. The restarts,
initial part before small hinge and application on a
late suffix are unchanged. When prepending a short
ordinary interval to a late start, charge its whole
low-coverage residual at cost $o(M^2)$ regardless of
its shallow or covered status.

## 2. Finite cost on a cheap band

There are $\delta_0,c_*>0$, a lower scale and an upper
step bound such that
\[
     cM\le A\le DM,\quad \sum Q\le\delta_0 M^2
      \quad\Longrightarrow\quad
         I_{\rm end}-I_{\rm start}+c_*\sum S_k\le C\eta M^2 ,   \tag{2}
\]
where $I=N^2-2A^2$. Both endpoints satisfy the range.
Constants can depend on $c,D$. As before we prove
this by ruling out sequences with negligible relative
budget and unbounded left side divided by $\eta M^2$.

**One bounded row throughout.** First suppose one fixed
row has $Z_i=O(M)$ on the whole interval. This case uses
only $\sum\|\Delta a\|^2=o(M^2)$. If the other row has
bounded ratio at any sequence of states, pass to that
subsequence. Both bounds then propagate backwards by
the reversed projection and forwards by the large-readout
decrease and first stopping argument of
[the one-row proof, §3.2](DOMINANT-ACTIVATION.md#32-there-is-a-bounded-row).
This gives bounded ordinary duration and (2). Otherwise
the other maximum divided by $M$ tends uniformly to
infinity. Then [§3.3 there](DOMINANT-ACTIVATION.md#33-the-bounded-row-stays-significant)
applies directly. The bounded row keeps significant
magnitude and one sign on a suffix starting late, by
ordinary-time compactness and the wrong gate at the
larger activation scale. The separator and projection
bound give a bounded active residual duration for this
row. The partner has bounded additive forcing cost in
units of $M^2$. As there one may discard an initial
ordinary interval increasing sufficiently slowly if
the normalized upper cost is unbounded. This proves
(2) on such sequences with a given fixed row bound.

**One bounded state.** Now suppose $Z_-/M$ is bounded
at just one state along the sequence, using a fixed
witness row by subselection. Its bound propagates
backwards over the entire earlier interval using the
same projection argument, since the backward increase
of its hidden square is at most $D^2M^2+\sum\|\Delta a\|^2$.
Propagate forwards until the sum of both hidden squared
increments after the witness first reaches $M^2$.
Through that step the sum is at most $2M^2$ for small
step by the pre-step bound on $A$. Forward projection
therefore bounds this same row's maximum in units of
$M$ through the stop. Apply the first case to this prefix.
The stop is impossible, since $\Delta I$ over the prefix
is at least $M^2-o(M^2)$ if it occurs. Thus the bound
persists, and the first case applies throughout. This
also proves the same one-sign conclusion on late
suffixes whenever a covered state occurs and the
both-bounded case has been excluded.

**Both activation maxima uniformly large.** The only
remaining subsequence has $\min_k Z_{-,k}/M\to\infty$.
There are no covers. Up to the first shallow pre-step,
or to the end if none, §1 gives the required cost.
At that pre-step the shallow row has magnitude at
least $cM/\sqrt2$ and hidden norm at least $Z_-/B$,
where $B=2L+1$. Apply the [relative-offset estimate, §4](RELATIVE-OFFSET-ESTIMATE.md#4-a-shallow-wrong-activation-as-the-offset-source)
on the remainder with cap $DM$. Its hypotheses hold
since the norm exceeds any fixed multiple of $M$ and
$\max\|\Delta a\|=o(M)$. This proves (2) also in the
last case. Decrease $c_*$ to fit the finitely many
bounds, using the data-only squared-increment coefficients
of the partner estimates.

## 3. Finding a covered return despite shallow states

Fix $K$ so $4K/B>9D_{\rm mac}$ with $D_{\rm mac}$ from
the [finite shallow-gate bound](MACROSCOPIC-WRONG-GATE.md#1-a-one-row-finite-estimate).
Use the [excursion definitions](REPEATED-HIGH-EXCURSIONS.md#2-two-consecutive-excursions-at-the-same-level)
with **significant** meaning a maximum at least $10M$
and a large factor $F>12$ chosen below. A cheap excursion
is internal, significant, has maximum below $F^2M$ and
budget at most $\delta M^2$ from entry through exit.

On such an excursion there is a covered state at or
after its first maximum, and from the last such cover
through the exit we have $A\le9M$. To prove the uniform
assertion use a violating sequence with relative budget
tending to zero and the range $[M/2,2F^2M]$. From the
**last** state at or above $8M$ to the first subsequent
state at or below $4M$ all pre-steps have
$4M<A\le(8+o(1))M$. The start is late by the squared
radius telescope (2) of the excursion proof. Suppose
none of these pre-steps is covered. If none is shallow,
§1 forbids this loss of radius. If one is shallow, at
that pre-step
\[
       |a_j|>4M/\sqrt2,\qquad
       \|u_j\|\ge Z_j/B>4KM/B .
\]
All remaining states through the exit have $A\le9M$.
The finite shallow-gate estimate with this cap keeps
$|a_j|>\sqrt2 M$ through the exit, impossible there.
This proves the asserted cover and tail bound.

For two consecutive significant excursions that are
cheap with the second large, take $p$ the first state
of the second at $A\ge10M$, and $s$ the last covered
state at or before $p$. The preceding cover ensures
existence. Then
\[
                            \sum_{s\le k<p}S_k>M^2 .           \tag{3}
\]
Indeed otherwise $A\le11M$ from $s$ through $p$, by the
tail bound and absence of intervening significant
excursions. The covered witness at $s$ has hidden
squared growth at most $122M^2$ through $p$. Hence
its gate maximum at $p$ is bounded by
$C_{\rm proj}(11K+\sqrt{122})M$ by
[active projection](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates).
As in the proof of (2), it is thus bounded in units of
$M$ throughout the second excursion. The both-bounded
case is impossible by its rise. The other maximum
divided by $M$ tends uniformly to infinity along the
violating subsequence. The witness row has fixed sign
from the late state $p$ through the last cover of this
excursion, at which its maximum is at most $9KM$.

Between those two states the [constant-sign estimate](DOMINANT-ACTIVATION.md#1-a-constant-sign-row-between-two-small-endpoints)
bounds the witness's magnitude and activation maximum
by $C_4 M$ with
\[
 C_4=C_0(20+9K+C_{\rm proj}(11K+\sqrt{122})).
\]
Choose $F$ in advance with $F>C_4+1$ and
$\gamma(F-C_4)^2>2C_4^2+1$. At the second maximum
the other row's wrong gate gives a wrong contribution
of magnitude at least $\gamma(F-C_4)^2 M^2$ as in the
[original two-excursion proof](REPEATED-HIGH-EXCURSIONS.md#2-two-consecutive-excursions-at-the-same-level).
The violation persists over the preceding unit of
ordinary time by vanishing normalized oscillation.
This contradicts the vanishing hinge integral there.
In particular the choice of $F$ is independent of the
later compactness thresholds. This proves (3).

Now use [the level count and shell summation](REPEATED-HIGH-EXCURSIONS.md#3-counting-across-levels-without-a-logarithmic-factor)
with this $F$, (2) at $c=1/(2F),D=2F^2$, and budget
$Q$. Use **only** actual covers $Z_-\le KA$ for the
last cover before $p$ and the next cover after it.
The disjointness argument still applies since the
next cover is in the second large but not very large
excursion. No level-counting argument needs the old
significance threshold three. The step from below the
lowest level adds at most $\eta M_0^2$ in $P^0$ and
the complementary intervals still use the fixed
bounded-readout estimate. Summation and absorption
therefore prove (1).

## 4. Structure at every remaining charged state

We have $|a_l|<\sqrt\rho A$, $R_j\le2\rho R$ and
$|a_j|\ge A/\sqrt2$. Since $\rho<\omega_*/4$, every
input active on $j$ has **strictly positive** margin.
At a maximizer $i$ of $W_j$, the two signs are thus
opposite and
\[
          |a_l|z_{li}> |a_j|W_j >\gamma A^2/2 .               \tag{4}
\]
In particular the larger row's wrong gate is shared
and strictly canceled by the smaller one. Every negative
margin is exclusive to $l$, with label $\operatorname{sgn}(a_j)$.
For each such input $t$,
\[
      |a_l| z_{lt}\le \xi A^2/\omega_*,
          \qquad z_{lt}/Z_l< 2\xi/(\gamma\omega_*) .           \tag{5}
\]

In fact fix an arbitrary residual threshold $\lambda>0$.
By choosing $\rho,\xi$ small and $M_0$ large, **all
inputs active in the union with $\beta_i\ge\lambda$
are exclusive to $l$ and collinear in the $(p,c)$ grid**
at every charged state. Choose $2\rho<\lambda$.
A nonnegative margin at such an input gives
$|a_l| z_{li}\le\log(1/\lambda)$ for $0<\lambda<1$.
Use (4) to bound $z_{li}/Z_l$ by
$2\log(1/\lambda)/(\gamma M_0^2)$. Use (5) for the
negative margins. If three of these inputs were
noncollinear, their three vectors $(1,p,c)$ would be
a basis, giving $\|u_l\|\le C\max z_{li}$ over the
three, with $C$ fixed by the finite grid. Choose both
ratios below $1/(BC)$, contradicting $Z_l\le B\|u_l\|$.
The case $\lambda\ge1$ is vacuous. Taking
$\lambda<\omega_*/2$ includes all negative margins.

The remaining possibility is accumulation of the cost
in this configuration. The statement does not rule out
infinitely many such states. The thresholds are fixed
before choosing the step and cannot be sent to limits
at a single fixed step.

## 5. A static configuration at every length

The remaining simultaneous conditions are compatible
at a single state for every $L\ge4$ and every positive
diversity. For the fixed cutoffs take
$a_j=M,\ a_l=-\nu M$ with $0<\nu<1/2$ small and
$M$ large. Set $Z=C M$ with $C$ sufficiently large
relative to $K,L,\gamma$ and use the affine preactivations
\[
       U_j=Z(c-L+2)-1/2,\qquad
       U_l=(U_j-\phi)/\nu,\qquad
       \phi=c-p+2(c-L+1).
\]
On $c\ge L-1$ both rows are active and the logit is
$M\phi$. Every margin there is at least $M$.
In particular $(L,L-1)$ is a wrong gate for $j$ of
height $Z-1/2$. On $c<L-2$ both are off. At $c=L-2$
only $l$ can be active and $U_j-\phi=p-L+7/2$.
The only negative margin in the grid is at
$(L-3,L-2)$, of size $-M/2$. There are no zero
preactivations. Thus $R\ge\omega_*/2$, $R_j\le e^{-M}$
and $V\le 2e^{-M}/\omega_*+\nu^2$. This proves the
claim by choosing $\nu$ first, then $M$. The example
does not establish persistence or infinitely many
returns. It shows why excluding the configuration by
the pointwise conditions of (1) alone is insufficient.

## 6. Checks

Independent AI review checked the relative-offset
application, the stopping order for one bounded state,
the last descent from eight to four and the modified
two-excursion constants. The omission of large hinges
uses the separate summation in §1. Run
`python -B verify_o8_high_cancellation.py`.
The [finite replay](verify_o8_high_cancellation.py)
checked 2,439 grid inputs for the static example, 9,498
noncollinear triples via exact affine interpolation,
and 1,200 final descents. The checks cover local
geometry and the descent indices only. No trajectory
convergence or probability limit is verified by
these computations.
