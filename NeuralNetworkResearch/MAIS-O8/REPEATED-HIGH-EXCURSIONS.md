# O8 — eliminating the positive radial cost by counting repeated excursions

Use the simultaneous logistic update of
[the either-row estimate](EITHER-ROW-AND-RADIAL-COST.md)
at fixed $L\ge4$ and $0<\varepsilon\le1$. Reset after
the last training death. Assume two survivors with
infinitely many readout sign changes on both, and no
finite-time readout zeros. Write
\[
 \begin{gathered}
 z_{ji}=[u_j\cdot x_i]_+,\qquad Z_j=\max_i z_{ji},\quad
 Z_-=\min(Z_1,Z_2),\qquad Z_+=\max(Z_1,Z_2),\\
 A=\|a\|,\quad N^2=A^2+\sum_j\|u_j\|^2,\quad I=N^2-2A^2,\quad
 S=\|\Delta a\|^2+\sum_j\|\Delta u_j\|^2,\\
 m_i=y_i\sum_j a_j z_{ji},\quad
 \beta_i=\omega_i/(1+\exp m_i),\qquad
 R_j=\sum_{z_{ji}>0}\beta_i,\quad
 R=\sum_{i:\exists j,\ z_{ji}>0}\beta_i,\quad
 V=\frac{\sum_j a_j^2 R_j}{A^2R}.
 \end{gathered}
\]

**Theorem.** Fix $K\ge1$, $0<\rho<1/4$. For data and
cutoff dependent $M_0,C$ and all sufficiently small fixed
positive steps, put
\[
 P_k=\eta A_k^2R_k\,\mathbf1_{\{A_k\ge M_0,\ Z_{-,k}>KA_k,\,
                       V_k<\rho,\ \min_i m_{i,k}<0\}} .
\]
Then on every horizon
\[
       \max_{k\le n}N_k^2+\sum_{k<n}S_k
                        \le C_{\rm init}+C\eta\sum_{k<n}P_k .   \tag{1}
\]
In particular summable $P$ gives convergence to a finite
balanced zero-readout endpoint. There is no cost for
positive radial variation. The remaining charge requires
a negative margin, poor residual coverage and both
activation maxima large compared with the joint readout.

We use [the exclusive input clock](EXCLUSIVE-INPUT-CLOCK.md)
on intervals where $Z_->KA$. The same proof with the original
[residual clock](RESIDUAL-CLOCK-FIRST-PASSAGE.md) gives
(1) with the negative-margin restriction removed from $P$.
The contribution here is to avoid paying for the climb
through a fixed range of positive gate scales.

The proof allows an isolated cheap rise followed by a
fall. If one occurs, the descending portion
must supply a state with a small activation maximum on
one row. Reaching another high peak after such a state
requires squared motion on the intervening lower part.
The key accounting point is that the intervals paying
these costs have bounded overlap even as the number of
scales grows.

## 1. Inputs at a fixed high scale

Call a state covered if $Z_-\le K A$. Write
\[
 P_k^0=\eta A_k^2R_k\,\mathbf1_{\{Z_{-,k}>KA_k,\,
                       V_k<\rho,\ \min_i m_{i,k}<0\}},\qquad
 Q_k=\|\Delta a_k\|^2+P_k^0 .
\]
Use $M$ for an amplitude scale. The following facts apply
on intervals with $cM\le A\le DM$ on **all states**, for
any fixed $0<c<1<D$. The statements about sequences use
$\eta\to0,\ M\to\infty,\ \sum Q_k=o(M^2)$. Intervals
and subintervals count steps by the half-open convention,
including both endpoints in assertions about the states.

* On every subinterval with uncovered pre-steps the
  normalized hidden displacement is bounded, and
  $\sum_j\sum\|\Delta u_j\|^2=O(\eta M^2)$ there.
  If the start is late, meaning its elapsed time from
  the beginning of the whole interval in increments of
  $\eta$ tends to infinity, then normalized squared radius
  $A^2/M^2$ loses at most $o(1)$ on that subinterval.
* At any late state the normalized oscillation of both
  the readouts and the hidden vectors tends to zero on
  the preceding unit of elapsed time, with
  $\sum\eta E_k\to0$ there for
  $E=\sum_i\omega_i[-m_i/M^2]_+$.
* If a pre-step is covered then, on a subsequence, either
  both maxima are $O(M)$ throughout and the radius
  decreases, or a fixed row $j$ is the only witness to
  coverage, $Z_j=O(M)$ throughout, and
  $\min_k Z_{l,k}/M\to\infty$ for its partner $l$.
  In this latter case $j$ keeps one readout sign on
  every suffix starting late.

Here are the details linking these facts to the preceding
estimates. The ordinary-time compactness in
[§3.1 of the one-row estimate](DOMINANT-ACTIVATION.md#31-uncovered-intervals-and-late-states)
uses only $\sum\|\Delta a\|^2=o(M^2)$ and the range of
$A/M$. It gives the second assertion. On a consecutive
uncovered piece we have the entire budget of
[§5 of the exclusive input clock](EXCLUSIVE-INPUT-CLOCK.md#5-arbitrary-durations-and-first-passage).
Its compactness statements hold for the fixed radius range
$[c,D]$ as stated there. In its arbitrary-duration argument
replace $25$ by $D^2$ in the upper radius bounds and
use $c^2$ in the lower ones. Prior to the first small
hinge the ordinary duration is bounded by the telescope
\[
  \Delta(A^2/M^2)\le-2\eta E+2\eta/(eM^2)
                                          +\|\Delta a\|^2/M^2.
                                                               \tag{2}
\]
Thereafter use the strict gain on completed clock pieces
and restart at zero hinge between clock durations one and
$3/2$ whenever at least two remain. This gives bounded
total clock duration, hence the first displacement and
squared increment bounds by (3) there. For the late-start
conclusion prepend $o(1)$ ordinary duration to start at
$E=o(1)$ by the preceding-window assertion. This adds
$o(1)$ to the normalized full budget, whether or not
the extra pre-steps are covered, and changes the radius by
$o(M)$. The sequential no-loss statement on bounded clock
pieces then gives the claim, since there are boundedly
many pieces with zero-hinge restarts.

The proof of the third assertion is
[the two cases of the either-row estimate](EITHER-ROW-AND-RADIAL-COST.md#2-cheap-intervals)
before its rise-and-fall argument. In detail a common state
with both maxima $O(M)$ propagates backwards by projection
and forwards by stopping at squared hidden cost $M^2$,
which cannot be reached because of the large-readout
decrease. Two different covered witnesses give such a
common state by projecting backwards from the later one.
For a single witness, the uncovered gap displacement bound
gives $Z_j=O(M)$ throughout. If $|a_j|/M\to0$ at any
late states, $|a_l|/M\ge c/2$ there. The
[wrong-gate bound](DOMINANT-ACTIVATION.md#22-a-wrong-gate-at-the-largest-activation-scale)
forces a wrong activation at least $\gamma |a_l|$,
giving negative margin of order $M^2$ which persists
on the preceding unit window by vanishing oscillation.
This contradicts the hinge integral. Thus on a late suffix
$|a_j|/M$ stays bounded below after a subsequence, and
$\max\|\Delta a\|=o(M)$ gives the fixed sign.

We will also use the same uniform band cost as in
[that proof](DOMINANT-ACTIVATION.md#3-a-cheap-high-interval):
there are fixed $C,\delta_0,c_*>0$, an upper step bound
and a lower scale bound for which
\[
   cM\le A\le DM,\qquad \sum Q_k\le\delta_0 M^2
   \quad\Longrightarrow\quad
           \Delta_{\rm interval} I+c_*\sum S_k\le C\eta M^2 .  \tag{3}
\]
Indeed if this fails take a sequence as above with the
left side divided by $\eta M^2$ unbounded above. A wholly
uncovered interval is handled by the first assertion,
the both-bounded case by the radius decrease. Otherwise
discard a slowly increasing initial ordinary duration,
retaining unbounded normalized cost because the one-step
upper cost is $O(\eta^2 M^2)$ for $c_*\le1/2$. On the
remaining late suffix use the third assertion. The
fixed-sign separator and projection bound give
$\sum\eta R_j=O(1)$ since $|a_j|/M$ stays bounded below.
The offset $a_j z_{ji}$ then satisfies the
[finite partner estimate (4)](DOMINANT-ACTIVATION.md#21-one-arbitrary-partner-on-a-finite-interval)
with a fixed constant in its hypotheses, bounding the
normalized cost on this suffix. This proves (3). None
of these arguments used a positive radial cost.

## 2. Two consecutive excursions at the same level

Choose a fixed $F>6$ sufficiently large as detailed below.
At a level $M$ call a maximal nonempty run of **states**
with $A\ge M$ an excursion. Use the states in $[0,n]$.
It is internal if it touches neither end. For an internal
excursion on states $[a,b]$ use for its budget the steps
$[a-1,b+1)$, including both the entering and leaving steps.
It is significant if it reaches $3M$, large if it reaches
$FM$, and very large if it reaches $F^2 M$. In this section
a cheap excursion is internal, significant, not very large,
and its budget is at most $\delta M^2$ for a small fixed
$\delta>0$ to be chosen. We use two uniform facts.

**End of a cheap excursion.** There is a covered state
after or at the first maximum, at or before the last
pre-step $b$, and from the last such covered state through
$b+1$ the radius is at most $2M$.

Indeed otherwise take violating sequences with
$\sum Q=o(M^2)$ and apply §1 on $[a-1,b+1]$ with range
$[1/2,2F^2]$. This range follows from the jump bound
$\max\|\Delta a\|=o(M)$ at both ends. The first maximum
is late by (2) and significance. If there were no covered
state, the uncovered late suffix would lose a fixed
amount of normalized radius. The same late no-loss
argument from every state after the last cover bounds
the radius by $(1+o(1))M$ on that suffix, including
the last cover by the single jump bound. This proves
the uniform claim by contradiction.

**Cost between two excursions.** Suppose two consecutive
significant excursions are cheap and the second is large.
Let $p$ be the first state reaching $3M$ on the second.
Let $s$ be the last covered state at or before $p$ but
no earlier than the first excursion's last covered state.
In particular $s$ exists. Then
\[
                        \sum_{s\le k<p} S_k>M^2 .              \tag{4}
\]
All states on $[s,p]$ have radius at most $4M$: use the
first fact, the absence of intervening significant
excursions and the one-step bound into $p$. If $s=p$
the sum in (4) is zero, so that case is excluded too.

Suppose (4) fails along violating sequences, with the
two cheap budgets $o(M^2)$, $\eta\to0$ and $M\to\infty$.
At $s$ take a witnessing row $j$, so $Z_{j,s}\le4KM$.
Along $[s,p]$ its hidden squared norm rises above its
initial value by at most $17M^2$ since
\[
 \|u_{j,k}\|^2-\|u_{j,s}\|^2
  =a_{j,k}^2-a_{j,s}^2+
             \sum_{s\le i<k}(\|\Delta u_{j,i}\|^2-(\Delta a_{j,i})^2).
\]
The [active projection bound](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates)
gives $Z_{j,p}\le C_{\rm proj}(4K+\sqrt{17})M$.
Crucially this bound is independent of $F$ and needs
no lower radius bound in the intervening interval.

At the second excursion the first maximum is late,
as is $p$, by (2). The third assertion of §1 applies
with a covered state after or at the maximum. The
both-bounded case is impossible because this excursion
rises. In the remaining case the unique witness must be
$j$ since its maximum at $p$ is $O(M)$ and the other
maximum is uniformly divergent in units of $M$. Let
$t$ be the second excursion's last covered state after
or at its maximum. Then $Z_{j,t}\le2KM$.
On $[p,t]$ row $j$ has fixed sign, so
[the two endpoint estimate (2)](DOMINANT-ACTIVATION.md#1-a-constant-sign-row-between-two-small-endpoints)
gives
\[
      |a_j|+Z_j\le C_4 M,\qquad
      C_4=C_0(6+2K+C_{\rm proj}(4K+\sqrt{17})) .              \tag{5}
\]
At the maximum the other row has magnitude at least
$(F-C_4)M$. Choose $F$ in advance so that
$F>C_4+1$ and $\gamma(F-C_4)^2>2C_4^2+1$.
Its wrong gate from §1 then gives a negative margin
of order $M^2$ even after allowing the entire contribution
of $j$. This persists over the preceding unit window
by the late oscillation conclusion of §1. The contradiction
proves (4). The constants in (5) are independent of the
fixed upper radius $2F^2$ used in the compactness proof.

Fix this $F$. By the sequential arguments there is a
common $\delta>0$, upper step bound and lower scale
bound for both facts. We can take $\delta<1/16$.

## 3. Counting across levels without a logarithmic factor

Take $M_i=F^i M_0$ for $i\ge0$, with $M_0$ above the
thresholds just chosen and that of (3) at
$c=1/(2F)$, $D=2F^2$. Write $n_i$ for the number
of large excursions at level $M_i$, including initial
and terminal ones. We claim
\[
        \mathscr N:=\sum_{i\ge0} M_i^2 n_i
           \le C\left(A_{\max}^2+\sum_{k<n}(S_k+P_k)\right),
            \qquad A_{\max}=\max_{k\le n}A_k .                \tag{6}
\]
Only levels $M_i\le A_{\max}$ can contribute.

For a fixed level, each large excursion that is first
among significant ones costs at most one exception.
Otherwise examine this excursion and the preceding
significant one. If either is not cheap, allow a charge
to that excursion, which can be used at most twice.
Otherwise charge (4) on its interval $[s,p)$. Sum all
these charges with the following multiplicities.

* First exceptions and excursions touching either endpoint
  cost $O(A_{\max}^2)$ by geometric summation.
* The number of very large excursions at level $i$ is
  at most $n_{i+1}$. Each contains a large excursion of
  the next level and the containing excursions are
  disjoint. Including multiplicity two, these cost at
  most $2\mathscr N/F^2$.
* Consider internal, significant, not very large excursions
  failing their budget. If the entering pre-step has
  $A<M_i/2$, charge $M_i^2$ to its squared readout jump.
  For any fixed jump, the sum of such squares over all
  levels is at most $4\|\Delta a\|^2/(1-F^{-2})$. Otherwise
  every pre-step of this budget is in
  $[M_i/2,F^2 M_i)$ in readout norm, giving bounded overlap
  across levels. At a single level the entering-through-exit
  step sets are disjoint. For level zero the entering
  pre-step may be below $M_0$ where $P^0$ exceeds $P$.
  The extra charge there is at most $\eta M_0^2$, absorbed
  by half the failed budget by taking $\eta<\delta/2$.
  At higher levels all these pre-steps are above cutoff.
  Thus the total cost here is $O(\sum(S+P))$.
* Each nonempty interval $[s,p)$ in (4) begins at a
  covered state, has no covered state on $(s,p]$, and has
  a subsequent covered state before the second excursion
  exits. Denote the first covered state after $s$ by $t$.
  The interval is contained in $[s,t)$, with $s,t$
  consecutive covered states of the whole trajectory on
  the horizon. Moreover $t$ is in that second excursion,
  so $M_i\le A_t<F^2 M_i$. For a fixed such pair $s,t$
  there is at most **one** possible level. At each
  level only one excursion contains $t$. If two
  levels $i<h$ were charged, the level-$h$ excursion
  containing $t$ would lie inside the level-$i$ one.
  Since the former reaches $FM_h\ge F^2M_i$, the
  latter would be very large, contradicting cheapness.
  Thus the intervals are disjoint across all levels
  and (4) charges at most $\sum S$.

Absorb $2\mathscr N/F^2$ to prove (6). Starting the motion
estimate at the last covered state before $p$ is essential
to this multiplicity argument.

## 4. Summing the finite band costs

Use the [bounded-readout finite estimate](BOUNDED-READOUT-CONVERGENCE.md#6-a-deterministic-estimate-on-finite-intervals)
with cap $F M_0$, decreasing the step bound after
the choice of the levels. Mark the large excursions at
level zero. Use their steps including the entering and
leaving steps when present. There are $n_0$ such pieces
and at most $n_0+1$ complementary intervals. All states
of the latter, including endpoints, have $A\le F M_0$.
The entering steps from below $M_0$ cost $O(\eta^2M_0^2)$
each in $\Delta I+c_*\sum S$ by the imbalance identity.
Reduce $c_*$ for the bounded-readout estimate if needed.

Divide the remaining steps of the marked excursions as
follows. At the current pre-step choose the unique shell
$M_i\le A<F M_i$. Take steps until first reaching one
of the following, including the step into that event.

* The new radius is below $M_i/F$ or at least $F^2 M_i$.
* The sum of $\|\Delta a\|^2+P$ on the band is at least
  $\delta_0 M_i^2$.
* The marked excursion ends, or the horizon is reached.

Continue at the next state while steps remain. All
pre-steps of these bands have $A\ge M_0$. Every band
costs at most $C\eta M_i^2$ by applying (3) before
the last step, and bounding that one step from the
imbalance identity and its pre-step radius bound.

The sum of the squared starting scales of the bands is
at most
\[
                 C\left(\mathscr N+A_{\max}^2+
                                  \sum_{k<n}(S_k+P_k)\right).
\]
Indeed a budget crossing can always pay for its band
by disjointness. For each remaining band starting in
shell $i$ and exiting upwards, the crossing state at
or above $F^2M_i$ belongs to a large excursion at level
$i+1$. Distinct such bands at the same level give
distinct excursions since the later start was below
$M_{i+1}$. For a downward exit with $i\ge1$ the
band's starting state belongs to a large excursion
at level $i-1$ and the exit ends that excursion or
occurs after its end. Again the assignment is injective
at fixed $i$. A band ending by return below $M_0$ also
fits this downward count for $i\ge1$, and for $i=0$
there is at most one such band per marked piece.
The single horizon remainder uses $A_{\max}^2$ once.
Shifting levels changes the constants only by fixed
powers of $F$.

The low pieces cost $O(\eta(n_0+1))$ in total by the
cited finite estimate. Summing the bounds and applying
(6), we have
\[
    I_n+c_*\sum_{k<n}S_k\le I_0+C\eta
            \left(1+A_{\max}^2+\sum_{k<n}(S_k+P_k)\right).
\]
Absorb $C\eta\sum S_k$ for sufficiently small step.
The [individual excursion bound](TWO-REVERSERS-LARGE-READOUTS.md#5-iteration-and-proof-of-the-theorem)
gives $\max_{k\le n} N_k^2\le C_{\rm init}+C\max_{k\le n}(I_k)_+$
for the two infinitely reversing units since each imbalance
is bounded below. Apply the last inequality on all prefixes
and absorb the $A_{\max}^2$ term, then use the resulting
bound and the lower bound for $I$ at the horizon. This
proves (1). Boundedness and square summability of the
increments yield the convergence assertion by the separator
and [square-sum convergence](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence).

## 5. Verification scope

Independent AI review checked the use of the clock,
uniform constants, excursion counts and absorptions,
and supplied the sharper disjointness argument in §3.
The replay checked 19,807 finite words and 1,833 returns.
Run `python -B verify_o8_repeated_excursions.py` for exact
checks of the level counts, budgets, multiplicities and
shell assignments on finite words. The script tests
the combinatorial accounting, including skipped levels
and censored endpoints. It does not simulate the
compactness arguments or verify the asymptotic thresholds.
The remaining high charge in (1) is not bounded here.
