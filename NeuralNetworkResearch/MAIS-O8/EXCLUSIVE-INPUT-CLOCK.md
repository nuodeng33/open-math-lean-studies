# O8 — removing high residual costs at all nonnegative margins

Use the [simultaneous two-survivor setting](EITHER-ROW-AND-RADIAL-COST.md)
with $L\ge4$, positive diversity, both readouts reversing
infinitely often, and no finite-time readout zeros. Time
is reset after the last training death. Let
\[
 \begin{gathered}
 z_{ji}=[u_j\cdot x_i]_+,\qquad m_i=y_i\sum_j a_j z_{ji},
 \qquad \beta_i=\omega_i/(1+\exp m_i),\\
 R_j=\sum_{z_{ji}>0}\beta_i,\qquad
 R=\sum_{i:\exists j,\ z_{ji}>0}\beta_i,\qquad
 A=\|a\|,\quad V=\frac{\sum_j a_j^2R_j}{A^2R},\\
 N^2=A^2+\sum_j\|u_j\|^2,\qquad
 S=\|\Delta a\|^2+\sum_j\|\Delta u_j\|^2,\qquad
 \mathcal B=\{\min_i m_i<0\}.
 \end{gathered}
\]
A training input is exclusive if active in precisely one
row, shared if active in both. Inactive inputs have zero
margin. A state outside $\mathcal B$ can have many ties.

**Theorem.** Fix $0<\rho<1/4$. There are $M_0,C$ and a
small positive upper bound on the step, depending only on
the data and $\rho$, such that at every sufficiently small
fixed step and every horizon,
\[
 \max_{k\le n}N_k^2+\sum_{k<n} S_k
 \le C_{\rm init}
    +C\eta^2\sum_{k<n} A_k^2 R_k\,
         \mathbf1_{\{A_k\ge M_0,\ V_k<\rho,\ \mathcal B_k\}} . \tag{1}
\]
The initial constant can depend on the trajectory.
In particular, finite total cost implies convergence to
a finite balanced zero-readout endpoint. The previous
[high-state estimate (15)](BOUNDED-READOUT-CONVERGENCE.md#7-consequence-for-unbounded-excursions)
required no negative margin in the cost.

One may take $\rho<\omega_*/4$ with $\omega_*=\min_i\omega_i$.
In this case every remaining charged state has an
**exclusive wrong activation on the smaller-readout row**.
In fact a negative margin on an input active on the
larger row gives $V\ge\omega_*/4$ since $R\le1$.
This also shows that only strict negative margins matter
for (1). We impose no lower bound on the other margins
in the proof.

## 1. A modified time parameter

On a band with $c\le A/M\le D$ at all states for fixed
$0<c<D<\infty$, put $r=a/M$, $w_j=(u_j-u_{j,0})/M$,
$b_{ji}=z_{ji}/M$, $b_i=(b_{1i},b_{2i})$ and
$E=\sum_i\omega_i[-m_i/M^2]_+$. We use the
[two-time estimates](RESIDUAL-CLOCK-FIRST-PASSAGE.md#1-a-two-time-inequality).
They apply with these fixed radius bounds, replacing
the bound 5 by $D$ in the gate speeds.

On a pre-step with $E>0$ retain every active input, counting
each once. With $E=0$ retain the shared inputs and put each
exclusive input of row $j$ in a separate list $D_j$.
Let $T$ denote the retained set and put
\[
 p=\sum_{i\in T}\beta_i+
                  \sum_j |r_j|\sum_{i\in D_j}\beta_i,\qquad
 \tau_{s,t}=\sum_{s\le k<t}\eta p_k .                         \tag{2}
\]
These lists change the clock and the proof only. The
actual update always uses every active input. A separate
input has $y_i=\operatorname{sgn}(r_j)$, because it is
exclusive at nonnegative margin. In particular its hidden
update is $+\eta |r_j|\beta_i x_i$ in normalized units.
We have $0<p\le\max(1,D)$ and
\[
 \|\Delta w_j\|\le C\eta p,\qquad
      \sum_j\|\Delta u_j\|^2\le C\eta^2 M^2 p .              \tag{3}
\]
Readouts need not have bounded speed on this clock.

We prove the following sequential assertions on bands
with $\eta\to0$, $M\to\infty$, both endpoints included,
\[
 E_0\to0,\quad \sum\|\Delta r\|^2\to0,\quad
 \tau_{0,n}\le2,\quad
         \sum_{k<n:\ E_k>0,\ V_k<\rho}\eta R_k\to0.           \tag{4}
\]
Every subinterval loses at most $o(1)$ in $\|r\|^2$,
uniformly. Every interval of clock duration $1/3$ has a
zero of $E$ for sufficiently late members. If the total
duration is at least one, the full squared-radius gain
has strictly positive lower limit.

## 2. Common signs at zeros of the hinge

Every maximal run of pre-steps with positive hinge has
ordinary duration $o(1)$ uniformly, where ordinary time
advances by $\eta$ per iteration. Indeed $p=R\ge\omega_*/2$
there so its duration is bounded. Include the preceding
step when present. The resulting interval begins with
hinge tending to zero. If its duration had a positive
limit along a subsequence, the
[ordinary-window compactness argument](RESIDUAL-CLOCK-FIRST-PASSAGE.md#2-a-bounded-window-in-ordinary-step-time)
would give uniform subsequential limits for $r,w$,
with $w$ constant. The hidden velocities are bounded
in ordinary time so converge weakly to zero. Yet
with $v=(0,-1,1)$ the updates give
\[
             \sum_j r_j v\cdot\Delta w_j
                       \ge\eta R\,\|r\|^2 V.                 \tag{5}
\]
By (4) the right side summed on the run has a strictly
positive lower limit, contradicting uniform convergence
of $r$ and weak convergence of the velocities. This
also proves the zero-density assertion, since the mesh
of (2) tends to zero.

For every state $s$ use the latest state $e(s)\le s$
of zero hinge, or state zero if none exists yet. We have
$\eta(s-e(s))=o(1)$ uniformly. Both the normalized
squared radius and the readout vector change by $o(1)$
from $e(s)$ to $s$, by (4) and (6) of the two-time
estimates in ordinary time. There the initial hinge is
at most $E_0$ and the gate error is quadratic in elapsed
time. The same holds between consecutive zero-hinge
states, including a possible step into the final state.

At any zero of $E$ in these bands the two readouts
have **opposite** signs for all sufficiently late
members. To see this, put $Z=\max_{j,i}z_{ji}$ and
fix a large data constant $K_0$. At $Z\le K_0 A$
the [large-readout decrease theorem](TWO-REVERSERS-LARGE-READOUTS.md)
forces a strictly positive hinge. At $Z>K_0 A$, choose
$K_0$ sufficiently large to apply the
[wrong-gate estimate (5)](DOMINANT-ACTIVATION.md#22-a-wrong-gate-at-the-largest-activation-scale)
to a row attaining $Z$. It has an active input of wrong
label. If the two signs agreed its margin would be
negative. These are pointwise implications along the
prescribed reversing paths and require no uniform tail
index over different paths.

The two opposite-sign quadrants within $\|r\|\ge c$
are at distance at least $\sqrt{2}c$ from one another.
Thus one sign vector $\sigma$ applies at **all** zeros
of $E$ in a given band satisfying (4), for sufficiently
late members with a zero. After taking a subsequence
this vector can be fixed. From the first zero onwards
$\sigma_j r_j\ge-o(1)$ uniformly, even on positive-hinge
runs. We do not claim that the small readout never
crosses zero there. When there is no zero the duration
is $o(1)$ and the radial statement already follows.

## 3. Radial comparison with the separate inputs

For $s$ with $E_s=0$ define
\[
 \begin{split}
 J_{s,t}&=\sum_{k=s}^{t-1}\eta\sum_{i\in T_k}
         \beta_{i,k}y_i\, r_s\cdot(b_{i,k}-b_{i,s}),\\
 D_{s,t}&=\sum_{k=s}^{t-1}\eta\sum_j
       |r_{j,s}|\sum_{i\in D_{j,k}}\beta_{i,k} b_{ji,k}.
 \end{split}
\]
Then
\[
 r_s\cdot(r_t-r_s)\ge J_{s,t}+ D_{s,t},\qquad
      |J_{s,t}|\le C\tau_{s,t}^2,\qquad D_{s,t}\ge0 .          \tag{6}
\]
For retained inputs the initial signed projection is
nonnegative even if the input was inactive at $s$.
The remaining terms give exactly $D_{s,t}$ by the
common signs at zeros. The bound on $J$ follows from
(3) and the retained mass in (2).

Using $e(s)$ and the negligible first run before any
zero gives uniformly
\[
 \|r_t\|^2-\|r_s\|^2\ge\|r_t-r_s\|^2-C\tau_{s,t}^2-o(1).       \tag{7}
\]
For a subinterval starting before the first zero and
ending later, start the comparison at that first zero.
Partition into pieces of clock lengths at most $h$ plus
the mesh, using at most $1+2/h$ pieces. Sum (7), then
take the sequence limit at fixed $h$ and let $h$ tend
to zero. This proves the uniform radial lower bound.

## 4. The strict gain

Suppose a sequence in (4) with durations tending to
$T_*\in[1,2]$ has total squared-radius gain tending to
zero. By the lower bound on every subinterval the
squared radius is uniformly asymptotically constant.
Equation (7) gives equicontinuity in the limit of the
interpolated readouts, with every limit Lipschitz.
The hidden paths are uniformly Lipschitz by (3).
Take uniform limits, still written $r,w$, after constant
extension or restriction to a common time interval.

### 4.1. Where the separate inputs can move

Pair consecutive zero-hinge states $s,t$ and include
a last interval from the last zero to the terminal
state if needed. Each such piece has at most one
pre-step with separate inputs, its first. By (6)
\[
 \|r_t\|^2-\|r_s\|^2
   \ge 2\eta\sum_j |r_{j,s}|
        \sum_{i\in D_{j,s}}\beta_{i,s} b_{ji,s}
                  -C\tau_{s,t}^2 .                           \tag{8}
\]
No approximation error per piece appears here.
Their maximum duration tends to zero by §2, so the sum
of squared durations does too. Summation from the first
zero, with no separate inputs before it, yields
\[
       \sum_{k,j}\eta |r_{j,k}|
                    \sum_{i\in D_{j,k}}\beta_{i,k} b_{ji,k}
                                         \longrightarrow0 .   \tag{9}
\]

On clock intervals extract weak limits of the bounded
densities
\[
   \frac{\mathbf1_{\{i\in T\}}\beta_i}{p},\quad
   \frac{\mathbf1_{\{i\in T,\ z_{ji}>0\}}\beta_i}{p},\quad
   \frac{\mathbf1_{\{i\in D_j\}}|r_j|\beta_i}{p},
\]
denoting them by $\lambda_i,\lambda_{ji},\nu_{ji}$.
The [translated gate argument](RESIDUAL-CLOCK-FIRST-PASSAGE.md#22-the-sign-of-the-averaged-hidden-term)
applies since hidden displacements converge uniformly.
In detail take initial signed heights divided by $M$
converging to $\gamma_{ji}$ in the extended reals.
Changes of $b_{ji}$ from the initial position converge
uniformly to
\[
   B_{ji}(t)= [\gamma_{ji}+x_i\cdot w_j(t)]_+
                                      -[\gamma_{ji}]_+
\]
for finite $\gamma_{ji}$, and to $x_i\cdot w_j(t)$
or zero for positive or negative infinity respectively.
On open regions of strict positive limiting height the
density $\nu_{ji}$ vanishes by (9), first on compact
subintervals. On strict negative regions the gate is
off. Hence $\nu_{ji}$ is supported on the zero set of
the translated signed height, up to null sets, including
when $r_j$ tends to zero. At almost every time on this
zero set $x_i\cdot\dot w_j=0$ by the level-set derivative
property. Thus
\[
 \dot w_j=r_j\sum_i\lambda_{ji} y_i x_i+\sum_i\nu_{ji}x_i,
 \qquad
 \sum_i\lambda_i y_i\,r\cdot\dot B_i
                                 =\sum_j\|\dot w_j\|^2 .       \tag{10}
\]
Indeed $\lambda_{ji}=\lambda_i$ on strict positive regions
and vanishes on strict negatives. At ties all relevant
gate derivatives vanish. The last term of the velocity
has zero inner product with the velocity itself by the
support property. No estimate of $\nu_{ji}$ by a
multiple of the limiting $|r_j|$ is required.

### 4.2. The contradiction

Pass (6) to the limit for any clock times $s<t$, using
nearby zero-hinge starting states as in (7). The uniform
convergence of gate **differences** allows testing the
weak limits. By constant norm,
\[
 0\ge r(s)\cdot(r(t)-r(s))
       \ge J(s,t)=\int_s^t\sum_i\lambda_i(u)y_i\,
                     r(s)\cdot(B_i(u)-B_i(s))\,du.
\]
At common Lebesgue points of the densities and points
of differentiability of the gate changes, (10) gives
\[
          \lim_{h\downarrow0}2J(s,s+h)/h^2
                           =\sum_j\|\dot w_j(s)\|^2 .
\]
Consequently all hidden velocities vanish almost everywhere.

On the other hand after the first zero, $\sigma_j r_j$
differs from $|r_j|$ by $o(1)$ uniformly. At a zero-hinge
pre-step, $\sum_j\sigma_j v\cdot\Delta w_j$ is at least
$\min(1,c)\eta p$ since a shared input sees both rows,
and separate inputs contribute their full clock mass.
On positive-hinge pre-steps
\[
  \sum_j \sigma_j v\cdot\Delta w_j
   \ge \eta \sum_j|r_j|R_j-o(1)\eta R
   \ge \eta(cV-o(1))R .
\]
The last step uses $r_j^2\le\|r\||r_j|$. The initial
positive-hinge run and the positive-hinge times with
$V<\rho$ have vanishing clock duration by §2 and (4).
Thus the signed separator projection increases over
the full segment by at least
$\min(1,c,c\rho)T_*-o(1)$, impossible for constant
hidden paths. This proves strict gain.

## 5. Arbitrary durations and first passage

Take $c=1/2,D=5$. By the sequential statements there
exist small positive $\delta,E_*,\lambda_*$, an upper
step bound and a lower scale bound for which every
band interval with
\[
      E_{\rm start}\le E_*,\quad \tau\le2,\qquad
      \sum\left(\|\Delta a\|^2+
          \eta A^2 R\mathbf1_{\{E>0,\ V<\rho\}}\right)
                                                     \le\delta M^2
\]
loses at most $1/8$ in normalized squared radius on
any subinterval. If $\tau\ge1$ it gains at least
$\lambda_*$ and has a zero of $E$ in every clock
subinterval of length $1/3$. Otherwise take a violating
sequence in (4), using $A\ge M/2$ to bound its last
sum. Step and scale choices include those in §2.

As in [the original high-band estimate](RESIDUAL-CLOCK-FIRST-PASSAGE.md#33-the-high-readout-estimate-for-arbitrary-duration),
before the first small hinge the ordinary duration is
bounded by the squared-radius telescope and the upward
change on any part is at most $\delta$ in normalized
squared radius. This uses $2/(eM^2)\le E_*$, increasing
the scale cutoff. This part has bounded clock duration
as well. On the remaining portion restart at zeros
between clock times $1$ and $3/2$ whenever at least
two units remain. The gain per completed piece bounds
their number. A final piece of duration at most two
obeys the subinterval estimate. The total duration is
bounded and no rise from $M$ to at least $2M$ followed
by a fall of $M/2$ from that higher value is possible,
taking $\delta<1$. By (3) the total squared hidden
increment cost is $O(\eta M^2)$, also allowing one
extra step from inside the band.

Now apply the [geometric accounting](RESIDUAL-CLOCK-FIRST-PASSAGE.md#5-charging-the-high-pieces-and-closing-the-bound)
with this budget. It uses the rise-and-fall exclusion,
the squared hidden cost per band and the fact that
every squared readout increment is charged. It does
not need an upper bound on the original residual
duration once the hidden cost is known. As in
[the finite low-interval assembly](BOUNDED-READOUT-CONVERGENCE.md#7-consequence-for-unbounded-excursions),
use the fixed bounded-readout estimate below the high
pieces. The additional cost at an entering step below
$M_0$ is at most $\eta M_0^2$ and is absorbed with the
piece count. This gives (1), including the low cutoff.
When its cumulative cost is bounded, the resulting
bound on $N$ gives a pathwise positive lower residual
on every surviving row. The separator and square
summability imply $\sum A^2<\infty$. Apply the
[cluster-point argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence).

This estimate permits long intervals of residual mass
from a weak row acting alone with correct labels. It
does not control repeated negative margins exclusive
to the weaker row. In particular it does not prove
that the strict probe-verdict probability has a limit
on the full Gaussian law.

## 6. Checks

Independent AI review checked the sign comparison, the
exact summation in (8), the support of the separate input
densities and the fixed-orientation separator argument.
Run `python -B verify_o8_exclusive_clock.py`. The
[finite replay](verify_o8_exclusive_clock.py) uses prescribed
rational weights for the local update identities and
inequalities, with 1,120 comparisons from nonnegative
margins including 128 reaching a negative pre-step.
It checks 2,560 separate and 3,072 shared inputs on
nonnegative pre-steps. It does not simulate logistic
trajectories with these weights, prove compactness by
computation or give a numerical step threshold.
