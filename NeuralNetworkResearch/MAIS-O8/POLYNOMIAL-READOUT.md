# O8 — a polynomial step condition with only a readout cap

Consider any two training rows of the simultaneous coin-line
iteration after all other rows are frozen. Use $L\ge4$,
$0<\varepsilon\le1$ and $B=2L+1$. With all notation as in
[label disparity](LABEL-DISPARITY.md), write
\[
\begin{gathered}
 A=\|a\|,\quad z_{ji}=[u_j\cdot x_i]_+,\quad
 m_i=y_i\sum_j a_j z_{ji},\quad
 \beta_i=\omega_i/(1+\exp m_i),\quad
 R_j=\sum_{z_{ji}>0}\beta_i,\quad
 g_j=\sum_i y_i\beta_i z_{ji},\\
 \Delta a=\eta g,\qquad
 \Delta u_j=\eta a_j\sum_{z_{ji}>0}y_i\beta_i x_i,\qquad
 I=\sum_j\|u_j\|^2-A^2 .
\end{gathered}
\]

**Theorem.** For data constants $c,C>0$, $H\ge1$ and
\[
                         0<\eta H^{66}\le c,
\]
on every finite segment with $A\le H$ at all vertices and
nonzero readouts one has
\[
 I_n+\tfrac14\sum_{k<n}
        \left(\|\Delta a_k\|^2+\sum_j\|\Delta u_{j,k}\|^2\right)
                                    \le I_0+C\eta H^{18}.       \tag{1}
\]
In particular on an infinite tail with this cap the surviving
parameters converge to finite balanced zero-readout endpoints.
For absolutely continuous initialization, ignoring finite-time
readout zeros is valid almost surely, also on a tail with
exactly two survivors of a larger finite network.

No bound on either hidden vector, positive gate, negative
depth, logit or curvature is assumed. Mask changes, training
deaths and readout sign changes are allowed. The
[earlier readout-only proof](BOUNDED-READOUT-CONVERGENCE.md)
gave small steps depending on a prescribed $H$. The conclusion
here prices that dependence by a power, so the cap may be a
small multiple of $\eta^{-1/66}$. The exponent is sufficient
and the data constants are not evaluated. Neither a uniform
result over the union of all caps at one step nor resolution
of a strict probe tie is asserted.

## 1. Sums and the two estimates of hidden work

All sums below include a factor $\eta$, except for the
hidden work which already includes the step. Define
\[
\begin{gathered}
 q=\|g\|^2,\quad d=\sum_j a_j^2 R_j,\quad d_2=\sum_j a_j^2 R_j^2,
 \quad e=\sum_j a_j^2
 \left(\sum_{z_{ji}\ge\gamma|a_j|}\beta_i\right)^2,\\
 \mathcal Q=\eta\sum q,\qquad\mathcal D=\eta\sum d,\qquad
 \mathcal E=\eta\sum d_2,\qquad\mathcal G=\eta\sum e,\qquad
 \mathcal B_\xi=\xi\mathcal Q+\mathcal G/\xi,\\
 W_k=\sum_{j,i} a_{j,k} y_i\beta_{i,k}\Delta z_{ji,k},
                         \qquad \mathcal W=\sum W_k .
\end{gathered}
\]
Use these letters also on restricted intervals. Put
$\gamma=c_\gamma H^{-4}$ for a small constant below the
cutoffs of [the unequal rows](LABEL-DISPARITY.md)
and [the large pair](LARGE-PAIR-BUDGET.md). The larger
cutoff $\gamma_0=\delta H^{-2}$ used inside the latter
proof can only reduce its deep sum. Also $e\le d_2\le d$.
With the same endpoint convention as in (1),
\[
        I_n-I_0\le\eta(B^2\mathcal E-\mathcal Q).              \tag{2}
\]

Let $N$ be a large integer with
$\eta H^2 N^4\le c_1$, $\eta N\le c_1\gamma$. The
[lagged upper estimate](LAGGED-DEEP-GAIN.md#1-lagged-loss-comparisons)
gives on an interval starting with $q\le C_1 H^2$
\[
       \mathcal W\le C H^2+C(\mathcal Q+\mathcal E)/N .        \tag{3}
\]
Indeed the initial loss is at most $\log 2+H\sqrt q$ by
the tangent at the initial readout evaluated at zero.
The missing terminal work costs $C\eta NH^2$. One can use
$d_2$ throughout the upper estimate in place of $d$, since
$\|\Delta z_i\|\le B^2\eta\sqrt{d_2}$. In particular there
is no unrestricted $\mathcal D$ in (3).

At arbitrary endpoints $l,r$ one has
\[
 \mathcal W([l,r))\ge c_2\mathcal G-
    C(\mathcal D+\mathcal Q)/N-C\eta N(A_l^2+A_r^2),           \tag{4}
\]
with restricted sums. This is the
[lower estimate on deep gates](LAGGED-DEEP-GAIN.md#2-lower-estimate-using-the-hidden-paths)
with one refinement. On the uncovered first and last $O(N)$
steps bound the squared magnitudes by
$C(A_l^2+A_r^2)+C\eta N\mathcal Q$, by Cauchy–Schwarz from
the nearer endpoint. Both the desired deep sums and the
absolute work there cost at most
$C\eta N(A_l^2+A_r^2)+C\eta^2N^2\mathcal Q$.
This also covers short intervals with no complete block.
The last error fits $C\mathcal Q/N$.

## 2. Intervals without a switch mark

Use [switch marks S](MIXED-SWITCH-INTERVALS.md#1-statement).
More explicitly, on a row with $R_j<t_s$ there must be an
active input of correct label, and an input $i$ of wrong label
with signed evaluation in $[-\gamma_0|a_j|,0]$ and
$\beta_i\ge c_0 R_j$, becoming active among the next $2T+1$
updates including the present one. Here
$c_0=1/(64B^2L^2)$. Set the positive constant $t_s$ small
enough for the large-pair initial geometry and fix the integer
$T$ of the no-switch argument, both depending just on data.
A mixed mark has both labels active on the witnessing row.
Prefer such a witness when available. Marks may be tested
using the whole segment, and absence on a gap implies absence
when the opening is required to lie within the gap.

For $0<\zeta\le c_3$ and $\eta H^2\le c_3\zeta$, if a gap
$[l,r)$ has no S marks then
\[
 \mathcal W([l,r))\ge c_4\mathcal E
                 -\zeta\mathcal Q-C\eta(A_l^2+A_r^2).          \tag{5}
\]
Here and below constants in (5) may depend on the fixed choice
of $\delta$ in $\gamma_0$. We check uniformity in $\zeta,H$,
using [the proof by quiet intervals and preceding openings](MIXED-SWITCH-INTERVALS.md#2-why-an-inactive-to-active-switch-suffices).
Its thresholds $\rho,t$, lookback length $F$ and block length
$T$ are fixed constants once $t_s$ is fixed. The switches
used there are at most $2T+1$ steps away, so the required
near-gate inequalities follow from $C\eta T\le\gamma_0$.

* Discard a block for large gradient when the sum of $q$ on
  its test vertices exceeds $K H^2/\zeta$, with $K$ a
  sufficiently large fixed constant. The costs $C T H^2$
  in unscaled units, including the adjoining fixed-length
  errors and bounded multiplicity, then fit an arbitrarily
  small fixed fraction of $\zeta\mathcal Q$ after scaling.
  The large readout-variation discard and endpoint comparisons
  cost $C\eta^2\mathcal Q$ in addition to the displayed
  endpoint term. On retained blocks the variation of any
  residual is at most $C\sqrt{\eta K H^2/\zeta}$ by the
  consecutive square-root inequality in the lagged proof,
  summed over at most $2T$ steps. This gives the fixed
  freezing tolerance in the long and short block estimates.

* In the lookback discard of that proof use $C_3=K'/\zeta$
  with $K'$ a sufficiently large constant. The discarded
  cost fits a small fraction of $\zeta(\mathcal Q+\mathcal E)$.
  In a remaining lookback with terminal magnitude $M$ and
  residual mass $r_0$, its unscaled energy is at most
  $K'M^2 r_0^2/\zeta$. Hence all readout changes are
  $O(\eta M r_0/\sqrt\zeta)$, and variation of a square root
  of a residual is at most $C\sqrt{\eta K'/\zeta}\,H r_0$,
  using $d_2$ in the consecutive inequality. For any terminal
  residual at least $c_0r_0$ this keeps it above half its
  terminal value throughout the lookback. The case $r_0=0$
  has zero deactivation cost.

These are all the smallness tests in that proof involving
the cap or discard parameters. In particular the negative
terms from deactivations are still charged to a preceding
opening or $F$ consecutive active steps, with the same
coefficient $2B^4 L^4(17 c_0^2+16/F)<1/16$. Fix $F,T$,
then $K,K'$, then decrease $c_3$. This gives (5), retaining
a constant fraction of the long and short gains and constants
independent of $\zeta$ in the endpoint cost.

## 3. Cutting a stretch with both hidden norms large

Suppose on the stretch both norms are at least $D H$,
where $D$ is the constant of [the large-pair estimates](LARGE-PAIR-BUDGET.md).
Use $0<\xi\le1$ and $\eta\le c_5\xi H^{-4}$.
We partition the stretch into selected intervals and gaps,
allowing empty gaps to be dropped. We claim
\[
 \begin{split}
  \mathcal D_{\rm sel}&\le C(H^4+H^8\mathcal B_\xi),\\
  \sum_{\rm pieces}(A_l^2+A_r^2)&\le C(H^2+H^6\mathcal B_\xi).
                                                               \tag{6}
 \end{split}
\]
The second sum uses both selected intervals and gaps. The
budget on the right includes the gaps. This avoids a uniform
lower bound for the amplitude at a mark.

Start at the first S mark after the preceding selected interval,
leaving a gap before it. If no mark remains, use the remaining
gap. If the mark is pure, select the entire suffix. Its
$\mathcal D$ is at most $C(H^2+\mathcal B_\xi)$ by (3)
of the large-pair proof. Otherwise write $s$ for this mixed
start, $M=A_s$. Scan later S marks in order. A later mark
$t$ is acceptable in this scan exactly when
\[
        A_t\le 2M,\qquad
        \mathcal B_\xi([s,t))\le\kappa M^2/H^6 .              \tag{7}
\]
Use the first failed test to end the scan, or go to the end
of the list. Let $u$ be the last accepted mark, with the start
$s$ itself included and acceptable. Select **through the
step at $u$**, that is $[s,u+1)$. Resume at the next mark.
If a pure mark was accepted inside the scan no special treatment
is necessary. The mixed-start theorem allows such intervening
steps.

The prefix $[s,u)$ satisfies the mixed estimate, so costs
at most $C H^2 M^2$ in $\mathcal D$ by (7). The additional
step costs at most $4\eta M^2$. Its ending square is at most
$8M^2+2\eta^2 q_u$. The latter jump term sums to at most
$2(\eta/\xi)\mathcal B_\xi$. A remaining gap ends either at
the next selected start or the outer endpoint.

To sum the starting squares, group successive selected starts
into chains. Continue a chain when the next start has amplitude
strictly greater than twice the current one. Pay the whole chain
by at most $4/3$ times its **last** square. If this last start
is followed by another chain then its next mark failed (7) on
the budget, so charge the last square to
$H^6\mathcal B_\xi([s,t))/\kappa$ through the gap. These charged
intervals are disjoint. The final chain costs at most $4H^2/3$,
including a possible pure suffix. This proves (6).

## 4. Combining stretches

Take the constant $D_0=4D$ in [the bounded-row estimate](LABEL-DISPARITY.md).
Choose the height threshold $D_1$ there larger than $4BD$.
First consider the segment up to the first vertex with
$\max_{j,i}z_{ji}\le D_1 H$, stopping at the horizon if the
test never holds. Partition this segment as follows.

* If a hidden norm is at most $2DH$ at the current vertex,
  choose this row. Follow it until it reaches $3DH$ or
  the segment ends. Its norm stays below $4DH$ including
  the final vertex, by $\|\Delta u_j\|\le B\eta H$.
  On every pre-step the other row has maximum height greater
  than $D_1 H$. Select the entire stretch, so
  $\mathcal D\le C(H^2+H^4\mathcal B_\xi)$ there by
  [label disparity](LABEL-DISPARITY.md).
* Otherwise both norms exceed $2DH$. Stop at the first
  vertex with one at most $2DH$ or at the segment end.
  Both are still at least $DH$ through the ending vertex.
  Apply §3 on this stretch.

Every completed stretch of the first kind has a row whose
squared norm increases by at least $5D^2 H^2$. The exact
row imbalance identity bounds this increase above by
$H^2+B^2\eta\mathcal E$ on the stretch. Since the stretches
are disjoint and a stretch of the second kind can only be
followed by one of the first kind, their total number is
$O(1+\eta\mathcal E/H^2)$. Thus over the segment in this
section, including the last incomplete stretch,
\[
 \begin{split}
 \mathcal D_{\rm sel}
   &\le C(H^4+H^8\mathcal B_\xi+\eta H^2\mathcal E),\\
 \mathcal Z:=\sum_{\rm pieces}(A_l^2+A_r^2)
   &\le C(H^2+H^6\mathcal B_\xi+\eta\mathcal E).
                                                               \tag{8}
 \end{split}
\]
These are deterministic bounds on any finite horizon. All
gaps have no S mark, using in each stretch the list restricted
to that stretch.

## 5. Absorbing the errors

On the segment of §4 assume first $q_0\le C_1 H^2$. Denote
by $\mathcal E_{\rm gap}$ the squared residual sum on the gaps.
Take
\[
       \xi=\xi_0 H^{-8},\qquad
       N=\lceil K_0 H^{16}\rceil,\qquad \zeta=1/N .
\]
Fix $\xi_0>0$ small, then $K_0$ large, then $c$ in the step
bound small depending on both. The conditions for (3)–(5)
and the two types of stretches all hold, since in particular
$\eta H^2 N^4\le C K_0^4\eta H^{66}$ and
$\eta N\le c_1\gamma$. Summing (4) on selected intervals,
(5) on gaps, and using (3) gives
\[
 \mathcal G+\mathcal E_{\rm gap}\le
 C\big(H^2+(\mathcal D_{\rm sel}+\mathcal Q+\mathcal E)/N
                                    +\eta N\mathcal Z\big).
                                                               \tag{9}
\]
Here $e\le d_2$ supplies also the deep term on gaps.
Importantly (3) is applied once, so the initial loss is
never paid at internal cuts.

For explicit accounting, write $Y=\mathcal G+\mathcal E_{\rm gap}$
and use $\mathcal B_\xi=\xi\mathcal Q+\mathcal G/\xi$.
After absorbing $C\eta H^2\mathcal E$ in (8), we have
\[
 \mathcal E\le C H^4+C\xi_0\mathcal Q+
                           (C/\xi_0) H^{16}Y .               \tag{10}
\]
This follows from $\mathcal E\le\mathcal D_{\rm sel}
+\mathcal E_{\rm gap}$. Since $\eta N^2\le1$, insertion
of (8) into (9) gives
\[
 Y\le C H^2+(C/N)(H^4+\mathcal Q+\mathcal E+
                                     H^{16}Y/\xi_0).
\]
The constants in these last two displays are independent
of $\xi_0,K_0$ (use $\xi_0\le1$). Insert (10), choose
$K_0$ large enough to absorb the $Y$ term and use $N\ge H^{16}$.
It follows that $Y\le C' H^2+C'\mathcal Q/N$. Substituting
back into (10) gives, for any fixed $\epsilon>0$,
\[
                   \mathcal E\le C_\epsilon H^{18}
                                             +\epsilon\mathcal Q .
                                                               \tag{11}
\]
Indeed first choose $\xi_0$ for the second term in (10),
then $K_0$ for the additional coefficient $CC'/(\xi_0 K_0)$.
If the starting gradient is unrestricted, first remove
the initial run of $q>C_1 H^2$ with $C_1>1/\epsilon$.
It satisfies $\mathcal E\le\epsilon\mathcal Q$ directly.
Start §4 on the remainder. If the run exhausts the segment
nothing else is needed. This choice of $C_1$ is made before
$\xi_0,K_0$.

For the remaining suffix starting with both maxima at most
$D_1 H$, a fixed larger positive-height cap $D_2 H$ holds
automatically. Use the
[activation projection estimate](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates)
on each row. If a first vertex exceeds $D_2 H$, the entire
prefix through that vertex satisfies the cap $2D_2 H$ by
the height increment bound. The [quadratic cap theorem](QUADRATIC-CAP-DRIFT.md)
on every prefix up to that vertex gives
$\mathcal D\le C(2D_2 H)^4$ for sufficiently small
$\eta H^2$. The squared hidden norm on each row grows by at
most $H^2+B^2\eta\mathcal D\le2H^2$ on this prefix, after
another decrease in the step bound. Thus the projection estimate
bounds all the heights by $C_{\rm proj}(D_1+\sqrt2)H$.
Take $D_2$ larger than this fixed coefficient first, and
then take the step bound small. This excludes the passage
and gives $\mathcal E\le\mathcal D\le C H^4$ on the suffix.

These parts have disjoint sums. With $\epsilon$ sufficiently
small, (11) gives (1) by the exact identity
\[
 \Delta I+\tfrac14\Big(\|\Delta a\|^2+\sum_j\|\Delta u_j\|^2\Big)
   =\tfrac54\sum_j\|\Delta u_j\|^2-\tfrac34\eta^2 q
   \le\tfrac54 B^2\eta^2 d_2-\tfrac34\eta^2 q .
\]
As $I\ge-H^2$, on a capped infinite tail total squared
motion is finite, and $I$ bounded above makes both hidden
vectors bounded on this trajectory. The
[endpoint argument](DIRECTIONAL-MOVEMENT.md#3-a-verdict-on-the-unbounded-part)
now proves convergence. The null sets of finite-time zeros are
removed by [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md),
taking a countable union over the possible finite resets.

## 6. Verification and scope

Run `python -B verify_o8_polynomial_readout.py`. The
combinatorial replay tests the selection of mixed intervals,
including empty intervening gaps, failure at the immediately
following mark, arbitrarily small starting squares and both
possible reasons for ending a scan. It tested 9,839 mark
sequences and 22,814 intervals, including 2,165 pure marks
inside mixed scans. Two independent AI reviews checked the
assembly and found no gap in the stated bounds. The local estimates have
separate replays in the linked proofs. The exponents and
uniform estimates are analytic. No explicit numerical step
constant or uniform bound on all Gaussian trajectories is
deduced here.
