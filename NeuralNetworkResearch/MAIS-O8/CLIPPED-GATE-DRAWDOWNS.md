# O8 — quadratic residual cost and one-sided gate changes near zero

Adopt the assumptions, constants and notation of
[the grouped estimate](GROUPED-DISPLACEMENT.md#1-a-choice-of-disjoint-intervals).
In particular there are two surviving, infinitely reversing readouts,
nonzero at finite times. Each selected interval $J=[a,b)$ consists of
$\mathcal X$ pre-steps, with $B_J/2\le A_k\le B_J$ through state $b$.
The update is simultaneous. Put
\[
 U_{hi,k}=u_{h,k}\cdot x_i,\qquad
 [t]_H=\min(H,\max(-H,t)),\qquad
 {\rm dd}_J(f)=\max_{a\le x\le y\le b}(f_x-f_y).
\]
The readout signs $\sigma_h$ are fixed on the pre-steps of $J$
by [the scalar product bound](GROUPED-DRAWDOWN.md#3-paying-the-clock-by-the-signed-separator).
Use this orientation at the last state too.

**Theorem.** Fix any $\theta>0$. In (2) of the grouped estimate
one may use the following charge, choosing the constants and the
sufficiently small positive step bound anew:
\[
 \begin{split}
 C_J&=D_J+ B_J H_J+
                  \sum_{k\in J}\eta\sum_h a_{h,k}^2 R_{h,k},\\
 D_J&=\sum_h{\rm dd}_J(a_h^2),\\
 H_J&=\sum_{h\in L_J}\sum_i
                 {\rm dd}_J\big(\sigma_h y_i [U_{hi}]_{\theta B_J}\big).
                                                               \tag{1}
 \end{split}
\]
Here $L_J$ comprises the indices that are the smaller readout in
absolute value at some pre-step of $J$. In fact there is just one.
Indeed $|a_l|/A\le\sqrt V<\sqrt\rho$ as $R_1+R_2\ge R$.
A switch of the larger index between two pre-steps would give
$a_k\cdot a_{k+1}\le 2\sqrt\rho A_k A_{k+1}\le4\sqrt\rho A_k^2$.
But $4\sqrt\rho<1$ by the number of training points and
$a_k\cdot a_{k+1}\ge(1-\eta\xi) A_k^2$.
The terminal state need not have this property.

The weak running charge now has coefficient $a_l^2$ in place of
$A|a_l|$. The additional term only sees adverse movement near
the activation threshold. For example it vanishes for a gate
that stays above $\theta B_J$ regardless of its variation.
The new full cost is at most a fixed multiple of
[the previous cost (1)](GROUPED-DRAWDOWN.md), since each gate
drawdown is bounded by the sum of the absolute changes, and
$\|\Delta u_h\|\le B\eta |a_h|R_h$ for $B=\max_i\|x_i\|$.
No smallness assumption on the initial hidden rows is involved.

## 1. Losing control of one hidden speed

Keep the no-mark, nonshallow band $cM\le A\le DM$ of
[the grouped proof](GROUPED-DISPLACEMENT.md#2-deleted-steps-and-the-high-clock).
Use $r=a/M$, $b_{hi}=[U_{hi}]_+/M$, $E=\mathcal E/M^2$,
and hidden displacements $w_h=(u_h-u_{h,0})/M$.
Call the intersections with $J$ deleted blocks. All dynamics,
including the readout updates on those steps, are unchanged.
On undeleted steps use exactly the same retained and separate
sets $\mathcal T,D_h$ and clock as in that proof. Use
\[
 p=\begin{cases}
 \sum_{i\in\mathcal T}\beta_i+
               \sum_h |r_h|\sum_{i\in D_h}\beta_i&\text{undeleted},\\
 \sum_h r_h^2 R_h&\text{deleted}.
 \end{cases}
\]
The clock increments $\eta p$ are positive with mesh $O(\eta)$.
The estimate $\sum_h\|\Delta w_h\|^2\le C\eta^2 p$
holds everywhere. On deleted steps use $R_h^2\le R_h$.
The bound $\|\Delta w_h\|\le C\eta p$ holds on undeleted
steps and for a row of magnitude $|r_h|\ge c'>0$ on deleted
steps, with constant depending on $c'$. It can fail for the
weak row on deleted steps.

For an interval in the band use the local budget
\[
 \mathcal B=\sum\|\Delta r\|^2+
     \sum_{\rm undeleted,\ special}\eta E+
     \sum_{\rm deleted}\eta p+
     \sum_{I}\left\{\sum_h{\rm dd}_I(r_h^2)+
       \sum_{h\in L_I,i}{\rm dd}_I
                  \big(\sigma_h y_i[U_{hi}/M]_{\theta c}\big)\right\},
                                                               \tag{2}
\]
where $I$ runs over the shortened deleted blocks.
This dominates the budget on every subinterval. Restricting a
drawdown to a smaller interval or decreasing the clip threshold
cannot increase it, since further clipping is a nondecreasing
contraction.

Consider a sequence with $\eta\to0$, $M\to\infty$, duration at
most two, $E_{\rm start}\to0$ and $\mathcal B\to0$.
Choose $e_*\downarrow0$ slowly as in the grouped proof.
The [small-hinge anchor argument](GROUPED-DRAWDOWN.md#1-anchor-comparison-with-one-sided-changes)
gives
\[
 \sum_{\rm undeleted}\eta E=o(1),\qquad
 \|r_t\|^2-\|r_s\|^2\ge-o(1)\quad(s\le t) .                   \tag{3}
\]
Indeed the ordinary duration of a deleted intersection with
a run of $E>e_*$ containing undeleted steps is still controlled
by the squared readout drawdowns and squared jumps divided by
$e_*$. Each block is used at most twice. The ordinary compactness
and two-time estimates on enlarged runs use the original
updates in ordinary time. They require no new speed estimate.
Wholly deleted runs have vanishing clock length by (2).
Thus every state has a preceding or coincident anchor
$E\le e_*$ within $o(1)$ in clock time.

Suppose now that duration lies in $[1,2]$ and the total squared
radius gain tends to zero. By (3) the radius tends uniformly
along a subsequence to a positive constant. Readout oscillation
between consecutive anchors, including the terminal gap, is
$o(1)$ by the same drawdown argument. On wholly deleted runs
each squared coordinate has negligible drop, hence also
negligible rise by constant limiting radius. Small jumps then
control the signed changes. Elsewhere use the ordinary estimates.
The [interior-axis reduction](GROUPED-DISPLACEMENT.md#4-strict-gain)
still applies. Where both magnitudes exceed $d>0$, on both kinds
of steps $p\ge\min(1,d,d^2)R$, $p\le C_D R$ and
$V\ge d^2/D^2$. These same bounds with $d/2$ apply on any
short extension to the preceding anchor, by readout closeness.
The original active-union comparison therefore excludes a
drop from $2d$ to $d$ in vanishing clock duration and the
original radial gain excludes a positive limiting interior
duration. We obtain one fixed index $j$ with $r_j\to r_*\ne0$
and $r_l\to0$ uniformly. All anchors, special steps and steps
with separate inputs have the same opposite-sign orientation.
On each deleted block $l$ belongs to $L_I$.

## 2. Stabilizing the comparator without a weak speed bound

The strong displacement $w_j$ and the path $\widetilde w_l$
formed by accumulating **only undeleted** weak increments are
uniformly Lipschitz in clock time by linear interpolation.
Take uniform limits, denoted by the same symbols. Take also
limits of the strong gate changes relative to the start,
denoted by $B_{ji}$. Each strong height has a finite continuous
limit or tends uniformly to infinity, after subselection.

At a limit time $s$ before the end take nearby anchors $b$.
Use [the axis comparator](HINGE-COST-AT-THE-AXIS.md#3-a-smaller-comparison-coefficient)
with $d_j=r_{j,b}$ and $d_l=\sigma_l\alpha$, where
\[
 \alpha=\max\left(\{0\}\cup
 \left\{\frac{[|r_{j,b}|b_{ji,b}-e_*/\omega_*]_+}{b_{li,b}}:
                                        i\in I_s\right\}\right).
\]
The set $I_s$ contains exactly the wrong strong labels of
strictly positive limiting strong height at $s$, allowing
infinity. Small hinge gives $b_{li,b}\to\infty$ there,
$\alpha\le |r_{l,b}|\to0$ and $y_i d\cdot b_{i,b}\ge-o(1)$
on every input. No limit of the weak heights is taken.

On a fixed short right neighborhood of $s$ starting at $b$,
\[
 \alpha\le8|r_{l,k}|\quad\text{at all special pre-steps},\qquad
                       \alpha\sum_k\|\Delta w_l\|=o(1).        \tag{4}
\]
For empty $I_s$ this is immediate. Otherwise choose a binding
input $i_*$ in the maximum. By finiteness,
$\alpha b_{l i_*,b}\ge\zeta>0$ uniformly for all sufficiently
late members. Choose the neighborhood so that all relevant
strong heights and the absolute strong readout stay at least
half their respective anchor values. Stop when the weighted
variation in (4) first reaches $\zeta/(2B)$. Until the
entering update the weak binding height is at most twice its
anchor value. At every special pre-step the binding strong
input has strictly positive margin, so
$|r_{l,k}| b_{l i_*,k}\ge |r_{j,k}| b_{j i_*,k}$.
This gives the factor eight, including at the pre-step of the
entering update. Up to and including that update the weighted
variation is bounded by
\[
        C\alpha\sum_{\rm undeleted}\eta p+
                  8B\sum_{\rm deleted}\eta r_l^2R_l=o(1).
\]
Thus there is no such stop, proving (4).

Pass to weak limits in clock time of the undeleted retained,
row-masked retained and separate densities as in
[the tangent proof](HEIGHT-WEIGHTED-CLOCK.md#4-strict-gain-on-the-modified-clock),
extending them by zero on deleted steps. Denote them by
$\lambda_i,\lambda_{hi},\nu_{hi}$ respectively.
All are bounded by one. Pair $d$ with the readout change
from $b$ to a nearby time $t>s$. Sum each deleted intersection
as a whole. Its adverse contribution is at most eight times
its normalized squared readout drawdown plus sixteen times
its last squared readout jump by
[the exit estimate](GROUPED-DRAWDOWN.md#2-paying-the-deleted-part-of-the-axis-comparison)
and (4). Their sum vanishes. On undeleted steps correct
separate contributions are nonnegative and adverse ones
cost at most $8\sum_{\rm undeleted}\eta E=o(1)$.
For retained inputs subtract the anchor heights using the
anchor margin bound. Integrated retained mass is bounded,
and the weak change times $\alpha$ vanishes uniformly by (4).
Consequently
\[
       0\ge \int_s^t\sum_i \lambda_i(u)y_i r_*
                           (B_{ji}(u)-B_{ji}(s))\,du .         \tag{5}
\]

## 3. Tangency from two nearby visits

By (3), constant limiting radius and the block drawdowns,
the total positive work on undeleted steps is $o(1)$.
Indeed their total signed squared-radius change is at most
the full change plus the summed deleted drawdowns. Use the
exact squared-radius telescope, dropping squared jumps and
bounding the negative work by (3). Thus by exclusivity
\[
          \sum_{\rm undeleted}\eta\sum_h
             \sum_{i\in D_h}|r_h|\beta_i b_{hi}=o(1).          \tag{6}
\]
The strong displacement due to deleted steps vanishes by
the strong speed bound and (2). For the strong row (6)
confines $\nu_{ji}$ to gate ties. There the strong velocity
is orthogonal to $x_i$ almost everywhere, by differentiation
on the level set of the limiting translated preactivation.
Off the tie set the limiting mask is fixed locally. As in
the tangent proof, at almost every $s$,
\[
 \dot w_j=r_*\sum_i\lambda_{ji}y_i x_i+
                \sum_i\nu_{ji}\sigma_j y_i x_i,\qquad
 \|\dot w_j\|^2=\sum_i\lambda_i y_i r_* \dot B_{ji}.
\]
Dividing (5) by $(t-s)^2/2$ and letting $t\downarrow s$
at common differentiability and Lebesgue points gives
$\dot w_j=0$ almost everywhere.

For the weak row we know only
\[
           V_l=\dot{\widetilde w}_l=\sum_i\nu_{li}\sigma_l y_i x_i
                                                               \tag{7}
\]
since $r_l\to0$ on retained inputs. We show
$\sigma_l y_i x_i\cdot V_l(s)\le0$ at almost every $s$
where $\nu_{li}(s)>0$.

Fix an interior common Lebesgue point of these densities
and a differentiability point of $\widetilde w_l$ with
$\nu_{li}(s)>0$. For every sufficiently small fixed $d>0$
both $[s-2d,s-d]$ and $[s+d,s+2d]$ have positive limiting
mass for this input. In each choose an undeleted separate
pre-step with $0<U_{li}/M=o(1)$ by (6), using vanishing
mesh and positive mass on the interval. Denote their
times by $t_-,t_+$. Between them consider
\[
                     F=\sigma_l y_i [U_{li}/M]_{\theta c}.
\]
On **every** subinterval the drop of $F$ is at most
$4BCd+o(1)$ by the undeleted speed bound and the sum of
the deleted drawdowns in (2). Applying this from the left
visit and up to the right visit bounds $|F|$ everywhere
between them by the same quantity. Choose $d$ small enough
that this lies strictly inside the clip for sufficiently
late members. Thus all intervening states use the linear
part. Telescope the oriented preactivation, bounding the
sum of the deleted decreases by (2), to obtain
\[
     \sigma_l y_i x_i\cdot
        (\widetilde w_l(t_+)-\widetilde w_l(t_-))\le o(1)
\]
on the discrete interpolants. Take limits of the two times
along a subsequence for this fixed $d$, using uniform
convergence of the interpolants. Their limiting separation
is at least $2d$. Divide by the separation and let
$d\downarrow0$ to prove the claimed inequality.
This proof uses no convergence of the deleted weak path,
even at the times when the limiting density is positive.
Multiplying by $\nu_{li}(s)$ and summing in (7) gives
$\|V_l(s)\|^2\le0$.

The signed separator projection of these two paths on
undeleted steps has strictly positive limiting gain.
Indeed the deleted duration is $o(1)$, the exceptional
undeleted time with $V<\rho$ and $E>\xi c^2$ vanishes
by (3), and all other undeleted steps have the same
integrated lower bound as in
[the hinge proof](HINGE-COST-AT-THE-AXIS.md#4-returning-to-the-original-estimates).
The omitted strong increments have vanishing sum in norm.
This contradicts both velocities being zero and proves
strict radial gain.

## 4. Global charges

Apply [the restart and two-endpoint argument](GROUPED-DISPLACEMENT.md#5-charging-the-two-ends-of-each-deleted-block)
with (2). The proof uses the anchor distances in clock
time, (3), strict gain and the squared hidden bound.
It does not use a speed bound during the restart itself.
Split $D_J+B_J H_J$ equally between the two extreme
pre-steps, and charge the running sum in (1) step by step.
On every intersection $B_J\ge cM$ and
$\theta B_J/M\ge\theta c$, so a single charged end covers
the local drawdown terms after division by $M^2$ up to a
fixed factor. A band wholly within a deleted interval uses
the squared hidden bound directly. A significant excursion
from below $M$ to at least $20M$ cannot be contained in
one selected interval. All charges decrease or stay the
same under prefix truncation. These are precisely the
endpoint and band requirements. The
[height and gradient tests](GROUPED-DISPLACEMENT.md#6-the-height-and-gradient-tests)
apply unchanged on undeleted steps. This proves (1) in
the global estimate, with the same implication of a
uniformly bounded optimized total charge.

Independent AI review checked the weighted stopping
argument and the two-visit proof. Run
`python -B verify_o8_clipped_gates.py` for the finite
inequalities. The limiting argument is analytic. In
particular (1) does not bound the total cost along all
trajectories, or decide the ordinary verdict probability.
