# O8 — quadratic running cost without a gate drawdown

Use [the two-survivor grouped estimate](GROUPED-DISPLACEMENT.md#1-a-choice-of-disjoint-intervals)
with $L\ge4$, positive diversity, both readouts reversing
infinitely often and no finite-time readout zeros. Write
$A=\|a\|$, $S$ for the sum of squares of all increments
in the simultaneous update, $N$ for the parameter norm,
$g=\Delta a/\eta$, $j$ for the larger readout in magnitude
and $l$ for the other. Use the same fixed cutoffs and set
\[
 \begin{gathered}
 \mathcal X=\{A\ge M_0,\ Z_->KA,\ W_j>\gamma|a_j|,\,
       \max_h W_h>TA,\ V<\rho,\ 0<\mathcal E\le\xi A^2\},\\
 \mathcal E=\sum_i\omega_i[-m_i]_+,\quad
 m_i=y_i\sum_h a_h z_{hi},\quad z_{hi}=[u_h\cdot x_i]_+,
 \quad\beta_i=\omega_i/(1+\exp m_i),\\
 R_h=\sum_{z_{hi}>0}\beta_i,\qquad
 R=\sum_{\max_h z_{hi}>0}\beta_i,\qquad
 V=\sum_h a_h^2 R_h/(A^2 R).
 \end{gathered}
\]
In particular $K,T\ge1$, $\xi>0$,
$0<\rho<\omega_*/4$ and $\omega_*=\min_i\omega_i$.
Write $z^-=\max(\{z_{li}:m_i<0\}\cup\{0\})$.

**Theorem.** There are constants $M_0,C,\delta,D_g>0$ and
a positive step bound depending only on these data and cutoffs
with the following property. At every sufficiently small
fixed step and on any finite horizon choose any disjoint
nonempty intervals $J=[a,b)$ of $\mathcal X$ pre-steps,
with $\max_{[a,b]} A\le 2\min_{[a,b]} A$ including state $b$.
Set $\mathcal U=\bigcup J$ and
\[
 \begin{split}
 D_J &=\sum_{h=1}^2\max_{a\le x\le y\le b}
                              (a_{h,x}^2-a_{h,y}^2),\\
 C_J &=D_J+\sum_{k\in J}\eta\sum_h a_{h,k}^2 R_{h,k},\\
 \mathcal Y &=\mathcal X\cap
       \{z^->\delta |a_l|,\,
             \|g_k\|^2+\|g_{k+1}\|^2<D_g\mathcal E_k\}.
 \end{split}                                                    \tag{1}
\]
Then
\[
 \max_{k\le n}N_k^2+\sum_{k<n}S_k
 \le C_{\rm init}+C\eta\left(\sum_J C_J+
       \sum_{\substack{k<n\\k\notin\mathcal U}}
                   \eta\mathcal E_k\mathbf 1_{\mathcal Y_k}\right).
                                                                  \tag{2}
\]
The initial constant is independent of the horizon and
choice of intervals.

Thus the block charge uses no hidden displacement or gate
drawdown. The tradeoff with
[the clipped-gate estimate](CLIPPED-GATE-DRAWDOWNS.md)
is in the height test **outside** the blocks. Here it uses
the smaller magnitude $|a_l|$ in place of the full $A$.
The proof uses a quadratic clock on *both* kinds of steps
where weak-exclusive inputs can dominate. Its main point
is that the cost of resetting gates with a much smaller
weak readout is controlled by variation of a suitably
truncated readout square.

## 1. A finite estimate for movement near gate ties

We first give an estimate independent of the network loss.
Fix finitely many $x_i$ and signs $y_i$ with a vector $v$
satisfying $y_i v\cdot x_i\ge1$. Write $B=\max_i\|x_i\|$.
Consider a sequence $w_k$ in this same Euclidean space,
with increments
\[
 \Delta w_k=\sum_i t_{ik}\sigma y_i x_i+e_k,\qquad
 t_{ik}\ge0,\qquad t_{ik}>0\ \Longrightarrow\
                       w_k\cdot x_i>0,
\]
where $\sigma$ is a fixed sign. Put $T_k=\sum_i t_{ik}$.
For any positive scales $h_k$ at the pre-steps with
$T_k\le C_0\eta h_k$ we claim that, for sufficiently small
$\eta$,
\[
 \sum_k h_k T_k\le C\left(
       h_0^2+\operatorname{Var}(h^2)
       +\sum_k h_k\|e_k\|+
       \sum_{k,i}t_{ik}[w_k\cdot x_i]_+\right).                \tag{3}
\]
Here $\operatorname{Var}$ sums the absolute successive
differences. Constants depend only on $C_0$ and the data.
No bound is imposed on the error jumps, the initial
hidden vector or the ratios $h_{k+1}/h_k$.

First stay on pre-steps with $H/2\le h_k\le2H$.
Cut consecutive windows at the first accumulated
$\sum T_k\ge H$ from each new start. A full window
has $\sum T_k\le H(1+2 C_0\eta)$, with any unfinished
last window shorter in this measure. Each full window
has, for a fixed $c_1>0$,
\[
            H\sum\|e_k\|+\sum_{k,i}t_{ik}[w_k\cdot x_i]_+
                                                    \ge c_1 H^2. \tag{4}
\]
Otherwise take a sequence with $\eta\to0$ and left
side $o(H^2)$. Divide $w,t,e$ by $H$ on each window.
The errors have vanishing total norm and the new
total mass tends to one, with mesh tending to zero.

Use cumulative normalized mass as time, dropping zero-mass
steps and interpolating the displacements produced by
the $t$ terms alone. They have speed at most $B$.
Take a uniform limit $W$ on $[0,1]$ and weak limits
$\lambda_i$ of the bounded densities $t_{ik}/T_k$ there.
The final excess length tends to zero. The densities
are nonnegative, sum to one almost everywhere and
$\dot W=\sum_i\lambda_i\sigma y_i x_i$.
After subselection each initial signed preactivation
$w_{\rm start}\cdot x_i/H$ tends to $b_i$ in the extended
line. Infinite negative limits cannot contribute, and
infinite positive limits have vanishing mass by the
work bound. For a finite limit, the density is supported
on $b_i+W\cdot x_i=0$. Indeed the normalized signed
preactivations at the pre-steps differ from this
continuous function by $o(1)$ uniformly on their
interpolation cells. Use activation for the negative
side and the work bound for the positive side.
At almost every point of that level set
$\dot W\cdot x_i=0$. Taking the scalar product of
the velocity identity with $\dot W$ gives zero speed
almost everywhere, while $\sigma v\cdot\dot W\ge1$.
This proves (4). In particular a single large error
jump is covered by the first term of (4).

Within the factor-two range, (4) pays for every full
window and $2H^2$ covers the unfinished one. Start each
range at its actual initial value $H=h_k$, ending just
before the first pre-step outside $[H/2,2H]$. At a new
start $H'$ we have $(H')^2\le(4/3)|(H')^2-H^2|$.
These differences use disjoint portions of the variation,
even when a step skips many scales. Summing proves (3).

## 2. The local clock and a putative constant radius

Work on the same no-mark, nonshallow portions of
$cM\le A\le DM$, $0<c<1<D$, as in
[the grouped proof](GROUPED-DISPLACEMENT.md#2-deleted-steps-and-the-high-clock).
Normalize by $r=a/M$, $b_{hi}=z_{hi}/M$ and
$E=\mathcal E/M^2$. A special pre-step satisfies
$V<\rho$ and $0<E\le\xi\|r\|^2$. Write $\mathcal C$
for the pre-steps that are special or have $E=0$.
On $\mathcal C$ every input active on $j$ has nonnegative
margin, strictly positive in the special case, and
the signs are opposite by the nonshallow wrong gate
on $j$. All negative margins there are exclusive to $l$.

Use clock increments $\eta p$ with
\[
       p=\begin{cases}
           \sum_h r_h^2R_h &\text{on }\mathcal C,\\
           R &\text{otherwise}.
          \end{cases}
\]
The mesh is $O_D(\eta)$, $p\le C_D R$ and
$\sum_h\|\Delta u_h/M\|^2\le C_D B^2\eta^2 p$
since $\|\Delta u_h/M\|\le B\eta |r_h|R_h$.
For any row with $|r_h|$ bounded below the displacement
speed is bounded on the new clock.

Call intersections with chosen blocks deleted. These
are all special. The local budget on a piece is
\[
 \mathcal B=\sum\|\Delta r\|^2+
        \sum_{\rm special,\ undeleted}\eta E+
        \sum_{\rm deleted}\eta p+
        \sum_I D_I/M^2,                                      \tag{5}
\]
where $I$ runs over the shortened deleted blocks.
It controls its analogue on any subinterval.

Consider a sequence with $\eta\to0$, $M\to\infty$,
duration at most two, $E_{\rm start}\to0$ and
$\mathcal B\to0$. Choose $e_*\downarrow0$ slowly as in
[the drawdown proof](GROUPED-DRAWDOWN.md#1-anchor-comparison-with-one-sided-changes).
That proof still gives
\[
 \sum_{\rm undeleted}\eta E=o(1),\qquad
         \|r_t\|^2-\|r_s\|^2\ge-o(1)\quad(s\le t) .             \tag{6}
\]
In detail, on runs with $E>e_*$ the nonspecial steps
still have $p=R\ge\omega_*/2$. Undeleted special steps
in those runs have total ordinary duration at most
$\mathcal B/e_*$. On runs containing an undeleted
step the deleted parts have total ordinary duration
$O(\mathcal B/e_*)$ by the squared-radius telescope
and the two-intersection count. The ordinary-window
proof on these runs with preceding anchor added uses
no new clock hypothesis. Entirely deleted runs have
vanishing clock duration by (5). Thus each state still
has an anchor, a preceding or coincident pre-step with
$E\le e_*$, within $o(1)$ clock distance, allowing the
initial state.

For strict gain, suppose the durations are between one
and two with total squared-radius change tending to
zero. By (6) pass to a uniform positive constant limit
of the radius. The same argument on runs gives vanishing
readout oscillation from each preceding anchor, using
the drawdowns and constant limiting radius on wholly
deleted runs. The [interior argument](GROUPED-DISPLACEMENT.md#4-strict-gain)
applies since $p\ge\min(1,d^2) R$ wherever both
magnitudes exceed $d>0$, and the same estimate with
$d/2$ applies on short extensions to an anchor.
Thus after subselection we have one strong row $j$ with
$r_j\to r_*\ne0$ uniformly, and $r_l\to0$ uniformly.
At all anchors and $\mathcal C$ steps the signs are
the same opposite pair, denoted by $\sigma_j,\sigma_l$.
The integrated positive work satisfies
\[
     \sum_{\rm undeleted}\eta\sum_i
                      \beta_i[m_i/M^2]_+=o(1).                \tag{7}
\]
Indeed the sum of the signed radial changes on undeleted
steps is at most the change on the full piece plus
$\sum_I D_I/M^2=o(1)$. Use (6) and the exact squared
radius identity, dropping nonnegative squared jumps.

Our next goal is
\[
                      \sum\eta r_l^2 R_l=o(1).                \tag{8}
\]
This step is needed because the weak row might carry
positive clock duration while its readout tends to zero.

## 3. A local lower scale for the weak amplitude

Write $t_k=|r_{l,k}|$ in §§3–6. Take uniform limits
of the strong hidden displacements in clock time and of
the strong gate changes $B_{ji}$ relative to their
initial normalized heights. This is possible by the
strong speed bound. Each strong height $b_{ji}$ has
either a finite continuous limit or tends uniformly
to infinity after subselection. The total duration may
be taken to converge to $\tau\in[1,2]$, with all local
limits below on its interior.

Fix $s\in(0,\tau)$ and choose anchor indices $b$
with times tending to $s$. For fixed small $d>0$ use
the step interval from $b$ to a grid endpoint tending
to $s+d$. Write $I_s$ for the inputs with label
$-\sigma_j$ and strictly positive limiting strong
height at $s$, allowing infinity. Set
\[
  \alpha=\max\left(\{0\}\cup\left\{
     \frac{[|r_{j,b}|b_{ji,b}-e_*/\omega_*]_+}{b_{li,b}}:
                                     i\in I_s\right\}\right).
\]
The anchor gives $0\le\alpha\le t_b\to0$ and all the
displayed denominators diverge. For sufficiently small
$d$ depending on $s$, throughout this local interval,
\[
 \begin{split}
       \alpha&\le 8t_k\qquad(k\in\mathcal C),\\
       |r_{j,k}|b_{ji,k}&\le16\alpha b_{li,k}
                                     \qquad(i\in I_s).         \tag{9}
 \end{split}
\]
The second inequality applies on *all* steps.

Indeed take $I_s$ nonempty, the other case immediate.
There is a $\zeta>0$ depending only on $s$ and the
limiting paths such that $\alpha b_{li,b}\ge\zeta$
for every $i\in I_s$. The absolute strong readout and
each relevant strong height stay within factors two
of their anchor values by taking $d$ small. Stop at
the first state with
$\alpha\sum\|\Delta u_l/M\|\ge\zeta/(2B)$.
Through the pre-step of a proposed crossing the weak
heights in $I_s$ stay within factors two of their
anchor values. At a $\mathcal C$ pre-step apply its
nonnegative margin at a binding input for $\alpha$.
This proves the first bound of (9) up to that pre-step.
Hence through the proposed crossing update the weighted
variation is at most
\[
  8B\sum_{\mathcal C}\eta t_k^2 R_{l,k}
        + B\alpha\sup_k t_k\sum_{k\notin\mathcal C}\eta R_k
     \le 8B(d+o(1))+o(1).
\]
Choosing $d$ small enough excludes the stop. For each
$i\in I_s$ the ratio at the anchor is at most $2\alpha$
before the hinge allowance is subtracted, since its
numerator is bounded below. The three factors two now
prove the second bound. This argument gives only
$O(d)+o(1)$ weighted weak motion so far.

## 4. Variation after truncation and deletion

On the local interval set $a_*=32\alpha$ and
\[
              P_k=a_*^2+[t_k-a_*]_+^2 .
\]
The map from $t_k^2$ to $P_k$ is a nondecreasing
contraction, $P_k\ge t_k^2/2$ and $\sup P_k=o(1)$.
As a function of the signed readout the derivative is
2-Lipschitz and vanishes below the threshold. Thus
\[
     [\Delta P_k]_+\le
          2\mathbf1_{\{t_k>a_*\}}[r_{l,k}\Delta r_{l,k}]_+
                                 +(\Delta r_{l,k})^2 .         \tag{10}
\]
In particular a jump across the threshold from below
costs only its square in this upper estimate.

The sum in (10) on undeleted steps is $O(d^2)+o(1)$.
To see this, consider a positive weak contribution
$y_i r_{l,k} b_{li,k}=t_k b_{li,k}$ above the threshold.
For label $\sigma_j$ this is at most $[m_{i,k}/M^2]_+$.
For label $-\sigma_j$ in $I_s$ it is at most twice
that positive part by (9). For the remaining inputs
of label $-\sigma_j$ it is at most
\[
       [m_{i,k}/M^2]_+ + |r_{j,k}| b_{ji,k}.
\]
The last term contributes only where the strong gate
is active, and there it is $O(d)+o(1)$ since this
strong height has limit zero at $s$. The integrated
strong residual on the local interval is $O(d)+o(1)$
by the clock and the lower bound on $|r_j|$.
Summing with $\eta\beta_i$ proves the estimate by
(7) and (5), including on steps outside $\mathcal C$.

Treat each intersection $I=[x,y)$ of a deleted block
with the local interval as a single transition. We have
\[
 [P_y-P_x]_+
 \le [t_y^2-t_x^2]_+
 \le \|r_y\|^2-\|r_x\|^2+D_I/M^2.                             \tag{11}
\]
Indeed when the weak square increases use the strong
drawdown, and otherwise use the nonnegativity of the
right side. The sum of these bounds is $o(1)$, since
the total change on the interval is $o(1)$, the total
signed change on its undeleted steps is at least
$-2\sum_{\rm undeleted}\eta E$ and the drawdown sum
is negligible.

Inside such a block use a running minimum. Specifically
put $h_k^2=\min_{x\le i\le k}P_i$ for $x\le k<y$,
resetting to $P_y$ at the end. At a common endpoint
of consecutive blocks the new minimum starts at that
same $P_y$. Elsewhere set $h_k^2=P_k$. The running
minimum falls by at most $D_I/M^2$ by the contraction,
so its sole possible rise, on exit, costs at most
$[P_y-P_x]_++D_I/M^2$. This proves for the whole
local interval
\[
 \begin{gathered}
 \operatorname{Var}(h^2)\le O(d^2)+o(1),\qquad \sup h=o(1),\\
 h_k\le257t_k\quad(k\in\mathcal C),\qquad
 h_k\ge t_k/\sqrt2\quad(k\text{ undeleted}).                  \tag{12}
 \end{gathered}
\]
For total variation use twice the positive variation
plus the initial value. For the upper comparison use
$h_k\le a_*+t_k$ and (9). We need no lower comparison
inside a deleted block. The estimates are uniform in
all sufficiently small fixed $d$, with the terms $o(1)$
taken first at fixed $d$.

## 5. Vanishing of the weak quadratic cost

Apply (3) to $w_k=u_{l,k}/M$, with scales $h_k$ of
(12), using as good terms only the weak-exclusive inputs
on undeleted $\mathcal C$ pre-steps. On those inputs
put $t_{ik}=\eta t_k\beta_{i,k}$ and use $\sigma=\sigma_l$.
All other contributions form the error $e_k$.
We have $T_k\le\sqrt2\eta h_k$, and the last term of
(3) is $o(1)$ by exclusivity, (6) and (7). The
error term satisfies
\[
 \begin{split}
 \sum h_k\|e_k\|
 &\le 257 B\sum_{\rm deleted}\eta t_k^2 R_{l,k}\\
 &\quad+B\sup_k(h_k t_k)\left(
          \sum_{\mathcal C}\eta R_{j,k}+
          \sum_{k\notin\mathcal C}\eta R_k\right)=o(1).
 \end{split}
\]
Indeed every other active weak input on an undeleted
$\mathcal C$ step is shared, so its mass also occurs
on the strong row. Both sums in parentheses are
bounded by the clock up to fixed constants. Consequently
(3) and (12) yield
\[
      \sum_{k\ {\rm local}}\eta t_k^2R_{l,k}
                                      \le C d^2+o(1).         \tag{13}
\]
For the good terms use $t_k\le\sqrt2 h_k$ and for
the remaining terms use the same direct residual
bounds as for the error. No constancy of the weak
amplitude within a deleted interval was required.

The density $t_k^2R_{l,k}/p_k$ in clock time is uniformly
bounded. Extract a weak limit on the limiting duration,
using zero extensions and the vanishing mesh.
At every interior Lebesgue point $s$ its integral on
$[s,s+d]$ is at most $C d^2$ for all sufficiently
small $d$ by (13). Hence the limit vanishes almost
everywhere. This proves (8), since the limiting endpoints
carry no mass for bounded densities.

## 6. Strong motion and strict gain

On the neighborhood of §3, (8) now improves the
weighted variation there to
$\alpha\sum\|\Delta u_l/M\|=o(1)$ by the same estimate
as for the stopping argument. On undeleted steps
retain all active inputs except the weak-exclusive
ones on $\mathcal C$. The total retained residual
density divided by $p$ is uniformly bounded, by
$R_j/p$ on $\mathcal C$ and by one otherwise.
Use weak limits $\lambda_i$ of these retained densities
and $\lambda_{ji}$ of their restrictions to active
strong gates, extended by zero on deleted steps.

Take the fixed comparison vector $d'$ with
$d'_j=r_{j,b}$ and $d'_l=\sigma_l\alpha$. We have
$y_i d'\cdot b_{i,b}\ge-o(1)$ at every input, with
$b_i$ the two heights. Indeed at labels $\sigma_j$
reducing the weak magnitude improves the anchor margin.
At the opposite label use the defining inequality for
$I_s$, or vanishing strong height outside it.
At every deleted pre-step $k$ of the neighborhood,
$d'_h$ agrees with the sign of $r_{h,k}$ or is zero
and $|d'_h|\le8|r_{h,k}|$ by (9) and strong convergence.
Thus [the deleted exit bound](GROUPED-DRAWDOWN.md#2-paying-the-deleted-part-of-the-axis-comparison)
applies to every intersection $[x,y)$, with adverse
scalar product at most
$8D_{[x,y)}/M^2+16\|\Delta r_{y-1}\|^2$. This is
summable to $o(1)$, even at an exit sign change.
On undeleted steps the omitted weak-exclusive inputs
have nonnegative projection if correct, and otherwise
cost at most $8\sum_{\rm undeleted}\eta E=o(1)$
in total, again by (9).

Pair the readout change over the neighborhood with
$d'$ and use the anchor inequality on retained inputs.
Their integrated mass is bounded and the weak height
changes multiplied by $\alpha$ tend uniformly to zero.
Passing to the limit as in
[the axis comparison](HINGE-COST-AT-THE-AXIS.md#3-a-smaller-comparison-coefficient)
therefore gives
\[
       0\ge\int_s^{s+d}\sum_i\lambda_i(u)y_i r_*
                  (B_{ji}(u)-B_{ji}(s))\,du .                 \tag{14}
\]
Let $W$ be the limiting strong hidden displacement.
All its increments on deleted steps sum to $o(1)$
in norm by (5) and the strong speed bound.
Every active strong input on undeleted steps is
retained. Hence
\[
      \dot W=r_*\sum_i\lambda_{ji}y_i x_i,\qquad
      \|\dot W\|^2=\sum_i\lambda_i y_i r_* \dot B_{ji}
                    \quad\text{almost everywhere}.
\]
For the second identity take limits of strong signed
preactivations, allowing either infinity. The mask
stabilizes locally away from zero. On the zero set both
the preactivation and its positive part have zero
derivative almost everywhere there. Dividing (14)
by $d^2/2$ and letting $d\downarrow0$ at common Lebesgue
and differentiability points forces $\dot W=0$.

On the other hand $\sum\eta R_j$ is bounded below
by a positive constant. Indeed on $\mathcal C$ use
$p=r_j^2 R_j+t_k^2R_l$, and off $\mathcal C$ with
$V\ge\rho$ use
$\rho c^2 p\le r_j^2 R_j+t_k^2R_l$.
The remaining steps have $E>\xi c^2$ and negligible
duration by (6). Apply (8) and the duration lower
bound one. Thus
$\sigma_j v\cdot\sum\Delta u_j/M\ge\sum\eta |r_j|R_j$
contradicts the zero velocity. This proves strict
radial gain on the new clock.

## 7. From the local estimate to (2)

Use [the grouped restarts and two-endpoint accounting](GROUPED-DISPLACEMENT.md#5-charging-the-two-ends-of-each-deleted-block)
with (5). The required inputs are (6), preceding
anchors at vanishing clock distance, strict gain for
durations from one to two, bounded mesh and the
squared hidden bound of §2. In particular the restart
argument does not require a bounded speed for the
weak row. The budget of every shortened piece is at
most that of the original portion. Before the first
small hinge the ordinary duration bound uses only the
squared-radius telescope. Late starts obtain a small
initial hinge from the same preceding ordinary-time
window as there.

Use the running cost of (1) on chosen intervals and
split $D_J$ in equal halves at the first and last
pre-steps, allowing coincidence. For now use the
off-interval charges there without the height and
gradient tests. Every band not wholly inside a single
chosen interval contains a charged end of each block
it meets, so the band budget controls (5) throughout
its no-mark, nonshallow portions after division by
$M^2$. A band wholly inside a block has its squared
hidden cost controlled directly by the running term.
A significant excursion with its entrance and exit
cannot be contained in such a block by comparability.
Thus the [finite band and level arguments](TWO-WRONG-HEIGHTS.md#3-a-band-estimate-with-the-new-budget)
apply as before. For a horizon prefix shorten any
crossing block and reassign its two ends. Neither
the drawdown nor the running sum increases.

To restore the off-interval height test, on special
pre-steps with $z^-\le\delta|a_l|$ use
\[
         E\le |r_l|z^-/M\le\delta r_l^2
                             \le 2\delta p/\omega_*.
\]
The last bound uses a negative-margin weak-exclusive
input. Thus one may add $2\delta/\omega_*$ times the
duration to the reduced normalized budget. As in
[the threshold proof](EXCLUSIVE-HEIGHT-TEST.md#1-small-heights-cost-little-on-the-modified-clock),
first take $\delta$ small enough at the common coarse
restart threshold on pieces of duration at most two.
With the resulting uniform duration bound take
$\delta\to0$ together with vanishing relative budgets
for the late-start contradictions. The same finite
choice of level factor and chain bounds independent
of $\delta$ then gives one fixed positive threshold.
The cutoff allowance on an entering step remains
at most $\xi\eta M_0^2$. Finally use the
[two-gradient absorption](EXCLUSIVE-HEIGHT-TEST.md#4-checking-one-step-ahead)
on off-interval charges with $D_g$ greater than four
times the preceding coefficient and the step sufficiently
small. This proves (2).

Run `python -B verify_o8_quadratic_blocks.py` for finite checks
of the amplitude partitions, gate comparisons and
variation estimates. These do not verify the compactness
proofs or provide a numerical upper step bound. As
before a uniformly bounded optimized total charge
suffices for convergence to a finite balanced zero-readout
endpoint. A bound of this kind for all trajectories
remains open, including control of the strong residual
and the two readout drawdowns on repeated blocks.
