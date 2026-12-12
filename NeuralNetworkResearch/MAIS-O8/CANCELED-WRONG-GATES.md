# O8 — a cancellation obstruction for a pair with bounded readouts

Take the original simultaneous update at width two, $L\ge4$,
$0<\varepsilon\le1$. Use the notation of
[the polynomial cap estimate](POLYNOMIAL-CAP-DRIFT.md).
Thus $B=2L+1$, $\|x_i\|\le B$, $y_i(0,-1,1)\cdot x_i\ge1$,
$z_{ji}=[u_j\cdot x_i]_+$, $m_i=y_i\sum_j a_j z_{ji}$,
$\beta_i=\omega_i/(1+\exp m_i)$ and
\[
 R_j=\sum_{i:z_{ji}>0}\beta_i,\qquad
 g_j=\sum_i y_i\beta_i z_{ji},\qquad
 h_j=\sum_{i:z_{ji}>0}y_i\beta_i x_i,\qquad
 \Delta a_j=\eta g_j,\quad\Delta u_j=\eta a_j h_j .
\]
Set $\ell=\omega_* /(1+e)$, $\omega_*=\min_i\omega_i$.
An active margin at most one implies $R_j\ge\ell$ on its row.
Work with two survivors and nonzero finite-time readouts.

**Theorem.** Fix $H\ge1$, $K\ge1$ and $0<\tau<\ell/4$.
Suppose $\|a\|\le H$ on a finite segment, including both
endpoints. No bound on positive or negative gates is assumed.
Write
\[
 I=\sum_j\|u_j\|^2-\|a\|^2,\qquad
 q=\|g\|^2,\qquad d=\sum_j a_j^2 R_j,\qquad
 Q=\sum_{k<n}q_k,\qquad D=\sum_{k<n}d_k.
\]
At a pre-step state charge $X_k=a_j^2$ if the two distinct
rows $j,l$ satisfy all of
\[
 |a_j|>K|a_l|,\quad R_j<\tau,\quad
 \exists i:\ z_{ji}>0,\ y_i a_j<0,\qquad
 \exists i':\ z_{li'}>0,\ m_{i'}\le1 .                         \tag{1}
\]
Otherwise put $X_k=0$. There are constants $c,C,\eta_0>0$
depending only on the data and $H,K,\tau$ such that for
$0<\eta<\eta_0$,
\[
         I_n+c\eta^2(Q+D)
            \le I_0+C\eta+C\eta^2\sum_{k<n}X_k .              \tag{2}
\]
At a charged state all active margins of row $j$ exceed one.
Consequently the readouts have opposite signs and
$|a_l|z_{li}>1+|a_j|z_{ji}$ at the wrong gate in (1).
In particular $z_{li}/z_{ji}>K$. The heavy input $i'$ is
exclusive to $l$.

On an infinite tail with this readout bound, if the charge is
summable the parameters converge to a finite balanced
zero-readout endpoint. For example it suffices that on all
shared gates the two heights are within a factor $K$ of one
another. The conclusion also holds if cancellations of the
type (1) occur only finitely often. The theorem narrows the
exception in
[the first-passage bound](RESIDUAL-CLOCK-FIRST-PASSAGE.md)
on bounded-readout pieces. It leaves the accumulated charge
and the large-readout pieces open. Section 5 gives a static
example where every readout derivative vanishes and the
exception occurs.

## 1. Paying individual amplitude exits

Call a step *light* if every input active in the union has
margin greater than one. Define a cost per step
\[
 b=q+d+
 \begin{cases}
  a\cdot g,&\text{light},\\
  \sum_j|a_jg_j|,&\text{otherwise}.
 \end{cases}
\]
On light steps $a\cdot g=\sum_i\beta_i m_i\ge R$, where $R$
denotes the residual mass on the active union. On every
step $|\Delta\|a\|^2|\le 3\eta b$ for $\eta\le1$.

Use individual bands as in
[the displacement proof](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights).
Begin a band at magnitude $M$ in one row. A completed band
includes the first step leaving the same-sign magnitude
range $[M/2,2M]$. We claim
\[
                     M^2\le C_H\sum_{\rm band}\eta b            \tag{3}
\]
for every completed band. Constants subscripted by $H$ may
also depend on the fixed data.

Suppose instead there is a sequence of completed bands with
$U=\sum_{\rm band}\eta b=o(M^2)$. All individual vector
increments have norm at most $\sqrt U$ by the $q$ term, and
the squared radius varies by $o(M^2)$. Thus the target row
keeps its sign even on the last step and its squared magnitude
changes by at least $3M^2/4$ between the two ends. The
partner's square must change by at least $M^2/2$. Each
single-step change of the latter square is $o(M^2)$ since
it is the change of the joint square minus the change of
the target square.

There is a subsegment where both magnitudes are bounded
below by $cM$, each is within a constant factor of its own
starting magnitude, and the target magnitude changes by at
least $cM$. Indeed if the partner starts at least $4M$, use
the whole band, as the target stays at most $(2+o(1))M$.
Otherwise the partner stays below $5M$. In its square take
two levels at $1/8$ and $3/8$ times $M^2$ above the smaller
endpoint square. Follow the crossing between these levels
from the last visit on the starting side of the first level
to the first visit on the ending side of the other, in the
appropriate order. Overshoots are $o(M^2)$. The target square
then changes by $(1/4+o(1))M^2$ in absolute value.

On this subsegment the nonlight steps have total readout
variation $O(U/M)=o(M)$ since each row costs $|a_jg_j|$.
If there are light steps let $s$ be the first one. At that
state every margin is nonnegative including inactive inputs.
For a later light pre-step $k$, including $s$ itself,
\[
 a_s\cdot\Delta a_k\ge -C\eta R_k U .
\]
Indeed write the update at $k$ as a sum restricted to the
then active union. On that set replace each gate by its
height at $s$. The resulting expression is nonnegative.
The error per input before the residual factor is bounded by
\[
 \sum_j |a_{j,s}|\,B\|u_{j,k}-u_{j,s}\|
      \le C\sum_{s\le r<k}\eta d_r\le C U
\]
by magnitude comparability on the subsegment. Thus after
$s$ the total contribution of light steps to increments of
$\|a-a_s\|^2$ on any prefix is at most $3U+CU^2$, using
$\sum_{\rm light}\eta R\le U$. The other contributions are
bounded by $o(M)P+U$ with $P=\max\|a-a_s\|$ from $s$
through the end. Hence $P^2\le4U+CU^2+o(M)P$, implying
$P=o(M)$ since $M\le H$. This contradicts the required
change, also if there was no light step. This proves (3).
In particular no bound on the absolute variation of each
readout on light steps was necessary.

For $0<\Gamma\le1$ define
\[
 d^\circ=\sum_j a_j^2\sum_{i:z_{ji}\ge\Gamma|a_j|}\beta_i .
\]
The perturbed span bound
[(2) of the cap proof](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights)
on each band gives, for $\eta\le\Gamma$,
\[
         D\le C_H\left(\sum d^\circ+
                 \Gamma\left(H^2/\eta+\sum b\right)\right).     \tag{4}
\]
For clarity take all active inputs below $\Gamma|a_j|$ as
the small gates. On the two ends of any such step their
functionals are bounded in absolute value by $C\Gamma M$.
The remaining update costs $B\eta |a_j|$ times the residual
on the complementary active gates. The separator controls
$\sum\eta |a_j| R_j$ by $\sqrt2$ times the displacement on
the band. Multiply by $2M/\eta$, use $M\le2|a_j|$ and pay
completed bands by (3). The last incomplete band in each row
costs at most $C\Gamma H^2/\eta$.

## 2. The readout square and a preliminary exceptional set

For $0<\delta<\Gamma$ call row $j$ deep at the current state
if some $m_i\le1$ has $z_{ji}\ge\delta\ell |a_j|$. Put
$d^*=\sum_{j\ {\rm deep}}a_j^2$. Use $M=\max_j|a_j|$ at this
step. Define $X^0=M^2$ if all the following hold for the
larger row $j$ and its partner $l$, and zero otherwise.

* $M>2K|a_l|$ and row $j$ is not deep.
* There is an input $i$ with $m_i>1$, $y_i a_j<0$ and
  $z_{ji}\ge\delta\ell M$.
* There is an input $i'$ with $m_{i'}<0$ and
  $|a_l| z_{li'}>\delta d$.

The last condition implies row $l$ is deep, since
$d\ge\ell a_l^2$. For any $0<\epsilon\le1$ we have
\[
 \begin{split}
   a\cdot g&\ge c_0 d^\circ-2\delta d-\epsilon q
                         -C_{\epsilon,K}(d^*+X^0),
       \qquad c_0=\min(\Gamma,H^{-2}),\\
   b&\le a\cdot g+C_K(d+q+X^0).                              \tag{5}
 \end{split}
\]
In the second line the constant is independent of
$\epsilon,\Gamma,\delta$. Here and below data dependence is
implicit. Write $P=\sum_{m_i>1}\beta_i$ at the current step.

* Light steps satisfy $a\cdot g\ge P$ and
  $d^\circ\le H^2P$. At any nonlight step with magnitudes
  within a factor $2K$, $\|a\|^2\le C_K d$ since one row has
  residual at least $\ell$. If a row is deep then also
  $\|a\|^2\le C_K d^*$, giving (5) by Young's inequality.
  With neither deep, negative margins cost at most $\delta d$
  in total and $d^\circ\le H^2P$.
* In the remaining nonlight case $M>2K|a_l|$, a deep larger
  row again gives both estimates immediately. Otherwise row
  $l$ must carry a margin at most one if row $j$ has none.
  If the last condition for $X^0$ fails, the negative
  contribution from $l$ on negative margins costs at most
  $\delta d$ after summing the residuals, so
  $a\cdot g\ge P-2\delta d$. Here
  $d^\circ\le H^2P+d^*$. To bound the sum of the negative
  parts of the individual products, some row has residual
  at least $\ell$ and its product has absolute value at most
  $C(d+q)$. The other negative part is at most this plus
  $2\delta d$.
* If the last condition holds and the wrong gate condition
  fails, every active wrong gate of $j$ is below
  $\delta\ell M$. Thus $a_jg_j\ge\Gamma d^\circ_j-\delta d$
  where the subscript denotes its summand, and
  $a_lg_l\ge-\epsilon q-C_\epsilon d^*$ since $l$ is deep.
  For the second line use $|a_lg_l|\le C(d+q)$. If all
  conditions hold, $X^0=M^2$ and Young's inequality proves
  both bounds.

These cases establish (5) since the sum of absolute products
equals $a\cdot g$ plus twice the sum of their negative parts.
The exact square identity gives $\sum a\cdot g\le H^2/(2\eta)$.
Therefore for every $\alpha>0$ we can fix $\Gamma,\delta$
and $C_\alpha$ depending on the data, $H,K,\alpha$ so that
\[
       D\le\alpha Q+C_\alpha
             \left(1/\eta+\sum(d^*+X^0)\right).               \tag{6}
\]
Indeed in (4) first take $\Gamma$ small to make the
coefficients of $D,Q$ from the second line of (5) at most
$1/4,\alpha/4$. Then in the first line, with $c_0$ fixed,
choose $\delta,\epsilon$ to make the additional coefficients
at most the same values. Absorb $D/2$. The freedom to take
$\alpha$ small is important since the imbalance gives a
fixed coefficient on $Q$.

## 3. Recovering the hidden gain without an activation cap

Let
\[
 W_{j,k}=a_{j,k}\sum_i y_i\beta_{i,k}
                         (z_{ji,k+1}-z_{ji,k}).
\]
For fixed $H,K,\tau,\Gamma,\delta$ there is $c_1>0$ such that
for every $\xi>0$, for sufficiently small steps depending
also on $\xi$,
\[
 \eta^{-1}\sum_{j,k} W_{j,k}
   \ge c_1\sum_k(d^*_k+X^0_k)
        -\xi(D+Q)-C_\xi\left(1+\sum_k X_k\right).             \tag{7}
\]
In particular $c_1$ is independent of $\xi$. We detail the
changes to the [separate row partitions](POLYNOMIAL-CAP-DRIFT.md#3-a-hidden-gain-estimate-with-a-separate-clock-for-each-row).

Choose a small $0<t<\tau/4$ and $T=\lceil C_1 t^{-7}\rceil$
as there. Partition separately for each row. Quiet vertices
have $R_j<t$, testing only pre-step indices and treating the
last endpoint $n$ as nonquiet. Keep intervals between
successive quiet vertices at distance at most $T$ as short
blocks. Divide longer intervals into blocks of lengths in
$[T,2T]$. Do the same on initial and final pieces, setting
aside pieces shorter than $T$ if not already short blocks.
This costs at most $O(TH^2)$ per row including the requested
gains. Assign the $X^0$ charge for a step to its larger row.
The blocks have a left endpoint and exclude their
right endpoint in sums. For tests include the right endpoint
if it is less than $n$.

Write $M$ for the largest pre-step magnitude of the row on a
block. Both the desired gains for that row and the absolute
scaled loss cost $C T M^2$ at most since
$|W_{j,k}|\le B^2\eta a_{j,k}^2 R_{j,k}$. In particular they
cost at most $C T H^2$. Discard blocks where the sum of the
**joint** $q$ over the test indices is above a large fixed
threshold. These costs can be made less than $\xi Q/4$ in
total since each index belongs to at most four test sets.
Also discard blocks where the maximum distance between any
two readout **vectors** on the test indices exceeds
$\epsilon_0 t^2 M$ for a small fixed $\epsilon_0$. By
Cauchy–Schwarz these cost at most
$C\eta^2 T^2\epsilon_0^{-2}t^{-4} Q$ in total, less than
$\xi Q/4$ for small steps.

On remaining blocks the pre-step magnitudes are at least
$M/2$ and signs agree. Every residual changes by $o(1)$
uniformly over the test indices as $\eta\to0$ with the above
thresholds fixed, independently of positive gate heights.
In fact for test indices $r,s$,
\[
 4\sum_i\frac{|\beta_{i,r}-\beta_{i,s}|^2}{\omega_i}
 \le \|a_r-a_s\|(\|g_r\|+\|g_s\|)+C\eta T H^2 .             \tag{8}
\]
This follows from the monotone logistic slope as in
[(24) of the first-passage proof](RESIDUAL-CLOCK-FIRST-PASSAGE.md#43-freezing-the-residuals-off-a-negligible-set-of-steps).
In each cross term of the two-time comparison replace the
gate vector by the one at the residual's own time, at cost
$C\eta T H^2$. The remaining term is
$(a_s-a_r)\cdot(g_r-g_s)$. The first discarded class ensures
the right side of (8) tends to zero. Take residual variation
below $\epsilon_0 t^2$. Row $j$ gate functionals vary by at
most $2B^2\eta T M$. Thus a deep step for this row forces
$R_j\ge\ell/2$ on the whole block, by first taking $\eta T$
small compared with $\delta\ell$.

Here are the hidden gain bounds on these blocks. On a short
block freeze the products $a_j\beta_i$ at the start. The
scaled error is at most
$C\epsilon_0 t^2 M^2\sum R_j$ by the gate increment bound.
The frozen expression telescopes. Inputs inactive at both
ends have no net contribution and all others have starting
residual at most $2t$ by endpoint quietness and (8). Thus
the scaled gain is bounded below by
$-Ct\sum a_j^2R_j$. There is no deep step for this row
on such a block.

On a long block omit a possible initial quiet step, costing
at most $B^2M^2$. On the other $r\ge T-1$ steps the scaled
gain divided by $M^2$ differs by at most
$C\epsilon_0 t^2 r$ from the gain of the frozen function
\[
  F(w)=\operatorname{sgn}(a_j)\sum_i y_i\beta_{i,\rm first}
          [x_i\cdot w]_+,\qquad w=u_j/(\eta M)
\]
where the first residual follows the omitted step if any.
The normalized steps have norm at most $B$, projection on
the signed unit separator at least $1/(\sqrt2 B)$ times
their norm, and are within $C\epsilon_0 t^2$ of the frozen
masked gradient. When every such pre-step has $R_j\ge r_0$
their separator projection is at least $r_0/(2\sqrt2)$.
The [rank-three length estimate](GROWING-GAUSSIAN-BALLS.md#1-a-length-estimate-with-rank-in-place-of-gate-count)
with $d=r_0/4$ gives frozen gain at least
$c r_0^2 r-C r_0^{-5}$. Use $r_0=t$ in general, and
$r_0=\tau$ if all pre-steps have $R_j\ge\tau$.
Fix $\epsilon_0$ sufficiently small, then $C_1$ large enough
to absorb both endpoint errors and the omitted step. Every
long block then has nonnegative gain and on the latter
blocks scaled gain at least $c'\tau^2 T M^2$. This pays a
fixed positive multiple of all the requested charges on
such a block. Every block containing a deep step for this
row is of the latter type.

It remains to pay the preliminary charge on blocks with a
pre-step $s$ satisfying $R_{j,s}<\tau$. Suppose $X^0_k>0$
was assigned to this row in such a block. If $R_{j,k}<\tau$
then $X_k=X^0_k$ directly. Otherwise the two gates in its
definition have heights at least
\[
   z_{ji,k}\ge\delta\ell M/2,\qquad
   z_{li',k}>\delta d_k/|a_{l,k}|
                      \ge\delta\tau M/2 .
\]
Here the pre-step larger magnitude is at least $M/2$.
Both gates persist at $s$ since both rows' readouts have
magnitude at most $2M$ throughout the block by the vector
variation test. Take $\eta T$ sufficiently small compared
with $\delta\tau$. At $k$ the second residual exceeds
$\omega_{i'}/2$, so at $s$ its margin is at most one by
(8). The sign of row $j$ is unchanged and
$|a_{j,s}|>K|a_{l,s}|$ by the factor $2K$ at $k$ and the
vector variation bound, choosing $\epsilon_0$ sufficiently
small depending on $K$. Thus $X_s\ge M^2/4$ pays all such
charges in the block at multiplicity cost $O(T)$. The
pre-step blocks are disjoint within each row. Finally take
$t$ small enough for the short-block errors to cost at most
$\xi D$, and then the discard thresholds and the step bound
as specified above. This proves (7).

## 4. Combining the estimates

Put $G=\log2-\sum_i\omega_i\log(1+\exp(-m_i))$. For a fixed
$J\ge1$ let
\[
 P(a,u)=\max_{\|b\|\le H}
   \left(G(b,u)-\lambda\|b-a\|^2/2\right).
\]
On this segment $-\lambda H^2/2\le P\le\log2$. With
$\lambda$ large enough depending on $J,H$ and then small
enough step,
\[
 \frac{(I-J\eta P)-(I'-J\eta P')}{\eta^2}
       \ge \tfrac34 q-C_2 d+J\eta^{-1}\sum_j W_j,             \tag{9}
\]
where $C_2$ depends only on the data. To verify it let
$\hat b=a+h$ be the maximizer. Variation towards $a$ and
concavity give $g\cdot h\ge0$, $\|h\|\le\|g\|/\lambda$ and
\[
       \sum_i|\beta_i(\hat b)-\beta_i(a)|
                         \le\|g\|/(2\sqrt\lambda)
\]
by the logistic comparison in
[the joint envelope](RESIDUAL-CLOCK-FIRST-PASSAGE.md#41-the-joint-envelope).
Evaluate $P'$ at the old maximizer. The penalty term loses
at most $\lambda\eta^2 q/2$. The hidden step at $\hat b$
is bounded from below by its linear term in the rectified
gate increments minus $C H^2\eta^2 d$ since
$\|\Delta u\|\le B\eta\sqrt d$ and the logistic curvature
is bounded. Replacing the linear coefficients by those at
$a$ costs at most $C(1+H)\eta\sqrt{d q/\lambda}$ for
$\lambda\ge1$. The resulting linear term is precisely
$\sum W_j$. Now
$I'-I=\sum_j\|\Delta u_j\|^2-\eta^2 q$.
After multiplying the envelope increment by $J/\eta$,
choose $\lambda$ so the cross error is at most $d+q/8$
and take $\eta$ small so the other two errors cost at most
$d+q/8$. This proves (9), for instance with $C_2=B^2+2$.

First choose $\alpha\le1/(8(C_2+2))$ in (6), fixing the
thresholds there. Take $J$ large enough for
$Jc_1>(C_2+2)C_\alpha$, then take $\xi$ with $J\xi\le1/8$.
Choose the envelope parameter and take the step sufficiently
small for all estimates. Sum (9) and apply (7). The lower
bound is at least
\[
     \tfrac58Q-(C_2+1)D+Jc_1\sum(d^*+X^0)
                         -C\left(1+\sum X\right).
\]
Using (6), this is at least
$Q/2+D-C(1/\eta+\sum X)$. Multiply by $\eta^2$ and use the
uniform bounds on $P$ to obtain (2).

If $\sum X<\infty$ on a tail then $I\ge-H^2$ gives
$Q+D<\infty$ and (2) also bounds $I$ above. Thus the hidden
vectors are bounded and every survivor's $R_j$ has a
trajectory-dependent positive lower bound. Consequently the
readouts are square summable. Apply the
[cluster-point proof](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
for convergence and balance. No almost-sure basin conclusion
is being drawn.

## 5. Static obstruction to a pointwise replacement

For $L=4,\varepsilon=1$ there are states with no gate ties,
$\|a\|\le2$, $g=0$, and $d^*/d$ arbitrarily small at fixed
threshold. These states meet (1) even for arbitrarily large
fixed $K$ and arbitrarily small fixed $\tau$. In particular
at such states readout-only potentials do not move at the
next step. This rules out a uniform pointwise bound for $d$
by a constant times $d^*+q$ plus a readout potential increment
without retaining any exception.

Take $r\ge10$, $Z=10r$, $\nu=e^{-2r}$,
$a=(1,-\nu)$ and set the two affine preactivations to
\[
 U_1=Z(c-2)-s/2,\quad U_2=(U_1-\phi)/\nu,\qquad
 \phi=r(3-p)+b+(2r+b+s)(c-3).
\]
We choose $0<b,s<1$. At $c=1$ both rows are off. At $c=2$
the first is off and $\phi=r(1-p)-s$.
The second row is on at $p=1,3,4$, giving
margins $-s/2,2r+s/2,3r+s/2$ there. Both rows are on at
$c=3,4$, giving logit $\phi$.

Write $B_0(x)=1/(1+e^x)$. For each $s\in[0,1]$ choose
$b$ to set $16 g_1/(Z-s/2)$ equal to zero. The expression is
\[
 B_0(3r+b)+B_0(2r+b)+B_0(r+b)-B_0(r-b)
 +\frac{2Z-s/2}{Z-s/2}\sum_{h=2}^5 B_0(hr+2b+s).
\]
It is strictly decreasing in $b$, positive at zero, negative
at one. For the last sign use $B_0(x)\le e^{-x}$ and
$B_0(x)\ge e^{-x}/2$ for $x\ge0$ and the ratio below three.
Thus $b(s)$ is continuous by uniqueness and compactness.
Now $16a\cdot g$ is the sum of ten positive terms
$m B_0(m)$ with $m\ge r-1$ minus $(s/2) B_0(-s/2)$.
It is positive at $s=0$ and negative at one, since
$10(r-1)e^{1-r}<1/4$. At an interior zero we have
$g_1=g_2=0$. The zero-endpoint calculation uses the same
continuous expression for $a\cdot g$ even at a zero gate.

Here $R_1$ has order $e^{-r}$, $R_2\ge1/32$ and
$d^*\le\nu^2=o(d)$. The wrong gate of row one at $(4,3)$
is positive, with a larger opposite logit from row two.
The example is a single state. It gives no trajectory
remaining in that regime.

## 6. First passage when both readouts reverse infinitely often

Fix $K,\tau$ as above and any $0<\rho<1/4$. The new estimate
can replace the bounded-readout part of the
[first-passage argument](RESIDUAL-CLOCK-FIRST-PASSAGE.md#5-charging-the-high-pieces-and-closing-the-bound).
In particular no global readout bound is needed for the
following **conditional** assertion. Take $M_0$ sufficiently
large, $H=4M_0$, and $\eta$ sufficiently small after those
choices. Put $A=\|a\|$, $N^2=I+2A^2$ and
\[
 Y_k=X_k\mathbf1_{\{A_k\le H\}}+
 A_k^2 R_k\mathbf1_{\{A_k\ge M_0,\ d_k<\rho A_k^2R_k\}}.
\]
For two infinitely reversing survivors and every horizon,
\[
  \max_{k\le n}N_k^2+\sum_{k<n}
      \left(\|\Delta a_k\|^2+\sum_j\|\Delta u_{j,k}\|^2\right)
               \le C_{\rm init}+C\eta^2\sum_{k<n}Y_k.         \tag{10}
\]
Consequently summability of $Y$ gives convergence and balance.

Indeed mark maximal pre-step runs with $A\ge M_0$ reaching
$H$, including the entering step from below $M_0$ if present.
Mark the last step separately if needed to cover an endpoint
$A_n\ge H$. Write $\mathcal H$ for the marked steps, $p$
for the number of intervals and $A_{\max}=\max_{k\le n}A_k$.
By (26) of the cited proof,
\[
  M_0^2 p+\eta^{-1}\sum_{k\in\mathcal H,j}\|\Delta u_{j,k}\|^2
  \le C\left(1+A_{\max}^2+
        \sum_{k\in\mathcal H}\|\Delta a_k\|^2+
                        \eta\sum_{k<n}Y_k\right).
\]
In that estimate any extra bad-residual charges below $M_0$
occur only on entering steps or the extra last step, hence
at most $C\eta M_0^2(p+1)$ and are absorbed at small step.
The count can use the original intervals even when adjacent.

On the at most $p+1$ unmarked pieces sum (2), retaining a
fixed positive fraction of the squared increments since
$\sum_j\|\Delta u_j\|^2\le B^2\eta^2 d$. On the marked
intervals sum the exact imbalance identity, retaining also
a positive fraction of the squared increments by allowing
twice the hidden cost on the right. The last display pays
these hidden costs and $C\eta(p+1)$ from (2), leaving after
absorption
\[
 I_n+c'\sum_{k<n}
      \left(\|\Delta a_k\|^2+\sum_j\|\Delta u_{j,k}\|^2\right)
         \le I_0+C\eta(1+A_{\max}^2)+C\eta^2\sum_{k<n}Y_k.
\]
As in the cited proof, each individual imbalance is bounded
below by the smaller of zero and its initial value. The
[same-sign excursion bound](TWO-REVERSERS-LARGE-READOUTS.md#5-iteration-and-proof-of-the-theorem)
for two infinitely reversing units gives
$\max N_k^2\le C_{\rm init}+C\max (I_k)_+$ on each prefix.
Apply the last display to every prefix and absorb
$C\eta A_{\max}^2$, then use it at the horizon to get (10).
Boundedness and square summability imply convergence as in
Section 4. In particular any remaining failure with summable
high-readout charge must involve arbitrarily late mixed
cancellations of the form (1).

Run `python -B verify_o8_canceled_wrong.py` for finite tests
of the static construction, (5), (8) and the angle comparison.
The interval and convergence arguments are analytic.
