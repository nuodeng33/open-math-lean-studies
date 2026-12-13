# O8 — the persistent top tie at length eleven

**Theorem.** Fix $L=11$ and $0<\varepsilon\le1$. For all
sufficiently small fixed positive steps, the basin of infinitely
many readout reversals with hidden limit on the positive ray of
\[
                             u^\circ=(88,-5,-8)
\]
is null under any absolutely continuous initialization at width
one. The conclusion holds also on resetting to one train-live
row after a finite time. The step bound may depend on the data,
including $\varepsilon$.

This is the second tied top input in the
[persistent classification](PERSISTENT-CLASSIFICATION.md).
We adapt the positive-start ratio test and convex barrier from
[the length-four calculation, §5](SINGLE-TIE-AND-PERSISTENT-RAY.md#5-the-persistent-double-tie-at-length-four).
At the exceptional projection sign we will only need to follow
a **missing** negative tie from one negative step to the next.

## 1. Gradients and the easy range

Work off finite-time zero readouts and training ties and the
null sets of [the endpoint](REVERSAL-ENDPOINTS.md) and
[alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md) theorems.
Thus on a late tail the readouts alternate strictly, $a\to0$,
$u\to u_*=\rho u^\circ$ with $\rho>0$, and
\[
  q=Q_\infty-1\in(q_*,1),\qquad
  \kappa=1-q,\qquad q_*=\frac1{256L^2}.
\]
Keep the **original** readout and label signs. Write
$w=u-u_*$, $s=\varepsilon/(2L^2)$,
$\alpha=(11-10\varepsilon)/\varepsilon\ge1$.
The grid has $0\le p\le11$, $1\le c\le11$, $p\ne c$.
The tied inputs are precisely
\[
                    X=(1,0,11),\qquad Y=(1,8,6)
\]
of labels positive and negative respectively. There is no
strictly positive top gate. The signed sum of the 78 strictly
active features is $h=(0,-208,130)$, with $h\cdot u^\circ=0$.
These are finite sums over $5p+8c<88$.

Write $E,A\in\{0,1\}$ for the active statuses of $X,Y$,
respectively. The zero-logit hidden gradients and projections
in units of $s$ are
\[
 \begin{split}
  H_{EA}&=h+\alpha E X-A Y,\\
  X\cdot H_{EA}&=1430+122\alpha E-67A,\\
  Y\cdot H_{EA}&=-884+67\alpha E-101A .
 \end{split}                                                    \tag{1}
\]
The scalar zero-logit gradient is
$H(u)=s H_{EA}\cdot w$. If $\alpha<884/67$, the two
projections in (1) always have the respective labels' signs.
The [mixed-tie potential theorem](TIED-MASK-POTENTIAL.md)
therefore proves nullity in this range. In the rest assume
\[
                           \alpha\ge884/67.                     \tag{2}
\]
In particular the $X$ gate increases on every late positive
step and decreases on every late negative step. On a positive
step starting with $X$ off, the $Y$ gate decreases as well.

## 2. Stabilizing the top gate at positive starts

We use the [local equations and ratio bounds](SINGLE-TIE-AND-PERSISTENT-RAY.md#1-local-equations).
The single-step update on the current mask is
\[
 \begin{split}
      a'&=-q_k a+\eta H(u),\qquad q_k\to q,\\
      u'-u&=\eta a s H_{EA}-\eta a^2(V+o(1)),\qquad
      V=\tfrac14\sum_j\omega_j[u_*\cdot x_j]_+x_j .
 \end{split}                                                    \tag{3}
\]
In particular $V$ has nonnegative coordinates and is nonzero.
The estimates are on a fixed convergent tail after the step
has been chosen. In (1),
\[
 \|H_{EA}\|^2=60164+2860\alpha E+1768A+
                            \|\alpha E X-A Y\|^2\ge60164 .
\]
The [squared distance identity](ALTERNATION-AND-NULL-FAST-LIMITS.md#1-energy-about-the-actual-limiting-point)
therefore requires
\[
                        \kappa\ge30082\,\eta^2s^2.              \tag{4}
\]
Indeed if this fails, the coefficient
$-2\kappa+\eta^2s^2\|H_{EA}\|^2$ is strictly positive on all
four masks and the distance eventually increases strictly
despite convergence to zero.

Use successive readouts $P,-N,P_+,-N_+$ with positive
magnitudes and put $r=N/P$, $r_+=N_+/P_+$. All consecutive
magnitude ratios are bounded above and away from zero on
this tail. Put $\delta_k=\eta(H(u')-H(u))/a$ and use
$p,n$ as step indices for the positive start and negative
middle. By (3) and Lipschitz continuity $|\delta_k|\le C\eta^2$
with a data constant, since the actual hidden gradient is
bounded. The exact scalar recurrence gives
\[
 \begin{split}
 D:=P_+/P&=q+\delta_p-\kappa r+o(1),\\
 D(r_+-r)&=r(\delta_n-\delta_p)
                  -\kappa(q+\delta_p-\kappa r-r^2)+o(1).
 \end{split}                                                    \tag{5}
\]
Indeed for the consecutive magnitude ratios $R_k$ one has
$R_k(1-q_{k+1}+R_{k+1})=q_k+\delta_k$.

Define
\[
        J=1430+122\alpha,\qquad r_0=1500/J<1/2,\qquad
        \gamma=70/J>0 .
\]
Suppose $X$ is off at one positive start and on at the next.
Then it is on in the middle. Write $A,B$ for the two
successive $Y$ statuses at the start and middle. Since
$B\le A$, the necessary positive displacement in $X$ gives
\[
      r\le\frac{1430-67A}{J-67B}+o(1)
                 \le\frac{1430}{J}+o(1)=r_0-\gamma+o(1).      \tag{6}
\]
In contrast, at an on start, $r\le r_0$ keeps $X$ on through
the next start. The positive projection is at least $J-67$
and the negative projection at most $J$ in magnitude, so
the pair's gain divided by $\eta sP$ is at least
$J-67-1500+o(1)>0$.

Choose $\kappa_0=\min(1/100,\gamma/64)$. When
$\kappa\ge\kappa_0$ all sufficiently late consecutive ratios
are $q+O_{\kappa_0}(\eta^2)+o(1)$ by the
[ratio comparison](SINGLE-TIE-AND-PERSISTENT-RAY.md#ratios-of-successive-amplitudes).
Choose the step sufficiently small so their late spread
is smaller than $\gamma/2$. An off-to-on transition (6)
then keeps all subsequent $r$ below $r_0$ and hence keeps
$X$ on at positive starts.

Now suppose $0<\kappa<\kappa_0$. Make $C\eta^2\le\kappa_0$,
and go far enough that both errors in (5) have magnitude
below $\kappa_0$ and the error in (6) is below $\gamma/2$.
For $r\le r_0$ one has $D>9/10$ and
$q+\delta_p-\kappa r-r^2>7/10$. Thus $r_+-r\le3\kappa_0$
by (5). In particular $r_+\le r_0$ at any late transition (6).

For continued invariance suppose $X$ is on at the positive
start and $r\le r_0$. It is then on at all three vertices
through the next positive start. Along each of the two line
segments it stays on. With $h_b=h+\alpha X$, the two values
$\delta_p,\delta_n$ belong, up to $o(1)$, to $\eta^2s^2$
times the interval of pairwise products of $h_b$ and $h_b-Y$.
Indeed integrate the piecewise linear $H$ along the step
and use (3). The initial and averaged gradients both belong
to the indicated segment in these units. The interval width
is at most $2|67\alpha-884|+101$, and by (2),
\[
             r_0(2|67\alpha-884|+101)
                 \le 1500\cdot134/122<1650.
\]
Consequently (4) and (5) imply
\[
                 D(r_+-r)\le1650\eta^2s^2-7\kappa/10+o(1)<0
\]
on a sufficiently late tail. The last strict sign uses the
fixed positive step and may require moving further out on
the tail. This proves invariance. In either curvature range
there cannot be infinitely many off-to-on transitions, so
$X$ eventually has a fixed status at positive starts.

## 3. If the top gate is off at positive starts

If it is on at all late positive starts, it is on at every
late middle too. The [one-recurrent-gate theorem](ONE-RECURRENT-GATE.md)
then suffices. Suppose instead it is off at all late starts.
Put $Z_X=X\cdot w$, $Z_Y=Y\cdot w$ and
\[
 \lambda=60164/1430,\qquad l=h-\lambda X,\qquad
 d=-l\cdot Y/985,\qquad
                 F(w)=l\cdot w+d[Z_Y]_+ .
\]
Here $42<\lambda<43$ and $0<d=(884+67\lambda)/985<4$.
Both $l$ and $l+dY$ have strictly negative coordinates.
For $l_A=l+d A Y$ the identities
\[
          l_A\cdot(h-A Y)=0,\qquad
          l_A\cdot X<0,\qquad l_A\cdot V<0                  \tag{7}
\]
follow from $l\cdot h=0$, $Y\cdot(h-Y)=-985$ and the
signs of the coordinates.

By convexity $\Delta F\ge l_A\cdot\Delta u$. The term linear
in $a$ from $h-A Y$ vanishes by (7). Any active $X$ occurs
at a negative step and contributes a strictly positive
linear term. The quadratic term
$-\eta a^2(l_A\cdot V+o(1))$ is strictly positive on the tail.
Thus $F$ increases strictly and tends to zero, giving $F<0$.

If $X$ is off at a sufficiently late negative middle, then
\[
              H(u)/s=F(w)+\lambda Z_X-(1+d)[Z_Y]_+<0 .
\]
By (3) the next positive readout satisfies
$P_+<(1-\kappa/2)N$. This negative step increases $Z_Y$,
since $X$ is off. Consequently at the next positive start
the projection on $X$ is at most that at this middle, by
(1) and the continued absence of $X$. From this middle to
the next, the change in $Z_X$ is therefore at most
\[
             -\eta s\,1363\,(\kappa/2)N+o(N)<0 .
\]
Starting negative it would continue decreasing strictly at
the middles, impossible since $Z_X\to0$. Thus $X$ is on at
all sufficiently late negative middles.

At any such middle where $Y$ is off, its projection is
$67\alpha-884\ge0$. At the following positive start the
projection is at most $-884$, regardless of the status of
$Y$. From this middle to the next the change in $Z_Y$ is
at most
\[
             -\eta s\{(67\alpha-884)N+884P_+\}+o(N)<0 .
\]
Here $P_+/N$ is bounded below on the fixed tail. This covers
**equality** in (2), when the leading contribution from the
negative step is zero. Again a missing gate would stay
strictly negative and decrease at all later middles,
contradicting its zero limit. Hence $Y$ is eventually on at
all middles. It is on at all late positive starts too, since
their positive steps decrease $Z_Y$.

In this case only $X$ can be recurrent. The same
[one-recurrent-gate theorem](ONE-RECURRENT-GATE.md)
proves nullity. Equivalently the two alternating gradients
are independent because $h-Y$ has second coordinate $-216$
and $X$ has second coordinate zero. The
[two-step exclusion](PERIOD-TWO-EXCLUSION.md#4-null-basin-for-two-alternating-masks)
also applies directly.

The choices of step above use only the fixed data. The tail
times can depend on the trajectory. The finite-reset version
uses [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
and a countable union over rows and reset times. No conclusion
about other length-eleven rays follows from this calculation.

## 4. Exact checks

Run `python -B verify_o8_l11_persistent_top.py`. The replay
rebuilds the original grid, checks all four masks and verifies
the projection and transition bounds by affine coefficients,
including the endpoint $\alpha=884/67$. It checked 156 strict
projections for the barrier, 81 hinge inequalities and 210
paired-ratio identities and inequalities at rational test
values. These are algebra checks. They do not simulate the
training trajectory or give a numerical step threshold.
