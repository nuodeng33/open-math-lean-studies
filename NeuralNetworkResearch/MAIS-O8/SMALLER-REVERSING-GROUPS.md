# O8 — excluding smaller unbounded reversing groups

Take the [original simultaneous model](ZERO-DIVERSITY-FINITE-DECISION.md)
at any finite width, $L\ge4$, fixed $0<\varepsilon\le1$, and a
sufficiently small fixed positive step. Work off the null sets of
finite-time readout zeros and gate ties. Remove frozen units after
a finite tail reset. An unbounded unit means its parameter norm
is unbounded on the trajectory. Partition the survivors as follows.

* $U$ consists of the unbounded units with eventual fixed readout
  sign. On a common tail each satisfies the sign-lock bounds.
  Write $S_\pm$ for the sums of their squared signed separator
  coordinates $t_j^2$ by sign, and $S=S_++S_-$.
* $O$ consists of all other survivors. Put
  $E_i=\sum_{j\in O}(a_{j,i}^2+\|u_{j,i}\|^2)$ and
  $M_i=\max_{0\le l\le i} E_l$, counting from the reset.

**Theorem.** Suppose $U$ is nonempty.

1. If all units of $U$ have the same eventual sign and
   $\liminf_i M_i/S_i=0$, then every unit in $O$ is bounded.
2. If both signs occur in $U$ and $E_i=o(S_i)$, then each sign
   contributes a positive lower fraction of $S_i$ eventually.
   Consequently the total probe tends to minus infinity.
3. In particular on $E_i=o(S_i)$ the strict probe verdict is
   almost surely eventually constant. This includes the
   [coverage-domination class](SQUARE-GRADIENT-REVERSAL-BUDGET.md#4-growth-control-even-with-unbounded-sign-oscillating-units)
   under both the small-step assumptions here and the additional
   bound there, without a separate negative-anchor
   coverage assumption.

We do not assume a uniform bound on the reversing units or a
common initial radius. The theorem leaves open whether $U$ must be
nonempty on every unbounded path or its competitors must satisfy
these growth conditions.

## 1. Coverage with a historical bound

Take any nonempty group $V$ of unbounded locked units of a common
sign. Orient this sign positively by the coordinate and label
transformation of [the quiet-stretch proof](QUIET-STRETCH-EXCLUSION.md#1-orienting-the-model).
Use the notation $\mathcal R,\mathcal W$ there for correct and
wrong examples. Write $H_i$ for the total squared norm of all
units outside $V$ at time $i$ and $T_i=\sum_{j\in V}t_j(i)^2$.
This $T_i$ is nondecreasing on the tail, tends to infinity and
$T_{i+1}\le2T_i$ by the cone estimates.

**Lemma.** For each trajectory and fixed $V$ there are $\zeta>0$
and $i_0$ such that for every $i\ge i_0$ with
$\max_{l\le i}H_l\le \zeta T_i$ we have
\[
          f_V(x)\ge c_0 T_i\quad(x\in\mathcal R),             \tag{1}
\]
where $c_0=1/(16L|V|)$ suffices. In fact a unit realizing the
largest $t_j(i)$ has all correct gates at least $t_j(i)/(8L)$.
The threshold $\zeta$ may depend on the fixed step. Smaller
positive choices preserve the conclusion.

Otherwise take arbitrarily late times with historical ratio tending
to zero at which this fails. Pass to a fixed largest unit and
write $R=t_j(i)$, so $R^2\ge T_i/|V|$. On each such history
choose a starting time with this unit's $t$ of order $b_i R$,
where $b_i\downarrow0$, $b_i R\to\infty$ and
$\max_{l\le i}H_l=o(b_i^2 R^2)$. For example pass to a subsequence
and use the larger of $R^{-1/2}$ and the fourth root of the
historical ratio. The first crossing has bounded overshoot factor
by the one-step estimates. On the resulting suffix, $t$ goes from
$o(R)$ to $R$, and the logits outside $V$ are $o(t^2)$ uniformly
by the quadratic output bound.

Write $W$ for this unit's maximum rectified wrong gate. On a stretch
of $W\ge\eta t$ inside this suffix a wrong logit is at least
$\eta t^2/2-o(t^2)$, so the active residual sum is at least
$\omega_*/2$ eventually. On any segment of this stretch ending at
scale $T=t_{\rm end}$, correct gates above $\eta T$ have total
residual at most $\exp(-\eta t T/2+o(t^2))$. The other members
of $V$ contribute nonnegative logits. Therefore the large-gate
sum in [the displacement inequality (5)](QUIET-STRETCH-EXCLUSION.md#2-a-uniform-bound-on-the-wrong-gates)
is absorbed there even with these unbounded offsets. On a stretch
entering from below this gives $W\le C_W\eta t$ exactly as there.

There may be one initial stretch already above threshold. Denote
its initial scale by $t_0=o(R)$. For each prefix through scale $T$
of this stretch, use $W_{\rm start}\le B^2t_0$ in (5). The
cumulative displacement clock $D$ satisfies
\[
         (T-t_0)/L\le D\le 2C_1(B^2t_0+2\eta T).
\]
Taking also $4LC_1\eta\le1/2$, this forces $T=O(t_0)$.
Thus the stretch ends at $o(R)$ and $W\le\xi t$ on the rest,
with $\xi=C_W\eta$ as in §3 of that proof.

For clarity the intercept estimates there hold at the **end of
these finite histories**. The upper barrier $u_0-u_2$ cannot
increase except at a step sending it below $4\xi t'$.
Its initial size is $o(R)$, so the upper bound holds throughout
a final segment starting at $t=o(R)$, for instance once $t$
exceeds the square root of $R$ times the starting scale of this
part (geometric mean). For the lower barrier $Y=u_0+t/2$,
in the low region $Y<-2L\xi t$ the functional
$F=Y-z_{L,L-1}/\|x_{L,L-1}\|^2$ increases by at least
$\Delta t/(2L)$. If already in this region at the start, both
$F,Y$ initially have size $o(R)$. Before $F$ becomes positive
the scale in this region is $o(R)$. After it becomes positive
the only possible wrong gate there cannot be active. Thus $Y$
cannot decrease thereafter while in the region, so that initial
low stretch ends at $t=o(R)$ as well. Subsequent entries obey
the lower barrier estimate in the cited proof from their very
first step. Hence both intercept estimates hold throughout a
suffix starting at $t=o(R)$.

If there is a wrong activation there, every correct gate is
large at that step and remains so by §3 of the same proof.
If there is none, every gate gains at least $\Delta t/L$ per
step and starts above $-o(R)$, also sufficient. This proves (1)
by contradiction. The argument treats either orientation.

## 2. Consequences inside a dominated interval

First let $V=U$ have a common sign. Take a late interval of
consecutive states satisfying $M_i\le\zeta S_i$. We may shrink
$\zeta$ in advance. Let $P_i$ be the sum of the **actual**
residuals over $\mathcal R$, and put $b_i=\omega_*e^{-C\zeta S_i}/2$
for a fixed $C\ge B$. The subscript on $b_i$ now indexes time.
On this interval (1) implies
\[
  P_i\le e^{-c S_i},\qquad \beta_j(i)\ge b_i\quad(j\in\mathcal W),
       \qquad S_{i+1}-S_i\ge c'\eta S_i P_i.                \tag{2}
\]
Indeed $|f_O|\le B E_i/2$, and $U$ has nonnegative contributions
in the chosen orientation, so take $c=c_0/2$. For growth use the
largest $t_j$, whose active residual sum includes $P_i$, and
$\Delta t_j\ge\eta t_j P_i/2$. Choose $\zeta$ so small that
$4C\zeta<c$. In particular $P_i/b_i\to0$, and even $P_i/b_{i+1}$
tends to zero when the next state is also in the interval.

For an unbounded infinitely reversing unit in $O$ write
$W=\max_{x\in\mathcal W}[u\cdot x]_+$, $R_W$ for its active
wrong residual sum and $g$ for its actual hidden gradient
divided by the readout. When $W>0$,
\[
         -g\cdot x\ge R_W/2,\qquad
         \|g\|\le 2B R_W                                  \tag{3}
\]
for every training input $x$ by (2) and positive input inner
products. If $W$ vanishes, there can be at most one further
readout reversal within the interval. Indeed when $a<0$ and
$W=0$ all gates decrease until the sign turns positive or the
interval ends. At $a>0,W=0$ the readout is nondecreasing.
A newly active wrong gate is at most $\eta B^2 a P_i$. The
next step suppresses it by at least $\eta a b_{i+1}/2$ and
loses at most $\eta^2 B^2 a P_i$ of readout. These estimates
give the same one- or two-step induction as for bounded offsets.
They require no lower bound on $b_i$ independent of time.

While both $W_i,W_{i+1}$ are positive, (3) gives
\[
    \eta |a_i|\,\|g_i\|\le4B |W_{i+1}-W_i| .                \tag{4}
\]
Here $W$ increases on negative steps and decreases on positive
steps. If a negative readout crosses to positive at $i$ while
$W_i>0$, its increment satisfies
\[
 |a_i|<\Delta a_i\le\eta(B\sqrt{E_i}P_i-b_i W_i).
\]
Thus both $W_i$ and $W_{i+1}$ are bounded by
$C'\sqrt{S_i}P_i/b_i$. The constant is uniform on sufficiently
late intervals. These crossing bounds are square summable,
uniformly over any one interval, since
\[
 \sum_i S_i P_i^2/b_i^2
 \le C''\eta^{-1}\sum_i(S_{i+1}-S_i)e^{-c S_i/2}
 \le C''\eta^{-1}\int_0^\infty e^{-c x/4}\,dx .              \tag{5}
\]
The last inequality uses $S_{i+1}\le2S_i$. The sum is only over
the indicated consecutive dominated times.

## 3. Closing the growth estimate across intervals

For a unit that reverses forever, after its first reversal
$I=\|u\|^2-a^2\ge0$. The same-sign excursion bound in
[the square-gradient proof, §1](SQUARE-GRADIENT-REVERSAL-BUDGET.md#1-the-square-gradient-budget)
holds starting at any point of a run: up to its next reversal
the norm grows by at most a fixed factor. Indeed the estimate
there uses only $I\ge0$, the initial hidden norm and the
impossibility of reaching the sign-lock cone before a future
reversal. The one extra update through a crossing also costs a
bounded factor. Thus any segment with a bounded number of sign
changes has norm at most a fixed multiple of its starting norm.

On a late dominated interval $[l,r]$ take first the prefix with
$W>0$ throughout. Before the first negative-to-positive crossing
and after the last there are boundedly many sign runs. Once
$W=0$ there are boundedly many further runs by §2. Therefore it
suffices to control the portion between negative-to-positive
crossings of the prefix, if there are two or more. Between two
consecutive such crossing indices $i,j$, the sequence $W$
increases on the step $i$, then decreases, then increases
to time $j$. Its total variation is at most
$2W_{i+1}+W_j$. By (4) and (5),
\[
        \sum \eta^2 a_k^2\|g_k\|^2\le C
\]
on the union of these half-open intervals $[i,j)$, since each
crossing is charged at most twice. By the imbalance identity
$I_{k+1}-I_k=\eta^2 a_k^2\|g_k\|^2-(\Delta a_k)^2$ the imbalance
is bounded above by its starting value plus $C$. At every reversal
$\|u_k\|^2\le2I_k$ and $a_k^2\le\|u_k\|^2$. Intervening norms
are controlled by the excursion bound. This proves for all such
units together, absorbing all bounded survivors into a trajectory
constant,
\[
                 \max_{l\le i\le r} E_i\le C_2(1+E_l).       \tag{6}
\]
The constants are independent of the length of the dominated
interval.

If $\liminf M_i/S_i=0$, take $l$ arbitrarily late so
$(1+M_l)/S_l$ is arbitrarily small. A first exit from
$M_i\le\zeta S_i$ after this $l$ is impossible. Indeed (6)
holds up to the preceding state and the extra step increases
$E_i$ by at most a factor $(1+\eta B)^2$ from the simultaneous
update. The resulting $M_i$ is at most a fixed multiple of
$1+M_l$, smaller than $\zeta S_l\le\zeta S_i$. Therefore (6)
holds on the infinite tail. This proves part 1.

## 4. Opposite locked groups cannot be separated in scale

Suppose both signs occur and $E_i=o(S_i)$. Then $M_i=o(S_i)$
by monotonicity and divergence of $S_i$. If $S_-/S$ has lower
limit zero, take a subsequence $i$ with $S_-(i)=o(S_+(i))$.
Apply §1 with $V$ the positive locked units, writing
$T=S_+$ and $R=T_i$. The remaining squared norms have historical
maximum $o(R)$ up to $i$ by the cone bounds, monotonicity of
$S_-$ and the estimate for $M$. Choose a fixed small
$\nu\in(0,1/2)$ and let $l$ be the first crossing of $\nu R$
by $T$. Then $T_l\le 2\nu R$ and for all $l\le j\le i$ the
historical ratio to $T_j$ tends uniformly to zero.
Thus (1) holds throughout this range. The actual correct residual
sum is at most $e^{-c_0\nu R/2}$, whereas all wrong residuals
are bounded below by $(\omega_*/2)e^{-o(R)}$.

At least one negative locked unit has its negative anchor active
on this whole range by [the negative anchor test](FINITE-ACTIVITY-TESTS.md#1-a-finite-test-for-one-live-unit-amid-arbitrary-other-units).
Indeed that unbounded unit eventually passes the test and
$l\to\infty$. Thus $\Delta S_-\ge c\eta e^{-o(R)}$ at each
step for some $c>0$, using its increasing separator coordinate.
It follows that $i-l\le O(R)\exp(o(R))$ for the fixed step.

On the other hand, for $N_j$ the squared parameter norm of $V$
we have the [radial bound](BOUNDED-OFFSETS-AND-DIAGONAL.md)
\[
 N_i\le 2N_l+8\eta\sum_{l\le j<i,x}\beta_x(j)y_x f_V(j,x).
\]
It follows from the exact radial identity and absorption in the
increase of $T$, independent of the offset size. Drop the wrong
terms. As $T_j\le R$ and $N_j\le C_B T_j$ by the cone, each
summed step costs at most $C R e^{-c_0\nu R/2}$. Therefore
\[
               R/2\le N_i\le4 C_B\nu R+o(R).
\]
Choosing $\nu<1/(16C_B)$ gives a contradiction. The same argument
with signs exchanged uses the other orientation of the grid.
For clarity, when the minority sign is positive in the original
coordinates, its anchor $x_{0L}$ is eventually active by the
positive-anchor comparison and recurrence of wrong activation,
or directly by the geometry below.

In fact for a positive unbounded unit satisfying the permanent
test, if any wrong gate is active the anchor is active and remains
so at the next step. Otherwise every gate increases by at least
$\Delta t/L$ until the next wrong activation. If the latter
never occurs, $t\to\infty$ forces all gates to become positive,
a contradiction. In either orientation the anchor belongs to
the minority's correct class. This proves the two lower fractions.

The total output of $O$ on the finite training and probe set is
$O(E_i)=o(S_-)$ in the original orientation. Since $A_j\ge t_j/2$,
this is $o(\sum_{j\in U,\ a_j<0}|a_j|t_j)$. Apply
[the tilted barrier, Theorem 2](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md)
for divergence to minus infinity. This proves part 2.

## 5. Probe conclusion

For $E_i=o(S_i)$ the historical ratio also tends to zero. The
one-sign case now follows by part 1 and the
[interacting bounded survivor theorem](INTERACTING-BOUNDED-SURVIVORS.md).
The mixed case follows by part 2. Under the coverage and small-step
hypotheses of [the square-gradient estimate, Theorem 5](SQUARE-GRADIENT-REVERSAL-BUDGET.md),
the squared norm of the other units is $O((1+N_U)^\alpha)$ with
$\alpha\le1/2$ for a locked covering group of squared norm $N_U$.
Any bounded members there contribute only a bounded term, and
$N_U=O(1+S)$. If $U$ in the present theorem is nonempty this
gives the required little-oh condition. This application does not
presume that coverage domination holds on every trajectory.

## Review and finite checks

Separate AI review covered the historical suffix, both excursion
ends and the minority comparison. Run
`python -B verify_o8_smaller_groups.py` with assertions enabled.
The script tests the finite constants at lengths 4 through 64
and 1,280 exact controlled residual steps, including the increasing
and decreasing wrong-gate inequalities. Those inputs do not claim
to form complete logistic trajectories. The convergence arguments
are classical.
