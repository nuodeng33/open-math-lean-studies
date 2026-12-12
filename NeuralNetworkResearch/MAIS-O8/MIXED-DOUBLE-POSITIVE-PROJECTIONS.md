# O8 — two mixed ties with positive projections

Work at width one with any fixed positive diversity and the sufficiently
small steps of [the alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md).
Take an infinitely reversing trajectory off its null sets, converging
to $(0,u_*)$. Suppose only two ties at the limit remain, at a
positive input $P$ and a negative input $Z$. Put
$U=P\cdot u,\ V=Z\cdot u$, and denote the corresponding binary
statuses by $p,z$. Assume the actual limiting half-weight gradients
satisfy
\[
 h_{pz}=(a+\alpha p)P-(b+\gamma z)Z,\qquad
 a,b,\alpha,\gamma>0 .
\]
The oriented inputs here are the actual vectors, with $\alpha,\gamma$
their positive half-weights. The letters $a,b$ in this note are
constants. Denote the readout by $w$. Set
\[
 D_{pz}=P\cdot h_{pz},\qquad E_{pz}=Z\cdot h_{pz}.
\]
Assume
\[
 D_{pz},E_{pz}>0\quad\text{for all four statuses},\qquad
 D_{00}<D_{11},\qquad a\gamma\ne b\alpha.                \tag{1}
\]
These are finite data tests. The first inequality makes all tied
gates increase on a late positive step and decrease on a negative
step. In fact
$u'=u+\eta w h_{pz}-\eta w^2 v_i$ with bounded $v_i$ having
strictly positive projections on the two inputs, by the integrated
sigmoid derivative. Put
$H(u)=h_{pz}\cdot u$ on the actual chamber on this tail.

The [weak return theorem](WEAK-RETURNS-AND-CURVATURE.md) now
removes both $a\gamma\ne b\alpha$ and the arithmetic condition
in the following sufficient test. We retain the original calculation
for comparison and finite verification.

**Theorem.** Define
\[
 I=\left[\max(83/100,E_{01}/E_{11}),\
           \min(D_{00}/D_{11},E_{00}/E_{11})\right].
\]
If $I$ is empty, or passes the algebraic unit test of
[the scalar word lemma](SCALAR-SWITCH-ENTROPY.md) with
$(a_0,a_1,c)=(E_{00},E_{01},E_{11})$, then the specified
infinitely reversing basin is null under absolutely continuous
initialization for sufficiently small fixed steps. For that test
one may scale all three coefficients by a common positive constant.

## 1. Positive starts have the positive-label gate off

Write $Q=Q_\infty$, $q=Q-1$, $\kappa=1-q$,
$1/(256L^2)<q<1$. Use the consecutive alternating readouts
$A,-C,A_+,-C_+,\ldots$, all displayed magnitudes positive.
The two pre-step states form a pair, called start and middle.
Let $r=C/A,\ t=A_+/C$. Then
\[
 r=q_i-\eta H(u)/A,\qquad t=q_{i+1}+\eta H(u')/C,\qquad
 q_i=Q_i-1\to q.                                           \tag{2}
\]
For fixed data the following estimates hold on sufficiently late
tails. When $q$ is bounded away from one by a fixed gap, both
ratios approach $q$ up to an error tending uniformly to zero with
the step. Indeed the [middle-range bound](PERIOD-TWO-EXCLUSION.md)
gives this once $4\eta(2L+1)$ is below the gap. For any fixed
step the successive ratios are also bounded above and away from
zero on the trajectory by the alternating recurrence.

If $p=1$ at the start, the middle has $p'=1$ and $z'\ge z$.
Whenever $r\le1-\delta$ for a fixed $\delta>0$, the increment
across the pair is
\[
      \eta[(A-C)h_{1z}+\gamma C(z'-z)Z]+O(A^2).
\]
Both tied gates increase, as does $H$. Its possible gradients
in this displacement are $h_{10},h_{11}$, both strictly positive
on $Z$ and each other since $h_{10}=h_{11}+\gamma Z$.
When $q$ is away from one this precludes any late such start.
For $q$ close to one it still precludes $p=1,H\ge0$:
then $r\le1-\kappa/2$ and the two conditions persist.

An entry from $p=0$ to $p_+=1$ needs $p'=1$ and
$r\le D_{00}/D_{11}+o(1)$ by the $U$ increments. Choose the
cutoff for $\kappa$ below $(1-D_{00}/D_{11})/4$. In the near-one
range an entry forces $\eta H(u)/A$ bounded below by half that
gap. It remains positive at the next start by the Lipschitz
estimate $|\eta\Delta H|\le\eta^2(2L+1)^2(A+C)$, for sufficiently
small step. Such entry is therefore impossible. If $p=1$ forever
at starts we must have $H<0$ there, forcing $z=1$ and hence a
fixed mask, a null event. Thus take $p=0$ at all late starts.

## 2. The two possible words

Write $PP=\|P\|^2$, $ZZ=\|Z\|^2$ and $PZ=P\cdot Z$.
Take
\[
      PZ/PP<\rho<ZZ/PZ,\qquad J(u)=V-\rho U .
\]
The inputs are independent and $PZ>0$. Since $E_{00}>0$,
$\rho<a/b$. We have $J(P)<0<J(Z)$ and hence
\[
         J(h_{11})<J(h_{01})<J(h_{00})<0.
\]
A middle of type $00$ requires $H>0$. Otherwise $t\le1-\kappa/2$
eventually by (2), the following start also has mask $00$,
and the two-step increments of both gates and $H$ are strictly
negative. This would repeat, contrary to convergence. Thus
$V<(a/b)U<0$ and $J<0$ at $00$ middles. Also $J<0$ at $10$ middles.

At $01$ middles $H<0$, so $t\le1-\kappa/2$ on the tail.
Consequently the gain of $J$ between middles in units of
$\eta C$ is $-J(h_{01})+t J(h_{0z_+})+o(1)>0$.
For $11$ middles we claim $t\le1+o_{\eta\to0}(1)$ on sufficiently
late tails uniformly in $q$. Indeed $U<0$ at the preceding start
implies $U'\le\eta D_{00} A$ and $V'>0$ gives
$V\ge-\eta E_{00} A$. Thus $H(u)\le b\eta E_{00} A$,
$H(u')\le(a+\alpha)\eta D_{00} A$. By (2), $r\ge q/2$ and
$t\le q+o(1)+2(a+\alpha)\eta^2 D_{00}/q$. Use the fixed positive
lower bound for $q$. The strict gap between $J(h_{11})$ and
$J(h_{01})$ makes the corresponding gain of $J$ strictly positive
at these middles too. Therefore a nonnegative $J$ at a late middle
would force perpetual strict increase. This excludes $01$ middles.

An off $Z$ at a middle cannot become active at the next middle.
Indeed the intervening positive start has status $00$. From $00$
the change of $V$ is at most $\eta E_{00}(A_+-C)$ using the
negative quadratic corrections. Also $A_+-C\le\eta H(u')
\le\eta b |V'|$, so the gain is less than $|V'|$ for small steps.
From $10$ an entry would require $t>E_{10}/E_{00}>1$ and
$|V'|<\eta E_{00} A_+$. The next positive start has $U_+<0$,
so $U'\le\eta C(D_{10}+o(1))$. Thus (2) gives
\[
        t\le q+o(1)+\eta^2[(a+\alpha)(D_{10}+o(1))+bE_{00}t],
\]
incompatible with that fixed ratio gap.

If $Z$ is always off at late middles it is then always off at
starts and only $P$ can recur. The two slopes for $P$ are strictly
positive and the gradients independent since $b>0$. The
[same-sign argument](LENGTH-FOUR-NEAR-CRITICAL.md#2-a-single-tie-with-the-two-slopes-of-the-same-strict-sign)
and its middle-range counterpart apply, with the other tie fixed
off. That branch is null. We thus only need pairs
\[
                      (00,11),\qquad (01,11).
\]

## 3. Entropy on the remaining compact range

The bound $r\ge q-o(1)-b\eta^2 E_{00}$ at $11$ middles and the
strictly negative starting gate $U$ imply
$q\le D_{00}/D_{11}+o_{\eta\to0}(1)$ on trajectories of this
type: otherwise $U$ would strictly decrease between starts.
In particular $q$ is now bounded away from one by a fixed gap,
so all late ratios tend uniformly to $q$ up to errors vanishing
with the step, by Section 1.

A constant pair type is excluded almost surely by
[two-step instability](PERIOD-TWO-EXCLUSION.md#4-null-basin-for-two-alternating-masks):
$h_{00},h_{11}$ are independent since $a\gamma\ne b\alpha$,
and $h_{01},h_{11}$ since $b+\gamma>0$. If both words recur
then changes in both directions of the starting $Z$ gate and
the displacement $\eta A(E_{0z}-r E_{11}+o(1))$ imply
\[
 E_{01}/E_{11}-o_{\eta\to0}(1)
    \le q\le E_{00}/E_{11}+o_{\eta\to0}(1).
\]
Here and above one can first fix the step and take limits along
arbitrarily late occurrences, absorbing trajectory-dependent
$o(1)$ terms, and then use the uniform ratio estimates.

Set $x=V/(\eta A)$ at positive starts. Its sign determines the word,
and
\[
 x_+=\frac{x+E_{0z}-r E_{11}+o(1)}{rt}.
\]
This variable is uniformly bounded on late tails: all one-step
magnitude ratios are bounded by a common $\rho_0<1$, and summing
the future hidden increments bounds $|V|$ by
$\eta A (2L+1)\|Z\|/(1-\rho_0)$. Thus the actual pair recursion
is within vanishing error of (1) in
[the scalar word lemma](SCALAR-SWITCH-ENTROPY.md). The possible
limiting $q$ values as steps shrink are in the closed interval
above intersected with $[1/(256L^2),D_{00}/D_{11}]$. For $q\le
83/100$, $2q^4<1$ already gives the required word bound without
an algebraic test. Above that threshold the test on $I$ gives
the strict word bound. The two independent tied normals determine
a line; apply Section 3 of the scalar word lemma to conclude.

## 4. Finite length-five and length-six tests

Run `python -B verify_o8_switch_entropy.py` with SymPy.
Among the isolated multiple-tie rays with nonnegative probe and
exactly two ties of different labels, six pass (1) at length five
and sixteen at length six. The test enumerates the balanced rays by
primitive cross products and checks the two coefficients in the
$P,Z$ basis, both inner products on each mask and independence of
the two constant pair types. Here all data after a common scaling
are integers, including the three scalar coefficients. In general
the finite factor test uses coefficients rational after a common
positive scaling and rational bounds for the testing intervals.

Each nonempty interval is divided into 256 closed intervals.
Starting with the empty word, keep the range of the partial sum in
(3) of the scalar word lemma. Its sign gives the next letter
constraint since the omitted denominator is positive. Extend by
both letters when zero is possible. Bound each new summand by
interval multiplication, retaining all words for which the new
sum might be zero. On a subinterval with upper endpoint $h$ stop
once $2h^{4l}<1$. These operations use integer endpoints with
a common denominator raised to the current polynomial degree.
Any feasible return violating the strict word bound is necessarily
included. For each retained polynomial factor over the integers,
check every irreducible factor with unit leading and constant
coefficients for roots in the full original interval.

The longest tested word lengths were 7 and 16 respectively.
There were 30 candidate polynomials at length five and 536 at
length six. None had such a root. These finite checks establish
the required arithmetic condition for the 22 rays only. The
asymptotic estimate uses the analytic and volume arguments above,
which received an independent AI proof review.
