# O8 — a finite decision with a bounded companion

Use the original width-two simultaneous update with
$L\ge4$, $0<\varepsilon\le1$ and sufficiently small fixed
positive step. Put $B=2L+1$, $h=\lceil L/2\rceil$,
$X=(1,h,0)$ and $P=(1,0,1)$. Write $z_i=u\cdot x_i$ for
a **signed** gate and use $[z_i]_+$ for its activation.
A training input is positive if $c>p$ and negative if $p>c$.

**Result.** Add the two tests of §1 to the
[finite activity rule](FINITE-ACTIVITY-TESTS.md#2-a-finite-stopping-rule-at-any-width).
Both added tests return eventual strict probe verdict zero
up to a null set. At width two the combined rule terminates
almost surely on every unbounded trajectory class with an
unbounded unit of eventual strict readout sign, under an
absolutely continuous initial law. No cap is required for this
assertion. At lengths four and six in §5 this yields a two-sided
terminating computation on a growing initial cap, as well as
bounds on the full Gaussian law.

## 1. The additional strict tests

A row is **tested positive** or **tested negative** if it has
passed the corresponding [permanent test](FINITE-ACTIVITY-TESTS.md#1-a-finite-test-for-one-live-unit-amid-arbitrary-other-units).
Keep that status once acquired. Retain the original rule if
both units have stopped (by death or that test).
For the following additional tests require both units live.

* If one row has tested negative, return zero.
* If one row has tested positive, check that row and the other
  row by the conditions below. If they pass, return zero.
  Either ordering can be used.

For the second test write $b=u_0$, $t=u_2-u_1$ separately
for each row. For the tested positive row, called row 1,
let $Z=x_{L,L-1}$ and define
\[
 \delta=\frac1{64L(2L+4)},\quad
 D=b-u_2,\quad Y=b+t/2,\quad F=Y-z_Z/\|Z\|^2 .
\]
Here $z_Z=u\cdot Z$. Require
\[
 \begin{split}
  &D<5\delta t,\quad Y>-(2L+3)\delta t,\quad
                       F>-(2L+2)\delta t,\\
  &z_i>t/(16L)\ (c_i>p_i),\qquad z_i<0\ (p_i>c_i).             \tag{1}
 \end{split}
\]
For row 2 require all negative gates strictly below zero.
Use either of the following cases, using its own $t,b$.

* $a>0,\ t>0,\ b<t$.
* $a<0$ and either $z_P<0$ or both
  $t>L[z_P]_+$ and $t-b>L[z_P]_+$.

With $M_2=(-a_2)_+\max_i[z_{2i}]_+$,
$\ell=\min_i\omega_i/2$, also require
\[
                \exp\big(M_2-t_1^2/(32L)\big)<\ell/(4B^2) .     \tag{2}
\]
All these are finite tests on actual states. Use the step
bounds of the permanent test, $\eta\le1$, and
$4B^3\eta\le\delta$ in the next arguments.

## 2. Persistence on row 1

We prove (1) with a relaxed wrong-gate condition
$z_i\le\delta t$ and weak inequalities on the other bounds.
The permanent test preserves $t>0$, $t/2\le a\le3Bt/2$,
and $\Delta t\ge0$. Every gate, $t,D,Y$ changes by at most
$\delta t$ in absolute value by the step bounds. As long as
row 2 has negative readout and no negative gates active, its
gates decrease and its readout increases. Until a sign change,
its negative offset on each positive input is at most $M_2$ in
absolute value and its negative-input contributions vanish.
After a change we prove in §3 it stays positive or dies.
Thus throughout the induction when coverage holds, the
total positive residual $R^+$ is less than $\ell/(4B^2)$
by (2), and every negative residual is at least $\ell$.
Indeed row 1 supplies at least $t^2/(32L)$ on all positives,
and neither row supplies a negative logit on negatives.

On a step of row 1 without an active negative, every newly
positive wrong gate reaches at most $\eta B^2 a R^+$.
If a negative is active, every training gate decreases by
at least $\eta a(\ell-B^2 R^+)$ since all input products
are at least one. This proves the relaxed wrong-gate
condition inductively. We detail the adaptation of the
[coverage proof](QUIET-STRETCH-EXCLUSION.md#3-every-correct-gate-is-eventually-large)
so that the tests do not assume asymptotic behavior.

If a negative with $c\ge2$ is active, write
$r=u_1/t$, $\bar b=b/t$. Using $z_{21}/t\le\delta$,
\[
       r>-\tfrac12-(\bar b-1/2)/(2c+1),\qquad
          (1-3/(2c+1))(\bar b-1/2)<\delta .
\]
In fact $\bar b+c>0$ by the lower bound on $Y$ and
$r>-(\bar b+c)/(p+c)$. Hence $D/t<3\delta$.
Otherwise $D$ cannot increase, since its coefficients
are $y_i(1-c_i)$ on active inputs. This preserves the
upper bound on $D$. Consequently
$4(\bar b-1/2)=(z_{21}+3D)/t\le16\delta$.

For the lower bound, when $Y\ge-2L\delta t$ the next
$Y$ is at least $-(2L+1)\delta t$ and the relaxed wrong
bound gives $F'\ge-(2L+2)\delta t'$. In the other region
$Y<-2L\delta t$, the only possible active negative is $Z$:
an active negative with $p+c<2L-1$ forces
\[
 z_Z/t>(1-Y/t)\big((2L-1)/(p+c)-1\big)>\delta .
\]
In this region $F$ cannot decrease. Each positive contributes
the coefficient $1+(c-p)/2-Z\cdot x_i/\|Z\|^2\ge1/2$,
and $Z$ contributes $1/2$ when active. If $Z$ is active,
$Y\ge F$ before the step, and $Y'\ge-(2L+3)\delta t'$.
If not, $Y$ cannot decrease. This proves the two lower bounds.

At a step with a wrong activation,
$r+1/2>(1/2-\bar b)/(p+c)$ for that input.
If $\bar b\le1/2$, each correct gate divided by $t$ is
at least $\bar b+1/2+(1/2-\bar b)/(2L)$, which is
at least $1/(2L)-(2L+3)\delta$. Otherwise each such ratio
is at least $1-8L\delta$. Both bounds exceed $1/(4L)$.
The one-step change then preserves coverage in (1).
With no wrong activation every training gate increases by
at least $\Delta t/L$, also preserving coverage.

## 3. Persistence on row 2 and correctness of the verdict

We work off the null finite-time gate and readout tie events.
For a live row with all negative gates off and $z_P<0$,
one has $u_2>0,b<0,t>0$. In fact if $u_2\le0$, the
maximum on the whole rectangle is at $P$ or $(1,L,1)$.
If $u_1\ge u_2>0$, the negative $(1,L,L-1)$ has at least
the gate of the largest positive input $(1,L-1,L)$.
Both alternatives are impossible. Also, whenever all
negative gates are off, $t>0$ and $b<t$, the probe gate
is negative: $z_X\le-u_2$ by $(1,h,1)$, and when
$u_2\le0$ we have $u_1\le-t$.

While row 2 has negative readout all its gates decrease
and no negative example turns on. If $z_P<0$ this continues
to hold. Otherwise write $E=\eta |a|\sum_{\rm active}\beta_i$.
The drop of $z_P$ is at least $E$, and the drops of $t$
and $t-b$ are at most $LE$ by their coefficients $c-p$
and $c-p-1$. Thus while $z_P$ stays nonnegative the second
pair of strict inequalities for a negative row persists.
This includes the step into a positive readout if $P$ stays
active. If $P$ turns off and the row remains live, use the
preceding geometric observation. If death occurs at a negative
pre-step, the old probe gate was negative and the update
only decreased it. Consequently death gives zero contribution
and a live sign change enters $a>0,\ t>0,\ b<t$ with no
negative active example.

In the positive regime $t$ is nondecreasing and $b-t$ is
nonincreasing. From a step with all negative gates off, all
training gates increase and $a'\ge a>0$. Any newly active
negative gate has height at most $\eta B^2 a R^+$. If one
appears, on the following step every gate decreases by at
least $\eta a'(\ell-B^2 R_{\rm next}^+)$. Thus the negative
gates are all switched off and the readout loss is at most
$\eta^2 B^2 a R^+<a/2$. The readout therefore stays positive.
This argument uses the previous $R^+$ for the overshoot,
and only the separate common upper bound for the next one.
Together with §2 it is a forward induction, since row 1
advances at each step with the stated coverage, row 2 has
the required offset sign or bound at each pre-step, and a
newly positive negative gate on row 2 lasts at most one step.
After death $t>0,b<t$ give a negative probe gate by the
observation above. A dead row contributes nothing to training
and the induction continues on row 1.

For the asymptotic verdict we use the following facts.
A tested unit cannot stay bounded unless the other unit
is unbounded. Otherwise its active residual is bounded below
on all steps and $t$ in the oriented coordinates grows
without bound. More precisely, for a bounded tested unit
the sum of its active residuals is finite by its positive
lower bound on oriented readout and the increment of the
oriented separator. Thus at each sufficiently late time
any active input has margin tending uniformly to positive
infinity on those steps. For a tested negative unit,
$(1,L,1)$ stays active by the permanent test, so a bounded
tested negative forces the other readout to be eventually
negative with unbounded parameters. For a tested positive
unit satisfying (1), all positives stay active, so if this
unit stays bounded the partner must likewise be eventually
positive and unbounded.

Hence in the first extra test there is an unbounded unit
of eventual negative sign. If the other dies, a frozen
logit cannot prevent divergence to minus infinity. Otherwise
use [the forcing theorem](FORCED-REVERSAL-BUDGET.md) and
[the bounded companion result](INTERACTING-BOUNDED-SURVIVORS.md#7-strict-verdict)
to get verdict zero almost surely. In the second extra test,
if both survive, at least one unbounded unit of eventual sign
exists by the preceding paragraph. Thus the
[width-two escape verdict](LEFTMOST-POSITIVE-RESIDUAL.md#3-excluding-the-extra-positive-contribution)
is zero almost surely. If row 2 dies its frozen contribution
is zero as shown above, and the positive tested unit is
unbounded with eventual zero probe activation. This proves
correctness of both tests.

## 4. The tests cover positive escape even for a negative companion

Consider two survivors, with at least one unbounded row of
eventual sign. A negative such row eventually passes the
first extra test. If both rows are unbounded then neither
can reverse infinitely often by the forcing theorem and
both pass their permanent tests. Thus it remains to treat
an unbounded eventually positive row 1 with a bounded
surviving row 2. If the other unit instead dies the original
stopping rule already suffices.

Row 1 eventually passes its permanent test. By the cited
coverage proof, on a tail
$D\le5\xi t$, $Y\ge-(2L+3)\xi t$, $z_Z\le\xi t$, and
all positive gates are at least $t/(8L)$, with
$\xi=C_W\eta$. Take the step sufficiently small that
$\xi<\delta/2$. This gives strict slack in the first three
tests of (1). There are arbitrarily late times with no
negative input active on row 1 by the
[pulse bound](TWO-EXTREME-RESIDUALS.md#4-interior-points-on-the-nearest-positive-diagonal).
At those times (1) holds strictly, and (2) holds eventually
since $t_1\to\infty$ and the companion is bounded.

By [the bounded row analysis](TWO-EXTREME-RESIDUALS.md#5-bounded-surviving-rows)
row 2 has eventually fixed sign and no active negatives,
almost surely. A positive companion eventually has $z_P<0$,
so passes by the first observation of §3. A negative companion
passes whenever $P$ turns off. If $P$ stays active, its gate
and the readout tend to zero by the divergent residual there.
Its hidden vector has a finite limit since all coordinates
are nonincreasing and bounded. At the limit $b=-u_2$, and
$u_1\le0$ since $z_{21}=2u_1\le0$ there.

* If $u_2>0$, then $t>0$ and $t-b>0$ at the limit, so the
  two strict inequalities against $L z_P$ hold eventually.
  The same is true if $u_2=0$ and $u_1<0$.
* If both slopes vanish, $b=0$ at the limit. All coordinates
  on the tail would be nonnegative, with strictly positive
  bias, contrary to inactivity of the negative training gates.
* If $u_2<0$, every positive other than $P$ is strictly
  inactive at the limit: its coin is at least two, and
  its gate is $(c-1)u_2+p u_1$. On an eventual $P$-only
  mask the exact identity
  \[
   z_P'+\sqrt2\,a'=(1+\sqrt2\,\eta\beta_P)(z_P+\sqrt2\,a)
  \]
  holds with the actual coupled residual. Both terms on
  the left tend to zero, so the right-hand linear form
  must vanish at a finite time. This is a null event by
  [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
  and countability of possible starting times.

These cases show that the second extra test eventually
fires if neither earlier decision has been made.

## 5. Two-sided probability bounds

For a finite horizon $N$ let $p_b(N)$ be the probability of
stopping by then and returning $b\in\{0,1\}$. As in
[the finite integration argument](FINITE-ACTIVITY-TESTS.md#2-a-finite-stopping-rule-at-any-width),
\[
    p_1(N)\le \liminf_k q_\eta(k)\le\limsup_k q_\eta(k)
                                             \le1-p_0(N).
\]
Their limiting gap is the nonstopping probability. For
computable inputs and Gaussian initialization the finite bounds
are computable by interval subdivision, including the new
tests. On finite sign chambers all new boundaries are linear
or polynomial after taking a logarithm in (2), and after
choosing an attaining gate for the maximum. None of the
testing equalities is identically true on an open chamber:
in particular in (2) the row 1 slope square has nonzero
coefficient. One need not resolve a tie in the maximum to
enclose its value. Use the finite-time density and the
earlier convention for a frozen logit identically zero.
The tests require no numerical value of an unknown asymptotic
constant to run.

At $L=4$, $0<\varepsilon<28/55$, or
$L=6$, $0<\varepsilon<16/37$, take the initial event
\[
              \mathcal B_D=\{\|a_0\|\le D,\ \max[z_{ji,0}]_+\le D\}
\]
with $D\le d_0\eta^{-1/38}$ in
[the polynomial-cap theorem](POLYNOMIAL-CAP-DRIFT.md#5-width-two-and-growing-initial-caps).
For every sufficiently small fixed step in that theorem
and the preceding arguments, the combined rule terminates
almost surely on $\mathcal B_D$:
after a death use [the one-row rule](POSITIVE-DIVERSITY-FINITE-DECISION.md)
for termination and the original frozen-offset rule for
the verdict,
on escape apply §4 above, and convergent surviving pairs
are null by the small-curvature and disjoint results there.
This last assertion uses lengths four and six specifically.
For any computable positive $D$ with this promise, restricting
the two stopping probabilities to $\mathcal B_D$ and using
$\Pr(\mathcal B_D)-p_0(N;\mathcal B_D)$ as upper bound
therefore gives a terminating computation to arbitrary
absolute accuracy on this initial event. In particular it
works on every prescribed fixed such cap with sufficiently
small step. Conditional probabilities follow by dividing
by the positive computable mass.

On the full Gaussian law in these two ranges the **limiting
gap of finite certificates** is at most
$C\exp(-c\eta^{-1/19})$ for fixed Gaussian scale. This
strengthens an oscillation estimate alone. It also bounds
the uncomputed tail in the full positive stopping sum by
the current finite gap, with no assertion that the latter
tends to zero at the given step. We do not obtain a
two-sided terminating algorithm at arbitrary accuracy on
the full law. At length five the escaping class is covered,
but the convergent two-negative switching possibility remains
in the current estimates.

## 6. Rational-state variant and verification

In (2) one may replace the exponential test by the stronger
polynomial inequality
$1+t_1^2/(32L)-M_2>4B^2/\ell$, using $\exp x\ge1+x$.
This holds eventually on the same covered paths in §4,
so the termination conclusions are unchanged.

Two independent AI reviews checked the persistence estimates,
negative companion cases, and probability argument. Run
`python -B verify_o8_escape_decision.py`. The replay checks
89,426 grid inequalities and 1,176 allowed companion states,
including both signs, and tests the exact $P$-only identity.
The function `extra_zero` implements the two sufficient
decisions at rational states, using the stronger inequality
and checking the permanent conditions at that state. The tests
include 36 affirmative decisions and cases where this partial
rule does not decide. This is not a complete interval integration
implementation for the width-two probability.
