# O8 — the probe limit on paths with eventual readout signs

Consider the same positive-diversity, any-width hypotheses as
[the permanent activity tests](FINITE-ACTIVITY-TESTS.md).
No joint norm bound, fixed training masks, decay of the training
loss, square summability, or predetermined bound on switching
times is assumed. Use the strict positive-probe convention.
Let $E$ denote the event that every surviving unit eventually
has a fixed strict readout sign. Training-dead units are frozen
and their signs play no role.

**Theorem.** On $E$ the probe logit converges in
$\mathbb R\cup\{-\infty\}$. In the absence of a negative unbounded
unit it has a decomposition on a tail
\[
                         f_k(X)=M_k+e_k,
 \qquad M_k\uparrow M_\infty\in\mathbb R,\qquad e_k\to0 .     \tag{1}
\]
Here the arrow allows equality. The error consists exactly of
the contributions of bounded survivors whose readouts tend to zero.
If no such units occur the strict probe verdict is eventually
constant, including when its limiting logit is zero.

This last conclusion applies when every survivor eventually
enters the basic sign-lock cone, even if none of the extra intercept
or negative-anchor tests has been checked. It also holds almost
surely on $E$ whenever a training-dead unit has a strictly positive
probe gate at death, regardless of the number of live units.

## 1. Bounded units have convergent parameters

If a negative unbounded unit exists, the
[tilted barrier](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md)
already forces $f_k(X)\to-\infty$ on $E$. Hence work without
negative unbounded units for the rest of the argument.
All unbounded units then contribute exactly zero to the probe
eventually by Theorem 3 there. The remaining bounded units provide
bounded training offsets for that application.

Each negative-label residual
$\beta_i=\omega_i/(1+\exp(y_i f_k(x_i)))$ is bounded below by a
fixed positive trajectory-dependent number, since all negative
contributions to the training logits come from bounded units.
For any bounded survivor write $s$ for its eventual sign, $A=sa$
and $t=s(u_2-u_1)$ as before. Put $R=\sum_{\rm active}\beta_i$.
Along this tail
\[
 \Delta t=\eta A\sum_{\rm active}|c_i-p_i|\beta_i
               \ge\eta A R,\qquad \|\Delta u\|\le\eta B A R .
\]
Thus $\sum A R<\infty$ by boundedness and $u$ converges absolutely.
Call a step exceptional for this unit when at least one negative
training input is active. This definition uses the same negative
label for both readout signs.

If exceptional steps occur only finitely often, all subsequent
active inputs have positive label, so $a$ is nondecreasing and
bounded, giving convergence. Otherwise $A\to0$ along exceptional
steps by the positive residual bound. For $s=+1$, $A$ cannot
decrease between exceptional steps. At any ordinary step it is
bounded by its value at the next exceptional step. Thus $A\to0$
on the full sequence.

For $s=-1$, $A$ cannot increase at ordinary steps. If some
negative-label gate is strictly positive at the hidden limit,
every sufficiently late step is exceptional and we are done.
Otherwise the total possible upward increment of $A$ at one
step is bounded by
\[
             \eta\sum_{i:y_i=-1}\omega_i[u\cdot x_i]_+
                         \longrightarrow0.
\]
Hence $A$ tends to zero also immediately after exceptional steps,
and the intervening ordinary steps can only decrease it. This
proves convergence of every bounded survivor and the implication
\[
        \lim A>0\quad\Longrightarrow\quad
         \text{eventually every negative-label gate is off}. \tag{2}
\]
The proof does not assume that a bounded unit with zero limiting
readout ceases to switch masks.

## 2. The monotone part

For any bounded unit covered by (2), the actual readout is
nondecreasing on a tail. When $s=+1$ the probe gate increases
since its inner product with every active input is positive.
Thus the probe contribution is nondecreasing. For $s=-1$ the
magnitude of the negative readout and the positive part of the
gate both decrease weakly, so their negative product is again
nondecreasing. Add these finitely many bounded contributions and
the frozen offsets to obtain $M_k$ in (1). Each remaining bounded
contribution tends to zero. This proves the logit limit.

If $e_k$ is absent and $M_\infty=0$, monotonicity implies
$M_k\le0$ on the tail, giving the strict verdict zero. A nonzero
limit already determines the verdict by its sign. In particular on
the [basic sign-lock cone](BOUNDED-OFFSETS-AND-DIAGONAL.md#1-improved-sign-lock-step-size)
each remaining $A\ge t/2$ stays bounded away from zero, which
proves the stated consequence there.

## 3. The frozen offset and probability

Under absolutely continuous initialization fix an integer time $j$
and unit $i$ dead then with $u_i\cdot X>0$. The full state at $j$
has an absolutely continuous law by
[finite-time regularity](ZERO-DIVERSITY-FINITE-DECISION.md).
On these states the entire future of all other units is independent
of the **value used** for this unit's readout, because this unit
never contributes to training again. No statistical independence
of parameters is being assumed. Fix the other coordinates, including
$u_i$. The future sign event for survivors is fixed. On it a finite
total probe limit of zero requires at most one value of $a_i$,
since the offset is $a_i[u_i\cdot X]_+$ with strictly positive
coefficient. Fubini and a countable union over $j,i$ prove the
null assertion.

In summary let $H$ be the subset of $E$ with all of the following:
no unbounded negative unit, zero limiting logit, no frozen unit
with positive probe gate, and some bounded never-dead readout
tending to zero. For $q(k)=\Pr(f_k(X)>0)$,
\[
 0\le\limsup_k q(k)-\liminf_k q(k)
                   \le\Pr(E^c)+\Pr(H).
\]
This follows by dominated convergence on the complement. Inside
$H$ one may further require a positive-sign vanishing readout with
nonnegative limiting probe gate: otherwise all vanishing positive
terms are eventually zero, $e_k\le0$ and $M_k\le0$ on a tail.
The two exceptional events are not shown to be null. In particular
convergence of the logit alone has not been used to decide a
zero-limit strict sign.
