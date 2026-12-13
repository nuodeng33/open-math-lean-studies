# O8 — width two, eventual strict training accuracy forces escape

Take positive diversity, $L\ge4$, width two and the
simultaneous fixed-step update with $\eta>0$. Let $B=2L+1$ and
$\tau=\eta\sum_i\omega_i/(1+\exp F_i)$ where $F_i=y_i f(x_i)$.
Write $x=\|\Theta\|^2$.

**Theorem.** Suppose eventually all $F_i>0$ and
$\tau\le1/(8B^3)$. Then [escape](FOUR-LOG-ENTRY.md)
occurs. In particular at $0<\eta\le1/(4B^3)$ eventual
strict correctness alone is equivalent to escape, to
loss tending to zero and to a positive limiting
normalized minimum margin. This is deterministic.
No positive uniform lower bound on the raw margins is
assumed. In particular, off escape, infinitely many
iterations have a nonpositive training margin in the
stated step range.

Even without any step restriction a strictly correct
width-two classifier has $f(X_*)\le0$. There must be
one readout of each sign, so the positive region is
the strict superlevel set of a concave function (the
positive row's affine form times its magnitude minus
the other ReLU times its magnitude). It is convex.
A positive probe and the positive training point $(h,L)$,
$h=\lceil L/2\rceil$, would give a positive value at
the negative training point $(h,1)$.

## 1. Signs and unbounded rows

Use the tail of strict correctness. Both classes occur,
so the readouts have opposite signs and each row is
active at **every** input of its matching label. The
two signs cannot interchange in an update, since
\[
                    a\cdot a'=\|a\|^2+\sum_i\eta\beta_i F_i>0 .
\]
Here $\beta_i=\omega_i/(1+\exp F_i)$. Each unbounded row
eventually locks by [the sign cone](BOUNDED-OFFSETS-AND-DIAGONAL.md#1-improved-sign-lock-step-size).
To check the step convention, use effective step $\tau$
and weights $\eta\beta_i/\tau$. In the fixed sign $s$,
$t=s v\cdot u$ increases, $v=(0,-1,1)$, and
$\|\Delta u\|\le (B-1)\Delta t$. The imbalance is bounded
below by the minimum of zero and its reset value.
Thus unboundedness forces $t\to\infty$ and
$\|u\|,|a_j|\le (B-1)t+O(1)$. Summing
$\Delta I\le B^2\tau |a_j|\Delta t$ gives
$\limsup I/t^2\le (B-1)/(16B)<1/8$.
All cone estimates apply step by step.

For the set $U$ of these rows let $\tau_U$ denote the
mass of inputs touching any of them. By the cone growth
and the radial estimate,
\[
    \sum_{k<n}^{\rm tail}\tau_{U,k}=O(1+\log(1+x_n)),
      \qquad x_n=O(1+n).                                    \tag{1}
\]
Indeed $\log(t'/t)\ge\tau(v\cdot h)/4$ in the cone with
$h$ the normalized masked signed input sum. As in
[the radial absorption](SQUARED-RESIDUAL-ESCAPE.md#2-the-other-rows-cannot-account-for-the-growth-alone),
the total squared movement of $U$ up to $n$ is bounded
by half its terminal squared norm. The other row logits,
if present, are bounded, and
$\sum_i\eta\beta_i F_i\le\eta$, proving the linear bound
by summation. This also covers $U$ empty.

## 2. No bounded row can supply a whole label forever

If both rows are bounded, each has matching active
mass bounded below. Its monotone bounded $t$ gives
$\sum |a_j|<\infty$. This contradicts the positive
nondecreasing joint readout norm.

Suppose exactly one row is bounded and call it $j$.
At all matching inputs its margin is bounded above by
its own bounded logit, hence $\eta\beta_i\ge b>0$
there. Its matching inputs span $\mathbb R^3$. In
$(p,c)$ coordinates use $(0,1),(0,2),(1,2)$ for
the positive label, $(2,1),(3,1),(3,2)$ for the negative
one. All their heights are positive. Consequently
\[
        s\Delta a_j\ \ge\ c\|u_j\|-B\|u_j\|\tau_U
\]
for some $c>0$, by the positive minimum of the sum
of absolute projections on the unit sphere. Every
wrong-label input for this row is active on the other
row. Except on $O(1+\log n)$ steps up to $n$ by (1),
we have $\tau_U\le c/(2B)$.

On those good steps $s\Delta a_j\ge c\|u_j\|/2$ and
$\|\Delta u_j\|\ge b|a_j|/\sqrt2$ by projection on $v$.
Writing $J=a_j^2+\|u_j\|^2$, we obtain
\[
         J'=J+4a_j\Delta a_j+(\Delta a_j)^2+\|\Delta u_j\|^2
               \ge (1+\min(c^2/4,b^2/2))J .
\]
On every other step $J'\ge(1-B\tau)^2J\ge J/4$
by the operator norm of the simultaneous update minus
the identity. Since $J$ starts positive, multiplication
forces divergence, contradicting boundedness.

## 3. Both rows lock

Now $\tau_U=\tau$ throughout the late tail. The radial
absorption also gives
\[
                x_n\le C+8\sum_{k<n}^{\rm tail}
                                      \sum_i \eta\beta_{ik}F_{ik}.
\]
For $F_{ik}\le2\log(n+2)$ the double sum is at most
$2\log(n+2)\sum\tau_k$. The higher terms contribute
$O(1)$ by the logistic bound. Using (1) first gives
$x_n=O(\log^2(n+2))$. If escape failed we would have
$\min F_i<2\log x$ eventually by the one-state test
since $x\to\infty$. Then $\tau_k\ge c'/x_k^2$
would contradict (1) by summation. Escape follows,
and the [direction](DIRECTION-CONVERGENCE.md) and
[margin rates](POSITIVE-MARGIN-LEVELS.md) apply.

This does not decide how often strict correctness is
eventually achieved or control all recurrent failures
under Gaussian initialization.
