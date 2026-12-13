# O8 — both signs and the probe from eventual strict accuracy

Take positive diversity and $L\ge4$. Use the original
simultaneous updates with a sufficiently small fixed
positive step and exclude finite readout zeros (a null
event). Write $x_k=\|\Theta_k\|^2$, $X_*=(1,h,0)$,
$h=\lceil L/2\rceil$.

**Theorem.** At width three, if all training inputs are
strictly correctly classified from some time on, then
\[
     x_k=\Theta(\log k),\qquad f_k(X_*)=-\Theta(\log k).
                                                               \tag{1}
\]
There are unbounded, eventually sign-constant rows of
**both** signs. The same conclusions hold at any finite
width if, after deaths and all lock entries, at most two
live rows have never locked. Here locking uses the
[cone with constant $2B$](SQUARED-RESIDUAL-ESCAPE.md#1-rows-that-never-lock).
The step bound depends on the fixed data and width.
No lower bound on the positive margins or loss decay
is required.

In particular, if $E$ is the event of eventual strict
training accuracy at width three, then for every
Gaussian scale $\sigma>0$,
\[
          \Pr(E\ \text{and}\ f_k(X_*)>0)\longrightarrow 0.
\]
This follows by dominated convergence even if the loss
does not tend to zero on all of $E$. The previous
[exceptional margin split](WIDTH-THREE-MARGIN-SPLIT.md)
concerns the training behavior. It no longer leaves an
undecided probe on $E$.

## 1. Separating the size scales

Use §§1–3 of the margin estimate with $p=1/2$. Denote
the locked live set by $U$ and the sum of $w_i=\eta\beta_i$
over inputs touching it by $e$. For width three a locked
live row must exist, leaving at most two other live rows.
At any width with the stated count, if $U$ is empty the
two-row estimate with no external inputs gives the same
contradiction as in §1 there. The proofs of §§2–3 then
apply without change at fixed width, taking the step bound
sufficiently small for the finite number of locked rows.
Thus
\[
 x_k=\Theta(\log k),\qquad x_{{\rm rest},k}=O(\sqrt{\log k}),
 \qquad \sum_{l\le k}^{\rm tail} e_l=O(1+\log\log k).         \tag{2}
\]
The rest includes inactive rows. These estimates use strict
correctness even if escape occurs.

In particular there is an unbounded locked row. Let $V$
be precisely the unbounded rows of $U$. Moving $U\setminus V$
to the rest adds only a bounded amount to the rest norm
squared. At each sufficiently late $k$, the maximum
$t_j=\operatorname{sgn}(a_j)v\cdot u_j$ on $V$ is at
least $c\sqrt{\log k}$ by the cone bounds, where
$v=(0,-1,1)$. The other rows together contribute
$O(\sqrt{\log k})$ to each logit. Thus if all of $V$
had the same sign, [the coverage and corner argument](SUBLINEAR-OFFSET-COVER.md)
would apply. It forces polynomial growth of a row with
opposite readout, contradicting (2). This proves the
two-sign assertion.

## 2. Quantitative size of the negative rows

For $V_-=\{j\in V:a_j<0\}$ put
\[
                       T_k=\sum_{j\in V_-}|a_j|t_j .
\]
Every such row eventually keeps $(L,1)$ active by
[the permanent test](FINITE-ACTIVITY-TESTS.md#1-a-finite-test-for-one-live-unit-amid-arbitrary-other-units).
On these unbounded fixed-sign rows we can use the
original tighter cone as well by its eventual-entry
proof for sufficiently small step. In particular
$T_k\asymp\sum_{j\in V_-}t_j^2$ and the latter sum is
nondecreasing. For $k/2\le l\le k$ the negative-label
margin at $(L,1)$ is at most
\[
                           C T_k+C'\sqrt{\log k}.
\]
Indeed positive rows can only decrease this margin, and
we bound the remaining logits by (2). That input is
covered. Its step mass is at least
$c_0\exp(-C T_k-C'\sqrt{\log k})$ throughout the
interval, by strict correctness. Comparing its sum with
(2) yields $T_k=\Omega(\log k)$, and the reverse bound
follows from (2).

The [tilted comparison](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md#2-scaled-comparison-fixes-the-missing-l4-case)
at $z=(1,h,1)$ gives more directly a strict deficit.
Write $\lambda=1+1/h$. For a positive row of $V$ its
output at $z$ is at least $\lambda$ times that at $X_*$.
For a negative row the hidden height at $X_*$ is at least
$t_j/8$ by [the depth lemma](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md#3-negative-unbounded-units-have-a-uniformly-deep-probe),
and its preactivation at $z$ is at most $\lambda$
times that at $X_*$ minus $5\lambda t_j/16$. Even
after rectification this gives an output gain of at
least $\lambda |a_j|t_j/8$ above the scaled probe output.
Consequently
\[
 \lambda\big(f_{V,k}(X_*)+T_k/8\big)\le f_{V,k}(z)
                                      \le O(\sqrt{\log k}),
\]
using strict correctness at $z$ and (2). The remaining
probe output is $O(\sqrt{\log k})$ as well. This proves
(1) since the full probe has magnitude $O(x_k)$.

The proof neither calculates the probability of $E$
nor settles the complementary event where training
errors or ties recur infinitely often.
