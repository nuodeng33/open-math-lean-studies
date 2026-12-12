# O8 — two different events are needed for repeated cancellation

Take the notation and hypotheses of
[the cancellation estimate](CANCELED-WRONG-GATES.md), with two
survivors and no finite-time readout zeros. We study a segment
with $\|a\|\le H$ including the endpoints, for fixed $H\ge1$.
Here $L\ge4$, $0<\varepsilon\le1$, $B=2L+1$ and
$\ell=\omega_*/(1+e)$. In this note $U_{ji}=u_j\cdot x_i$
is signed and $z_{ji}=[U_{ji}]_+$. On row $j$ call an input
correct if $y_i a_j>0$, wrong otherwise. Put
\[
 R_j=\sum_{z_{ji}>0}\beta_i,\quad d_{2,j}=a_j^2 R_j^2,\quad
 d_2=d_{2,1}+d_{2,2},\quad q=\|g\|^2,\quad
 I=\sum_j\|u_j\|^2-\|a\|^2.
\]
As usual $g_j=\sum_i y_i\beta_i z_{ji}$,
$h_j=\sum_{z_{ji}>0} y_i\beta_i x_i$ and
$\Delta a_j=\eta g_j,\ \Delta u_j=\eta a_j h_j$.

**Theorem.** Fix $K\ge1$. One can take $\gamma>0$ arbitrarily
small, then $t>0$ arbitrarily small, and an integer $T$ depending
only on these cutoffs, $H,K$ and the data, as follows. At
sufficiently small positive step mark two types of pre-step.

* **Cancellation.** For some row $j$ with partner $l$,
  $|a_j|>K|a_l|$, $R_j<t$, some wrong gate on $j$ has
  $U_{ji}\ge 2\gamma |a_j|$, and row $l$ activates some input
  correct for $j$ with margin at most one.
* **Switch.** For some row $j$, $R_j<t$, at least one correct
  input is active on $j$, and some wrong input $k$ satisfies
  \[
          |U_{jk}|\le\gamma |a_j|,\qquad
          \beta_k\ge c_0 R_j,\qquad
          c_0=1/(64 B^2 L^2).                                 \tag{1}
  \]
  Its activation bit on $j$ must change on one of the next
  $2T+1$ steps, including the step at the marked state.
  The label comparison in (1) uses the marked state's sign.

At a switch mark **either** every wrong gate of this row is
below $2\gamma |a_j|$, **or** the partner's signed gate is
strictly below $-1/H$ on **every** correct input inactive
on $j$. In particular the two types are disjoint. List the
marked times in chronological order, ignoring unmarked times.
Let $N_n$ count changes of type between consecutive entries
in this list on $[0,n)$. Then for constants $c,C>0$ independent
of initialization and duration,
\[
            I_n+c\eta^2\sum_{k<n}(q_k+d_{2,k})
                   \le I_0+C\eta(1+N_n).                      \tag{2}
\]
Marks can be tested on the full trajectory or restricted to
switches inside the given segment.

Thus bounded readouts and only finitely many changes of type
imply convergence to a finite balanced zero-readout endpoint,
also when the cancellation charge itself is not assumed
summable. For every bounded-readout path failing convergence
at these steps there must be infinitely many alternations.
At first passage to an activation of height $Z$ the right
side of (2) must be at least $Z^2/B^2-H^2$. This leaves open
the cost of infinitely many alternations. The bounds on the
step depend on the chosen cutoffs.

## 1. A crossing of two segments in the training grid

Fix one row $j$. Write $s=\operatorname{sgn}(a_j)$,
$A=|a_j|$, $A_l=|a_l|$, and suppose $R_j<t<\ell/4$.
Every active margin on $j$ exceeds
$\log(\omega_*/t-1)$, which can be made arbitrarily large.
Let $m$ be the smallest of those margins. Suppose a correct
input is active and a wrong gate is at least $2\gamma A$.
The partner has opposite sign because this wrong input has
positive margin. Take $\gamma H^2<1/4$. Define the affine form
\[
                       W=A U_j-A_l U_l
\]
using the signed preactivations. At every active correct point
$W\ge m$ and at every active wrong point $W\le-m$.
These follow even if the partner's gate is negative, since
at a wrong point the partner must be on.

Write $u_j=(b,r,v)$ and use the following nearest-diagonal
points in $(p,c)$ coordinates, the first of each pair having
positive label:
\[
 (P_+,P_-)=
 \begin{cases}
 ((L-1,L),(L,L-1)),& r+v\ge0,\\
 ((0,1),(2,1)),& r+v<0.
 \end{cases}
\]
Both are active. In the top case if $r,v\ge0$ they maximize
the gates in their respective classes. If $r<0$ then $v>0$,
the negative maximum is at $P_-$ and $P_+$ has even larger
gate. For $v<0$ the argument is reversed. In the bottom case,
when $r,v\le0$ both are again maxima. If $r>0$, the positive
maximum is at $P_+$ and $P_-$ is larger. For $v>0$ the
negative maximum is at $P_-$ and $P_+$ is larger. These
maximizations use $p\le c-1$ or $c\le p-1$ on each class
and the sign of $r+v$ along a diagonal.

Call the correct member $P$ and the wrong member $N$. Then
$U_j(N)\ge 2\gamma A$. Indeed $U_j(P)\ge m/A>2\gamma A$.
If $U_j(N)$ were smaller than $2\gamma A$, the same cases
above show that $N$ maximizes the wrong gates, a contradiction.

Suppose $k$ is wrong with $|U_j(k)|\le\gamma A$ and $x$ is
a correct point with $U_j(x)\le0$ and $U_l(x)\ge-1/H$.
Then $k\ne N$, $x\ne P$ and $W(x)\le1$. We show that the
segments $[P,k]$ and $[N,x]$ meet. For the first planar
coordinate use $2L-1-p-c$ in the top case and $c-1$ in the
bottom case. For the second use $s(c-p)$ in both cases.
These are invertible affine coordinates. Thus
\[
   P=(0,1),\quad N=(0,-1),\quad
          k=(u,-d),\quad x=(v',d'),\qquad
   u,v'\ge0,\quad d,d'\ge1.
\]
When $u,v'>0$, the two lines intersect at first coordinate
$2/((1+d)/u+(1+d')/v')$, strictly between zero and the
smaller of $u,v'$. If $u=0$ the first segment contains $N$,
and if $v'=0$ the second contains $P$. At an intersection
write
\[
   \lambda P+(1-\lambda)k=\mu N+(1-\mu)x,\qquad
   \lambda(1+d)+\mu(1+d')=d+d' .
\]
Here $0\le\lambda,\mu\le1$ and $\lambda+\mu\ge1$.
We have $\lambda>0$ since otherwise $k=N$ by the second
coordinate and $d\ge1$. If $\lambda=1$ then
$W(P)\le1$, impossible. Otherwise
\[
       W(k)\le-\frac{\lambda+\mu}{1-\lambda}m+
                                  \frac{1-\mu}{1-\lambda}.
\]
The coefficient of $m$ in absolute value is strictly above
one. There are finitely many choices of points, and we fix
one intersection per configuration. For all sufficiently
large $m$ this forces $U_l(k)>0$ and
\[
 m_k=-A[U_j(k)]_+ + A_l U_l(k)\ \ge\ -W(k)-\gamma H^2
                                      \ge(1+c_L)m
\]
with a fixed $c_L>0$. Since $R_j\ge\omega_* e^{-m}/2$,
$\beta_k<c_0 R_j$ for sufficiently small $t$.
This proves the claimed alternative at a switch mark.

At a cancellation mark the specified partner input is
correct for $j$ and inactive on it, with strictly positive
gate on the partner. Thus a switch mark on $j$ is impossible.
The partner cannot have a switch mark either, since its
residual is at least $\ell$.

## 2. An interval without cancellation marks

We record the slight strengthening needed in
[the bounded-readout cancellation proof](CANCELED-WRONG-GATES.md).
Fix $H,K$ and choose the thresholds $\Gamma,\delta$ there
as in its (6) and §4, *before* taking the quiet threshold.
Use $\gamma<\delta\ell/8$ as well as $\gamma H^2<1/4$.
Choose $t$ satisfying §1 here and take it as $\tau$ in that
proof. On a segment without cancellation marks,
\[
          I_n+c\eta^2\sum(q+d_2)\le I_0+C\eta .                \tag{3}
\]
Indeed the preliminary charge $X^0$ there requires a wrong
gate of height at least $\delta\ell |a_j|$ at margin above
one, so the partner is of opposite sign. Its second
witness $i'$ satisfies $m_{i'}<0$ and
$|a_l|z_{li'}>\delta\sum_j a_j^2 R_j$. This witness is
correct for the larger row. If it were wrong for that row,
the latter would be active at $i'$ and, being nondeep,
would have
\[
        |a_j|z_{ji'}<\delta\ell a_j^2
                          \le\delta\sum_j a_j^2 R_j .
\]
Thus the partner would give a strictly positive total
margin there.

In the [transfer to a quiet state](CANCELED-WRONG-GATES.md#3-recovering-the-hidden-gain-without-an-activation-cap)
the signs on $j$ agree. The wrong gate there still has
height at least $\delta\ell M/4$, with $M$ the maximum
pre-step magnitude on $j$ in that block, since it was at
least $\delta\ell M/2$ and varies by at most
$2B^2\eta T' M$ for the fixed block-size parameter $T'$
of that proof. The partner input stays active at margin
at most one. Thus both direct and transferred charges
would produce a cancellation mark here. All remaining
estimates there are unchanged, and $d_2\le\sum a_j^2 R_j$
gives (3).

## 3. An interval without switch marks

Fix $\gamma,t$ as above. We prove (3) also on intervals
without switch marks. Use
\[
       W_{j,k}=a_{j,k}\sum_i y_i\beta_{i,k}
                                 (z_{ji,k+1}-z_{ji,k})
\]
for the gain from a single row at the old weights.
Let $S_{j,k}$ be the set of wrong inputs whose activation
bits on this row change in that step. Convexity of the
rectifier on correct inputs and the step formula give
\[
 \frac{W_{j,k}}{\eta}\ge
       \frac12 d_{2,j,k}-B^2 a_{j,k}^2 R_{j,k}
                              \sum_{i\in S_{j,k}}\beta_{i,k}.   \tag{4}
\]
Indeed the linear term is $a_j^2\|h_j\|^2$, bounded below
by the separator, and each rectification error is at most
$B^2\eta |a_j| R_j$ in absolute gate units. Also
$|W_{j,k}|\le B^2\eta a_{j,k}^2R_{j,k}$.

Call a row-step **paid** if at least one correct input
is active or no activation bit changes in the step.
Write $D_p$ for the sum of $d_{2,j,k}$ on paid row-steps,
$D_2=\sum d_2$, $Q=\sum q$. At a step with only wrong
inputs active, every signed gate decreases by positivity
of pairwise input products. In particular $W_{j,k}\ge0$
and the only possible switches are deactivations. With
no switch we have $W_{j,k}/\eta\ge d_{2,j,k}/2$.

### 3.1. Gain on paid steps

There are $c_1>0$ and a fixed integer $T\ge L^2+2$ such
that for every $\xi>0$, for sufficiently small steps,
\[
                 \eta^{-1}\sum W_{j,k}
                               \ge c_1 D_p-\xi Q-C_\xi .       \tag{5}
\]
Time resets to the start of the segment. Use the separate
row partitions of
[the cap-free hidden estimate](CANCELED-WRONG-GATES.md#3-recovering-the-hidden-gain-without-an-activation-cap)
at threshold $t$ with $T=\lceil C_1 t^{-7}\rceil$ for
a sufficiently large fixed $C_1$. Test quietness $R_j<t$
only at pre-step vertices, treating the final endpoint as
nonquiet. Successive quiet vertices at distance at most $T$
give a short block. Longer intervals divide into blocks
of lengths from $T$ to $2T$, with only a possible initial
quiet pre-step. Use the same long blocks on the initial
and final portions when long enough, setting aside at most
$2T$ steps in total per row. These cost at most $C T H^2$
including the desired gains.

For clarity, on a block with largest pre-step magnitude $M$
in this row, the absolute scaled cost including desired
gains is at most $C T M^2$. Discard blocks whose sum of
joint $q$ exceeds a fixed large threshold, charging at most
$\xi Q/2$ in total by $M\le H$. Also discard blocks with
pre-step readout variation in this row above
$\epsilon t^2 M$ in diameter. These cost at most
$C\eta^2 T^2\epsilon^{-2}t^{-4} Q$ by Cauchy–Schwarz.
Here $\epsilon$ is fixed sufficiently small, then the step
is made small depending also on $\xi$. On every remaining
block signs on the row agree, magnitudes are at least
$M/2$, and residuals differ by $o(1)$ uniformly at all
pre-step times by
[(8) of the same estimate](CANCELED-WRONG-GATES.md#3-recovering-the-hidden-gain-without-an-activation-cap).
In particular take the variation below both $\epsilon t^2$
and $c_0 t$. No absolute activation bound is needed.

On long blocks the scaled gain is at least $c t^2 T M^2$.
Indeed omit the possible first quiet step at cost $B^2M^2$,
freeze residuals at the next pre-step (the first pre-step
if none omitted), and normalize hidden displacements by
$\eta M$. The signed separator projection is at least
$t/(2\sqrt2)$ and at least $1/(\sqrt2 B)$ times the step
norm, and errors from the frozen gradient are at most
$C\epsilon t^2$. The
[rank-three length estimate](GROWING-GAUSSIAN-BALLS.md#1-a-length-estimate-with-rank-in-place-of-gate-count)
with $d=t/4$ gives normalized frozen gain at least
$c t^2(T-1)-C t^{-5}$. The actual gain in these units
differs by at most $C\epsilon t^2 T$, by the gate increment
bound and the variation of $a_j\beta_i/M$. Choose $\epsilon$
small, then $C_1$ large. This establishes the claim with
slack after the omitted step.

On a short block let $s$ be its first, quiet pre-step.
If there is a correct active input at any pre-step of the
block, there was one at $s$, since only-wrong activity
persists with a fixed readout sign. For a pre-step $k$
with a correct active input, take any $i\in S_{j,k}$.
If $R_{j,k}<t$, then $\beta_{i,k}<c_0 R_{j,k}$ by absence
of a switch mark and $|U_{ji,k}|\le B^2\eta|a_{j,k}|$.
Otherwise at $s$ the same input was wrong with
$|U_{ji,s}|\le 2B^2\eta T M\le\gamma |a_{j,s}|$, using the
gate crossing and the fixed duration. Thus
$\beta_{i,s}<c_0 R_{j,s}$, so
$\beta_{i,k}\le 2c_0 t\le 2c_0 R_{j,k}$.
Inequality (4) gives at least $d_{2,j,k}/4$ on either
type of step. The only-wrong steps already obey the needed
bounds. This proves (5), with $c_1$ independent of $\xi$.

### 3.2. Recovering the cost of only-wrong deactivations

We show, for any $\alpha>0$ and sufficiently small step,
\[
                       D_2\le C D_p+\alpha Q+C .              \tag{6}
\]
Set $N=L^2+1$. For an unpaid step $k\ge N$ of row $j$,
write $M=|a_{j,k}|$, $r=R_{j,k}$,
$E=\sum_{k-N\le i\le k}(q_i+d_{2,i})$. We can discard
the case $E>C_* M^2 r^2$ at total cost at most
$2(N+1)(Q+D_2)/C_*$ by counting windows. Choose $C_*$
large enough to absorb $D_2/2$ and give the desired
coefficient after absorption. The initial $N$ steps cost
at most $NH^2$.

Suppose then $E\le C_* M^2 r^2$. Throughout the window
the readouts differ by $O(\eta M r)$ by Cauchy–Schwarz,
so row $j$ keeps its sign and magnitude at least $M/2$.
The joint hidden displacement between any two states there
is $O(\eta M r)$ by $\|\Delta u\|\le B\eta\sqrt{d_2}$.
The constants here can depend on $N,C_*,H$.

Take an input $i$ active on $j$ at $k$ with
$\beta_{i,k}\ge r/L^2$. For every earlier state $s$ in
the window one has $\beta_{i,s}\ge r/(2L^2)$. To see
this, write $f$ for the logits, $m_i=y_i f_i$, and
$\Delta_{s,k}$ for the terminal minus starting difference.
All summands in
\[
 \sum_h(\beta_{h,s}-\beta_{h,k})\Delta_{s,k}m_h
              \le \|a_k-a_s\|(\|g_k\|+\|g_s\|)
                       +C H\|u_k-u_s\|\le C'\eta r             \tag{7}
\]
are nonnegative. The first inequality follows by separating
the two cross terms as in the residual estimate in §3.1,
using gate Lipschitz continuity on the hidden differences.
The scalar logistic derivative has magnitude at most the
residual itself, so the $i$ summand bounds
$|\Delta_{s,k}\beta_i|^2/\max(\beta_{i,s},\beta_{i,k})$
from below. If $\beta_{i,s}<\beta_{i,k}/2$ this would
exceed $r/(4L^2)$, impossible at small step. The relative
form here matters when $r$ tends to zero.

If some earlier pre-step $s$ in the window has a correct
active input, it is paid. If $i$ is active there, then
$R_{j,s}\ge r/(2L^2)$. If it is inactive, it turns on by
time $k$ and $|U_{ji,s}|\le C\eta M r\le\gamma|a_{j,s}|$.
Since $i$ was wrong on the whole window, the absence of
a switch mark implies either $R_{j,s}\ge t$ or
$\beta_{i,s}<c_0 R_{j,s}$. Thus in all cases
$R_{j,s}\ge c' r$ with $c'>0$ fixed. Its paid cost controls
$M^2r^2$ up to a constant.

Otherwise the previous $N$ pre-steps had only wrong inputs
active and all gates decreased. Some one of them had no
switch since there are just $L^2$ gates. It is paid and $i$
was active there, so its cost works again. Each such paid
step is used at most $N$ times per row. This proves (6).

### 3.3. A bounded potential

In the [envelope inequality](CANCELED-WRONG-GATES.md#4-combining-the-estimates)
one can use $d_2$ throughout the one-step error terms,
since $\|\Delta u\|\le B\eta\sqrt{d_2}$.
Explicitly with $G$ the improvement over loss $\log2$,
$P=\max_{\|b\|\le H}(G(b,u)-\lambda\|b-a\|^2/2)$,
and any fixed $J\ge1$, choose $\lambda$ large then $\eta$
small to give
\[
 \frac{(I-J\eta P)-(I'-J\eta P')}{\eta^2}
                \ge \tfrac34 q-C_2 d_2+
                           J\eta^{-1}\sum_j W_j .
\]
Here $C_2$ depends only on the data and
$-\lambda H^2/2\le P\le\log2$. First choose $\alpha$
in (6) with $\alpha(C_2+1)\le1/8$. Next take $J$ large
enough for $J c_1 D_p$ in (5) to pay the $C D_p$ term
in (6) multiplied by $C_2+1$. Choose $\xi$ with
$J\xi\le1/8$. With these constants fixed take the step
small enough for all the estimates. Summation gives (3).

## 4. Alternations

Cut just before each change of type in the list of marked
times. Every resulting segment omits at least one type.
If switches are restricted to the original horizon,
absence of a switch mark on a piece also gives absence
when testing only switches inside that piece. Apply (3)
on each segment and sum to get (2). If the number of
alternations stays bounded then $I\ge-H^2$ gives finite
$\sum(q+d_2)$ and (2) bounds the hidden vectors above.
Each surviving $R_j$ is now bounded away from zero on
that trajectory. The readouts are square summable, and
[the cluster-point argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
gives the claimed convergence.

This argument uses actual switches of a gate close to zero
and a crossing property of this particular grid. It does
not establish that the two events can alternate forever
or that their alternations are bounded. Run
`python -B verify_o8_cancellation_switches.py` for finite
geometric and simultaneous-update tests. These checks do
not verify the long-time conclusions by execution.
