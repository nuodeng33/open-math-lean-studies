# O8 — loss tending to zero with at most two unbounded reversing rows

Use the original discrete positive-diversity problem at
any fixed finite width and any fixed positive step. Ignore
the null set of finite-time readout zeros by
[absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md).
Call a row reversing if its readout changes sign infinitely
often. Unbounded refers to its parameters as a whole.

**Theorem.** Suppose training loss tends to zero. If at most
two unbounded rows are reversing, then [escape](FOUR-LOG-ENTRY.md)
occurs and **no** unbounded row is reversing. This is
deterministic off finite readout zeros. In particular
a failure of full directional convergence under loss going
to zero would require at least three unbounded reversing
rows. There is no small-step assumption.

The reason for the two-row restriction is a finite
comparison on steps whose training inputs are invisible
to the locked rows.

## 1. A finite interval estimate

Use one or two rows with readout vector $a$ and hidden
vectors $u_j$. For each step split the nonnegative
coefficients $\eta\beta_i$ into two sets, called ordinary
and external, with total masses at most $\tau$ and $e$
respectively. We use $\tau$ as an upper bound on the sum
of **both** masses as well, and assume $\tau\le1$.
Write
\[
    \Delta a_j=\sum_i \eta\beta_i y_i [u_j\cdot x_i]_+,
    \qquad
    \Delta u_j=a_j\sum_{i:u_j\cdot x_i>0}\eta\beta_i y_i x_i .
\]
The ordinary inputs must satisfy
$y_i\sum_j a_j[u_j\cdot x_i]_+>0$ at that step.
There is no condition on the external inputs or on changes
of the split. Let $r_j$ be the total mass of all coefficients
active on row $j$. Suppose the joint parameter norm of
these rows is at most $H$ on the interval, including the
last vertex, and $\sum e\le1$. We prove
\[
                         \sum_{k,j} r_{j,k} a_{j,k}^2
                                                  \le C H^2 . \tag{1}
\]
The constant depends only on the finite input set.

Put $A=\|a\|$. The ordinary part of $\Delta a$ has
nonnegative dot product with $a$, and the external part
has norm at most $B H e$, $B=2L+1$. Thus
$\sum|\Delta A|\le H+2BH$ by bounding total decreases.
In particular the sum of $p=|\Delta A|+BH e$ over
the interval is $O(H)$.

Start a piece at magnitude $M=A>0$ and include updates
while their total $p$ stays at most $M/100$. Mark the
next update, if present, as a separate boundary step and
restart after it. The sum of the starting $M$ over pieces
is $O(H)$, since each piece except possibly the last
costs at least $M/100$ when its boundary update is counted.
At a boundary pre-step $A\le1.01M$ and $r_j\le1$, so
these updates cost $O(H^2)$ in (1). On any remaining
piece,
\[
   .99M\le A\le 1.01M,\qquad
   BH\sum e\le M/100,\qquad a\cdot a'\ge A(A-M/100).          \tag{2}
\]
It suffices to prove
\[
                        \sum_{k,j}r_{j,k}|a_{j,k}|\le C H     \tag{3}
\]
on this piece. Its contribution to (1) will then be
at most $C M H$.

### Orienting the two coordinates

During any subinterval of fixed sign of $a_j$, the
separator $v=(0,-1,1)$ gives
$\operatorname{sgn}(a_j) v\cdot\Delta u_j\ge |a_j|r_j$.
Thus (3) follows for fixed signs from the bound on the
endpoint norms. For one row (2) keeps its sign unchanged.
For two rows, as soon as the two signs agree and both
magnitudes are at least $M/8$, the signs remain fixed
to the end of the piece. Indeed only inputs of the common
label can be ordinary, their contributions cannot decrease
the signed amplitudes, and the remaining external variation
is at most $M/100$.

Before that first vertex the sign of $a_1-a_2$ is
constant. Indeed if $a_1>a_2$, the negative part of
$a_1$ and the positive part of $a_2$ are each below
$M/8$ by the excluded same-sign case. If the inequality
were reversed at the next such vertex, their dot product
would be at most $2(1.01M)(M/8)$, contradicting (2).
The reverse transition is identical. Equality would
already be in the fixed-sign case. Therefore on the
initial segment we may fix reference signs $(s_1,s_2)$
equal to $(+1,-1)$ in the first ordering and $(-1,+1)$
in the second.

### Excursions against the reference sign

Fix a row $j$. At every pre-step with $s_j a_j<0$
the two signs agree, so the active ordinary inputs all
have label $-s_j$. Let $b_k$ denote their nonnegative
contribution to $-s_j\Delta a_j$ at that step. On such
steps
\[
  (-s_j a'_j)_+-(-s_j a_j)_+\ge b_k-B H e_k .
\]
At other steps the left side is nonnegative. Thus
$\sum b_k\le C M$, including a possible update into
the first fixed-sign vertex. On a consecutive excursion
of these pre-steps put
\[
    P=\max |a_j|,\qquad U=\sum e_k,\qquad b=\sum b_k .
\]
If it ends with a return to the reference sign then
$P\le B H U$, since the ordinary increments only
increase the opposite magnitude until that return.
There is at most one terminal incomplete excursion.
Thus the sum of $P$ over excursions is also $O(M)$.

For one excursion let $d_{ik}=\eta\beta_{i,k}|a_{j,k}|$
on active ordinary inputs and zero elsewhere, and put
$V=\sum d_{ik}$. At a use of $i$, its old height is
at least the sum of preceding uses of $i$ on this excursion
minus $B^2 P U$. Indeed the first use has positive height,
all ordinary movements are nonnegative combinations of
the inputs, and all external displacements combined
cost at most $B P U$ in norm.

With $z_{ik}=[u_{j,k}\cdot x_i]_+$ and at most $L^2$
inputs, this implies
\[
 \begin{aligned}
 V^2/L^2
 &\le\sum_i(\sum_k d_{ik})^2\\
 &\le 2\sum_{ik}d_{ik}z_{ik}+2B^2P U V+\sum_{ik}d_{ik}^2\\
 &\le 2P b+(2B^2U+1)P V .
 \end{aligned}
\]
Here $d_{ik}\le P$ and the cross terms in the squares
use precisely the preceding uses just bounded. Hence
$V\le C(P+\sqrt{P b})$. Summing by Cauchy gives
$\sum V\le C M$. The external part of the variation
sum in (3) on these excursions costs at most
$1.01M\sum e_k$. On the other steps of the initial
segment, $s_j v\cdot\Delta u_j\ge|a_j|r_j$. Telescoping
over that segment costs at most $2\|v\|H$ plus $L$ times
the excursion variation just bounded, since
$|v\cdot x_i|\le L$. Add the fixed-sign suffix. This
proves (3) and then (1).

## 2. Application to the full network

Suppose escape fails and the loss tends to zero. Use
$x=\|\Theta\|^2$, $\mu=\min_i y_i f(x_i)$ and
$\tau=\eta\sum_i\beta_i$ as in the
[squared residual argument](SQUARED-RESIDUAL-ESCAPE.md).
Then $\mu\to\infty$, $\tau\to0$, $x$ eventually increases
to infinity and $\mu<2\log x$ eventually by the entry
test. Split the rows into bounded rows, unbounded rows
with eventually fixed signs $U$, and unbounded reversing
rows $R$.

Every row in $U$ eventually locks in the sense of
[the invariant cone](SQUARED-RESIDUAL-ESCAPE.md#1-rows-that-never-lock).
Indeed on its fixed-sign tail $t=\operatorname{sgn}(a)v\cdot u$
is nondecreasing with $\|\Delta u\|\le B\Delta t$.
If $t$ were bounded, so would be $u$ and hence also $a$
by the lower bound on $I=\|u\|^2-a^2$. Thus $t\to\infty$,
$\|u\|,|a|\le Bt+O(1)$ and
\[
                       \Delta I\le B^2\tau |a|\Delta t .
\]
It follows that $I=o(t^2)$ by summing with arbitrarily
small tail supremum of $\tau$, which gives all cone
conditions. Reset after all such entries. Take as external
the inputs active on any $U$ row, with mass $e=\tau_U$.
Then $\sum_{k<n}^{\rm tail}e_k=O(1+\log x_n)$ as in
[the radial estimate](SQUARED-RESIDUAL-ESCAPE.md#2-the-other-rows-cannot-account-for-the-growth-alone).
Every ordinary input has strictly positive signed output
from $R$ alone, since bounded rows give uniformly bounded
logits and the full margin tends to infinity. This holds
after increasing the reset time. If $R$ is empty the
radial estimate already gives a contradiction.

For one or two rows in $R$, let $D_n$ be the maximum of
one, their reset squared joint norm, and all their individual
imbalances $I_j$ since reset through time $n$. They never
lock, so throughout that interval their squared joint norm
is at most $C_1D_n$ by the never-locked estimate. On any
subinterval $[l,n]$ of vertices with $\sum_{l\le k<n}e_k\le1$
we may use (1) with $H^2=C_1D_n$. The exact imbalance
identity gives
\[
 D_n-D_l\le B^2\sum_{l\le k<n,j\in R}r_{j,k}^2 a_{j,k}^2
       \le C_2\left(\sup_{k\ge l}\tau_k\right) D_n .
\]
All constants here are independent of the starting time.
Thus the log increase of $D$ on each such interval is
arbitrarily small on a sufficiently late tail. Greedily
partition the tail up to $n$ into maximal intervals with
external mass at most one. Once $\tau\le1/2$ all but
the last cost at least $1/2$, so there are at most
$C_3(1+\log x_n)$ intervals. Consequently
$\log D_n=o(\log x_n)$.

The total squared norm of $R$ and the bounded rows is
therefore $O(x_n^{1/2})$ uniformly from reset through
$n$. The same radial estimate for $U$ now gives
$x_{U,n}=o(x_n)$, a contradiction. This proves escape.
After escape $\sum\tau^2<\infty$, so every never-locked
row is bounded by the squared residual argument.

The conclusion includes [directional convergence](DIRECTION-CONVERGENCE.md)
and the negative probe limit on the stated trajectories.
This proof alone does not control arbitrary numbers of
reversing rows, establish loss decay, or evaluate the
unconditional selection probability.
