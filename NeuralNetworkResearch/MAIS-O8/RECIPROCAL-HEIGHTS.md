# O8 — a reciprocal height requirement at most of the squared movement

Use the two infinitely reversing survivors of
[the fixed-mask residual estimate](FIXED-MASK-RESIDUAL-TIME.md)
at $L\ge4$, positive diversity and nonzero finite-time
readouts. Reset on a tail with fixed training masks.
Write $I_j$ for the active set of row $j$, $I=I_1\cup I_2$,
$z_{ji}=u_j\cdot x_i$ on $I_j$ and zero elsewhere. Put
\[
 m_i=y_i\sum_j a_j z_{ji},\quad
 \beta_i=\omega_i/(1+e^{m_i}),\quad
 R_j=\sum_{i\in I_j}\beta_i,\quad R=\sum_{i\in I}\beta_i,\quad
 f_j=|a_j|R_j,\quad D_2(T)=\sum_{k<T,j} f_{j,k}^2 .
\]
Write $Z_j=\max_i z_{ji}$ and $W_j=\max_{y_i a_j<0}z_{ji}$.
Here $j$ is the tested row, with partner $l=3-j$.
A fixed surviving mask on a reversing row contains both labels,
since otherwise its readout is monotone. Let $B=2L+1$.

**Theorem.** For any prescribed $0<\epsilon<1$, there are
constants $c,C>0$ and a positive step bound depending only on
the data and $\epsilon$. For every sufficiently small fixed
step and every horizon, except for a set of pairs $(j,k)$
of total weight $\sum f_{j,k}^2\le C_{\rm init}+\epsilon D_2(T)$,
all the following hold at state $k$:
\[
 \begin{split}
 |a_l| &\le C\sqrt{\eta R_j}\,|a_j|,\qquad W_j\ge c |a_j|,\\
 Z_l &\ge \frac{c}{\eta R_j}\left(
              W_j+\frac{\log(1/(\eta R_j))}{|a_j|}\right),       \tag{1}\\
 \{i\in I_j:y_i a_j<0\}&\subseteq I_l .
 \end{split}
\]
In particular $Z_l\ge c'\sqrt{\log(1/(\eta R_j))}/(\eta R_j)$
after changing constants. The exceptional set is measured by
the actual residual square $f_j^2$, comparable to the squared
hidden step divided by $\eta^2$ up to data constants.
The constant $C_{\rm init}$ can depend on the trajectory
and step, independently of the horizon.

Consequently, for fixed $K$, at sufficiently small step
the pair converges to a finite balanced zero-readout endpoint
if on a tail each tested row either has an exclusive wrong
input or satisfies $Z_l\le K W_j$. The latter comparison
need only hold where the other conditions of (1) allow a
contribution. More generally a fixed positive fraction of
$D_2$ violating (1) on an unbounded sequence of horizons
suffices, with $\epsilon$ chosen smaller than that fraction.

## 1. Every remaining part of a sign run

For a single row start at any state $a_0\ne0$ and stop
at its next reversal, state $n$. Let $s=\operatorname{sgn}(a_0)$.
Only $a_n$ has the new sign. The following finite estimate
allows arbitrary positive residuals $\beta_{i,k}$ of total
at most one per step. Use the simultaneous update
\[
 \Delta a_k=\eta\sum_i y_i\beta_{i,k}z_{i,k},\qquad
 \Delta u_k=\eta a_k\sum_{i\in I_{\rm row}}y_i\beta_{i,k} x_i .
\]
Write $A=\max_{k<n}|a_k|$, $W=W_{\rm row,0}$,
$V=\sum_{k<n}\eta |a_k|R_{{\rm row},k}$,
and $D_b=u_b-u_0$. Then
\[
               A+V+\left(\sum_{k<n-1}(\Delta a_k)^2\right)^{1/2}
                                        \le C_B W.             \tag{2}
\]
Here the exit jump is excluded from the square sum.
In fact it suffices that no initially inactive input of
label $s$ opens in the tested steps. Initially inactive
wrong inputs have nonnegative contribution against $u_0$.

For a prefix ending at $b\le n$ the imbalance identity gives
\[
 a_b^2=a_0^2+2u_0\cdot D_b+\|D_b\|^2+
                   \sum_{k<b}((\Delta a_k)^2-\|\Delta u_k\|^2).
\]
Let $Z$ denote the sum of the nonnegative contributions
to $u_0\cdot D_n$, counting each active input separately.
The sum of the negative parts is at most $WV$ by the
sign and opening condition. Also $\|D_b\|\le BV$,
$\|D_n\|\ge V/\sqrt2$ by the projection on
$s(0,-1,1)$, and $\sum\|\Delta u_k\|^2\le B^2\eta A V$.
At the exit $a_n^2\le(\Delta a_{n-1})^2$. Thus
\[
 L_0:=a_0^2+2Z+\sum_{k<n-1}(\Delta a_k)^2,\qquad
 L_0+V^2/2\le 2WV+B^2\eta A V,\qquad
                    A^2\le L_0+B^2V^2.
\]
The last estimate uses only prefixes before the exit.
With $Y^2=L_0+V^2/2$ we have $A\le\sqrt{1+2B^2}\,Y$
and $V\le\sqrt2 Y$. Absorb the step term for small
$\eta$ and divide by $Y>0$. This proves (2) without
a global norm bound or any hypothesis on the length
of the run.

## 2. A residual-time partition

Use the clock $\tau$ with increments $p_k$ of
[the residual-time proof](FIXED-MASK-RESIDUAL-TIME.md#1-exact-change-of-loss-and-clock),
so $R_k\le p_k\le K_1 R_k$ for fixed $K_1$.
Let $N=c_0/\eta$ as in that proof and suppose
$\tau_T\ge N/4$. Partition as in
[its §5](FIXED-MASK-RESIDUAL-TIME.md#5-the-smaller-magnitude)
into consecutive blocks $J$ of steps assigned by
right endpoints, with
\[
       N/8\le P_J=\sum_{k\in J}p_k\le N,\qquad
       |\tau_{k+1}-\tau_{t+1}|\le N/2\quad(k,t\in J).
\]
When $\tau_T<N/4$, $D_2$ is bounded by a trajectory
constant. Indeed $\sum_{k<T} R_k\le N/4$ and
$D_2\le (N/4)\max_{k\le T}\|\theta_k\|^2$ where
$\theta=(a,u)$. Apply the historical estimate
$\max\|\theta_k\|^2\le C_{\rm init}+C\eta^2 D_2$
of §3 there and absorb $O(\eta)D_2$.

Put $\Lambda_{h,J}=\sum_{k\in J}R_{h,k}$ and
\[
 B_J=\sum_h\Lambda_{h,J}\sum_{k\in J} a_{h,k}^2 R_{h,k}
       +\sum_{k,t\in J}p_kp_t\|\theta_k-\theta_t\|^2.
\]
Then
\[
                           \sum_J B_J\le C_{\rm init}+C D_2.   \tag{3}
\]
The first sum is the within-block part of
[the time pair estimate](FIXED-MASK-RESIDUAL-TIME.md#4-positive-row-sums-and-time-pairs).
Use the estimate there with $\tau$-distance at most
$N/2$, before the final conversion to $\sigma$.
For the second sum the same cell integration works
for the **entire** parameter vector. Its total is at most
$\eta^2\int_{-N/2-1}^{N/2+1}X_{|y|}\,dy$ since each
pair of cells has that distance bound on all points.
Use $X_*\le C_{\rm init}+C N D_2$ and $\eta N=c_0$.
On each block Cauchy–Schwarz also gives
\[
       \sum_{k\in J} f_{h,k}\le\sqrt{B_J},\qquad
       \max_{k,t\in J}\|u_{h,k}-u_{h,t}\|\le B\eta\sqrt{B_J} .   \tag{4}
\]

Discard pairs with $R_{j,k}<q\Lambda_{j,J}$ for
a fixed small $q>0$. Their total $f_j^2$ in the block
is at most $q B_J$. Among the remaining pairs
there are at most $2/q$ per block. Discard also those
with $f_{j,k}^2<\delta B_J$, at cost at most
$2\delta B_J/q$. Choose $q$ then $\delta>0$ using (3)
to obtain the exception allowance in the theorem.
Constants below may depend on these fixed choices.

## 3. Observing the other row in the same block

Fix a remaining pair and abbreviate
$A=|a_{j,k}|$, $r=R_{j,k}$, $f=Ar$. On its block
\[
              B_J\le f^2/\delta,\qquad
       \Lambda_{j,J}\le r/q,\quad
       \Lambda_{l,J}\ge P_J/K_1-r/q\ge c_1/\eta              \tag{5}
\]
for small step. Sample a time $t$ in this block with
mass $p_t/P_J$. The following estimates are simultaneous
with probability at least one half for a fixed large $C$:
\[
 \begin{split}
 R_{j,t}&\le C\eta r p_t,\qquad
 \|\theta_t-\theta_k\|\le C\sqrt{\eta r}\,A,\\
                        |a_{l,t}|&\le C\eta f .               \tag{6}
 \end{split}
\]
Indeed the expectation of $R_{j,t}/p_t$ is at most
$C\eta r$ by (5). The expected squared displacement
from $k$ is at most $B_J/(p_k P_J)\le C\eta r A^2$
since $p_k\ge r$. On the first event, for sufficiently
small step $R_{l,t}\ge p_t/(2K_1)$, and thus
\[
 \frac1{P_J}\sum_{t:\,R_{j,t}\le C\eta r p_t}p_t a_{l,t}^2
       \le \frac{2K_1 B_J}{P_J\Lambda_{l,J}}\le C'\eta^2 f^2 .
\]
Choose the first two thresholds and then the third by
Markov's inequality. The use of $1/p_k$ in the second
estimate is important when the selected residual is tiny.
This also proves the first readout comparison of (1) by
the triangle inequality at any such $t$.

At that $t$, row $j$ keeps the sign at $k$ and has magnitude
at least $A/2$. For each of its active inputs,
\[
          m_{i,t}\ge\log(\omega_*/(C\eta r)-1)
                            \ge\tfrac12\log(1/(\eta r))
\]
by $p_t\le1$ and the logistic formula for $\beta_i$.
Hence every wrong label active in $j$ must also be
active in $l$, and the two signs at $t$ are opposite.
For a maximizing wrong input at $k$ we have
$W_j(k)\ge c_2 A$ by (2), and at $t$ the same gate has
height at least $W_j(k)/2$ by (4) and (5).
Consequently
\[
       C\eta f\big(Z_l(k)+C'\eta f\big)
         \ge \tfrac14 A W_j(k)+\tfrac12\log(1/(\eta r)).
\]
Absorb the $O(\eta^2 f^2)$ term by $W_j(k)\ge c_2 A$.
This proves (1). The lower bound independent of $A$
follows from the arithmetic-geometric mean inequality.

## 4. Convergence and the probability question

If a fixed fraction violates the profile, (1) yields
bounded $D_2$ along an unbounded sequence of horizons,
hence finite $D_2$ by monotonicity. Apply
[the finite endpoint implication](RESIDUAL-PERSISTENCE.md#4-what-a-nonconvergent-reversing-pair-would-require).
In the stated $K$ test every sufficiently late row-time
violates (1) for small step, so one can take any fixed
fraction below one if $D_2$ diverges.

A useful sufficient case is that $Z_1,Z_2$ stay within
a prescribed factor of one another and, for each row and
each sign having no exclusive wrong input, the inputs
of its wrong label in $I_j$ span all inputs in $I_j$.
Then $Z_j\le C_L W_j$ for that sign by linearity:
write each input in the span as a linear combination
of a basis of wrong inputs, taking the maximum sum
of absolute coefficients over the finite grid.
Every such gate has positive preactivation on the
fixed mask. This handles arbitrarily large training
heights and does not require any positive lower
bound on the limiting activation Gram spectrum.

By [the null basin theorem](ZERO-DIVERSITY-FINITE-DECISION.md#52-any-finite-limit-with-an-eventual-nonempty-fixed-mask-has-a-null-basin),
at the specified steps the event just proved convergent
has probability zero under the original absolutely
continuous initialization. Use the countable union
over finite mask prefixes and reset times. This is an
exclusion for the two-reversal case, not an evaluation
of the probe probability on changing masks or on
all trajectories.

The comparison can still fail when the partner has
very large activations or the tested row has almost
all its height on the correct label. The step bound
depends on the fixed constants in each assertion.
One cannot send the allowed height ratio to infinity
at a single step.

## 5. Checks

An independent AI review checked the exit-square
cancellation, the block weights, and the simultaneous
choice of a time with (6). Run
`python -B verify_o8_reciprocal_heights.py` for
finite checks. The replay passed 150 exit inequalities,
375 block tests and 157 simultaneous observation tests.
The asymptotic assertions also use
the analytic residual-time and large-readout estimates.
