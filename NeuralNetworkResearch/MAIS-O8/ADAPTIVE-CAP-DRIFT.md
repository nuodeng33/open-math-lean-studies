# O8 — adaptive intervals and a cubic step condition at width two

Use the simultaneous logistic iteration, notation and finite
cap of [the quartic estimate](QUARTIC-READOUT-DRIFT.md).
At each vertex including the last,
$A=\|a\|\le H$, $z_{ji}=[u_j\cdot x_i]_+\le H$, $H\ge1$.
Take width two, $L\ge4$, $0<\varepsilon\le1$. For clarity,
\[
 m_i=y_i\sum_j a_j z_{ji},\quad
 \beta_i=\frac{\omega_i}{1+e^{m_i}},\quad
 R_j=\sum_{i:z_{ji}>0}\beta_i,\quad g_j=\sum_i y_i\beta_i z_{ji},
 \qquad f_j=|a_j|R_j .
\]
Then $\Delta a_j=\eta g_j$ and
$\Delta u_j=\eta a_j\sum_{i:z_{ji}>0} y_i\beta_i x_i$.
Write $B=2L+1$, $Q=\sum_k\|g_k\|^2$,
$d=\sum_j a_j^2 R_j$ at one step and $D=\sum_k d_k$.
Time sums use pre-steps. Constants may depend on the data.

**Theorem.** Without restrictions on negative depths,
mask changes or deaths, there are constants $c,C>0$ with
\[
         \eta H^3\le c\quad\Longrightarrow\quad
             \eta Q\le C H^2,\qquad \eta D\le C H^4 .          \tag{1}
\]
The proof separates the readout change at **fixed**
initial gates from the gate change at the **final**
readout of a time interval. Thus switches inside the
interval are absent from the second term. They enter
the readout equation only through a squared error.
The interval lengths adapt to the actual motion.

## 1. Intervals with a limited total motion budget

Write $l_k=\|g_k\|+\sum_j f_{j,k}\le C_B H$.
Choose a large fixed constant $K$ and an integer power
of two $N$ of order $C_0 H^2$ with $C_0$ large. Both
will be fixed before the step threshold. The following
construction is entirely finite.

Extend the list of $l_k$ by zeros on the right up to
a multiple of $N$. Consider its dyadic intervals starting
with consecutive blocks of length $N$. Call a dyadic
interval heavy if its sum exceeds $KH$. Split a block
if it or either of its two same-size dyadic neighbors
is heavy. Test neighbors on the full grid even if not
visited by the splitting procedure. Missing exterior
neighbors have zero mass. Continue on both children.
Take $K$ large enough that all final bins have at least
a prescribed constant number of steps, since no interval
of size at most $K/C_B$ can be heavy.

Adjacent final bins differ in length by at most a factor
two. Indeed if a bin of size $s$ touches one of size
at least $4s$, its parent of size $2s$ was split, so it
or one neighbor of that size is heavy. Such a witness
lies inside the larger bin or its same-size neighbor.
The larger bin would have split. Also, writing $n_i$ for
a final bin length and $l(i)$ for its sum,
\[
      \sum_{i:n_i<N}\frac{1}{n_i}
            \le \frac{C}{K^2 H^2}\sum_i \frac{l(i)^2}{n_i}.    \tag{2}
\]
To see this, charge each split to one of at most three
possible heavy witnesses of its size. A witness is used
by at most three splits, and the sum of reciprocals of
two child lengths is four times the parent's reciprocal.
Every heavy interval contains a minimal heavy interval,
and the sum of reciprocal sizes up its dyadic ancestor
chain is at most twice its reciprocal size. Minimal heavy
intervals are disjoint and are unions of final bins, since
all their ancestors are heavy. Cauchy–Schwarz bounds their
squared masses divided by length by the sum on the right
of (2) before the coefficient. This proves (2).

Keep the bins entirely inside the real iteration. In
each take a most frequent **joint** mask of the two rows
and cut at its median occurrence. Use intervals
$I=[a,b)$ between successive cuts, including the left
pre-step. There are only finitely many joint masks. As
in the [median construction](RESIDUAL-SCALE-DRIFT.md#2-choosing-the-endpoints-by-a-repeated-mask),
both endpoint masks occur at least $c_B T$ times in $I$,
where $T=b-a$ is comparable to each adjacent bin size.
Here and below $c_B$ may depend on the number of masks.
Increase $K,N$ as needed for rounding. We have
\[
   T\le2N,\qquad \sum_I l_k\le 2 K H,\qquad
   L_j(I)=\sum_{k\in I} f_{j,k},\qquad
      Z=\sum_I\sum_j L_j(I)^2/T .
\]
In the second inequality the sum is over steps of that
one interval. At most $3N$ real pre-steps are uncovered,
including the possible partial final bin. Their total
squared speed and $d$ cost is $O(NH^2)$. Put $Q_I=\sum_{k\in I}\|g_k\|^2$.

Call an interval short if at least one of its two bins
has length less than $N$. Then
\[
      \sum_{I\ {\rm short}} H^2/T
          \le (C_B/K^2)(Q+Z+NH^2).                            \tag{3}
\]
Indeed each bin participates in at most two intervals.
Use (2), splitting each bin at the cuts into parts in
the two adjacent intervals and an uncovered part if
necessary. On covered parts the divisor $n_i$ is
comparable to the corresponding $T$. Bound the sum
of $l_k$ there by $\sqrt{TQ_I}+\sum_j L_j(I)$.
Use Cauchy–Schwarz on the uncovered steps. Padding
zeros contribute nothing. The coefficient here is
independent of $K,C_0$. All other intervals have
$T\ge c_B N$.

## 2. Endpoint gain and readout perturbations

Let $G(a,u)$ be $\log 2$ minus the loss. On a kept
interval write $M_j=\max_{a\le k\le b}|a_{j,k}|$,
$L_j=L_j(I)$ and use $a_k$ for the readout vector,
distinct from the time $a$.
Split the actual gain as
\[
 G(a_b,u_b)-G(a_b,u_a) + G(a_b,u_a)-G(a_a,u_a).               \tag{4}
\]
Any two states in this interval differ by at most
$C\eta K H$ in parameters. Even if readouts and hidden
vectors are taken from different states of the interval,
the margin change from the start is at most $C\eta K H^2$.
This follows by rectifier Lipschitz continuity and the cap.
The same bound holds on interpolating any two such margin
values. Thus all corresponding residuals differ from the
initial $\beta_i^0=\beta_{i,a}$ by a relative factor
$1+O(\eta K H^2)$ since their logs are 1-Lipschitz.
We can make this error arbitrarily small after fixing $K$.

### Hidden part

For one row let $r_k$ be its active mass using $\beta_i^0$
at vertex $k$, and $S=\sum_{k\in I} r_k$. By the median
construction $r_a,r_b\le C_B S/T$. The first term of (4)
equals the sum over rows of
\[
                  a_{j,b}\sum_i y_i\bar\beta_i
                                (z_{ji,b}-z_{ji,a}),          \tag{5}
\]
where $\bar\beta_i$ is the residual integrated on the
straight interpolation of the two endpoint margins of
that term. It has the same relative comparison. This is
an exact finite identity.

Omit zero $M_j$. Say the row is regular on this interval
if the readouts including the endpoint differ by at most
$\epsilon_0 M_j$. For an irregular row
$M_j^2\le\epsilon_0^{-2}\eta^2 T Q_I$. The absolute
value of (5) divided by $\eta$ is at most
$C M_j L_j\le C M_j^2 T$, and $L_j^2/T\le M_j^2 T$.
Both cost $C_{\epsilon_0}\eta^2 T^2 Q_I$.

For a regular row take $s$ its sign and
$w_k=u_{j,k}/(\eta M_j)$. Its increments obey
[the long-path lemma](RESIDUAL-SCALE-DRIFT.md#1-a-long-path-lemma-with-bounded-endpoint-masses)
with weights $\beta_i^0$ and relative error
$O(\epsilon_0+\eta K H^2)$. Also $L_j\asymp M_j S$.
Use the lemma with the fixed endpoint ratio $C_B$,
choosing $\epsilon_0$ and then the step constant
sufficiently small. Since only gates active on at
least one endpoint contribute to (5), replacing
$\bar\beta_i$ by $\beta_i^0$ costs, after division
by $\eta$, at most
\[
        C_B\eta K H^2 M_j^2 S(r_a+r_b)
                          \le C'_B\eta K H^2 M_j^2 S^2/T .
\]
For $S\ge S_0$ the lemma therefore gives gain in
these units at least $c_B L_j^2/T$. If $S<S_0$,
both the possible deficit and that target are at most
$C_B M_j^2 S^2/T$. This is at most $C'_B H^2/T$ on
a short interval, and at most
$(C'_B/N)\sum_{k\in I}a_{j,k}^2R_{j,k}$ otherwise.
The constants in these last charges are independent
of $K,C_0$.

### Readout part

Put $\phi(a')=G(a',u_a)$, with fixed hidden vector.
Its Hessian has norm at most $C H^2$. We need to
price the error $e_k=g_k-\nabla\phi(a_k)$.
For an input $i$ the change in the activation height
of row $j$ from $a$ to $k$ is at most $C\eta L_j$
times the indicator of activity at either of these
two states. The corresponding logit change at fixed
$a_k$ uses the additional multiplier $M_j$.
The relative residual comparison and mean value
theorem therefore give
\[
 \|e_k\|\le C\eta\sum_j(1+H M_j)L_j(r_{j,k}+r_{j,a}),          \tag{6}
\]
where $r_{j,k}$ denotes the preceding frozen mass for
that row. The first term comes from changed heights
in the gradient, the other from changed residuals.
This estimate includes all intervening switches.

For $S_j=\sum_{k\in I}r_{j,k}$ the endpoint condition
implies $\sum_{k\in I}(r_{j,k}+r_{j,a})^2\le C_B S_j$.
Furthermore $S_j\le T\le2N$ and
\[
 M_j S_j\le C L_j+C\eta K H T
\]
since magnitudes move by at most $2\eta KH$ on this
interval. Thus $M_j^2 S_j\le C_K H^2$ when $\eta N\le1$.
By (6)
\[
       \sum_{k\in I}\|e_k\|^2
            \le C_{K,C_0}\eta^2 H^4\sum_j L_j^2
            \le C'_{K,C_0}\eta^2 H^6\sum_j L_j^2/T .          \tag{7}
\]
This last step is where $N=O(H^2)$ is used.
Taylor's inequality on $\phi$ and the update $\eta g_k$
give for the second term of (4), after division by $\eta$,
a lower bound $Q_I/2-C\sum_I\|e_k\|^2$ for small $\eta H^2$.
Here the latter sum is over steps in $I$.

Summing (4) on all intervals and using the direct
$O(\eta H^2)$ per-step bound for the uncovered steps gives
\[
        \frac{G_{\rm end}-G_{\rm start}}{\eta}
          \ge c_4(Q+Z)-C_4(D/N+NH^2).                         \tag{8}
\]
Indeed choose $K$ large enough to absorb (3) first.
After fixing any sufficiently large $C_0$, take
$\eta H^3$ small for (7), all relative comparisons,
and the irregular-row charge $C_{\epsilon_0}\eta^2N^2Q$.
The constants $c_4,C_4$ can be taken independent of
$C_0$.

## 3. A depth cutoff set by the displacement

We show
\[
                    D\le C_5(H^4/\eta+H^2(Q+Z))              \tag{9}
\]
with $C_5$ independent of $C_0$ after the step bound
is adjusted. Two different tests for height are useful.
First take $\gamma=c_6/H$ with fixed small $c_6>0$.
Let $r_j^\gamma$ be the current residual mass on active
gates with $z_{ji}\ge\gamma|a_j|$.
By [the band displacement argument](QUARTIC-READOUT-DRIFT.md#2-using-all-deep-gates)
for $\eta\le\gamma$,
\[
      D\le C\left(\gamma H^2/\eta+
            \sum_{k,j}(a_{j,k}^2r_{j,k}^\gamma+
                                     \gamma|a_{j,k}g_{j,k}|)\right).
                                                                    \tag{10}
\]
Uncovered steps in the sum cost $O(NH^2)$, at most
$O(H^2/\eta)$.

For each covered interval set $b_j=2B^2\eta L_j$.
Write $r_j^*$ for the current residual mass on its
active gates with $z_{ji}\ge b_j$. Such a gate, when
$b_j>0$, is active throughout the interval because
its height varies by at most $B^2\eta L_j$. More precisely
the same bound holds on the signed preactivation.
If $L_j=0$ the hidden vector is constant. Thus always
$r_j^*\le C S_j/T$ by relative residual comparison.
On a regular row $b_j\le\gamma M_j/2$ since
$L_j\le TM_j$ and $\eta N H$ can be made small.
Hence $r_j^\gamma\le r_j^*$ there. Also
\[
   \sum_{\rm covered}\sum_j a_j^2(r_j^*)^2
                           \le C Z+C_{\epsilon_0}\eta^2 N^2 Q .
                                                                    \tag{11}
\]
On a regular interval use $L_j\asymp M_j S_j$.
On an irregular interval use $M_j^2 T\le
C_{\epsilon_0}\eta^2 T^2 Q_I$, which also bounds the
charge of $a_j^2 r_j^\gamma$ on such a row.

### A readout potential valid also at small amplitudes

Use $U=A+A^2$ and $\Phi(a)=\tfrac43 A^3+A^4$.
Convexity gives $\Phi(a+\eta g)-\Phi(a)\ge4\eta U a\cdot g$.
The cubic term handles the new cutoff $\gamma=c_6/H$
when $A$ is small. At each covered pre-step put
$e_*=\sum_j a_j^2(r_j^*)^2$ and $E_*=\sum_j b_j f_j$.
We claim
\[
   \sum_j\big(a_j^2 r_j^*+\gamma|a_jg_j|\big)
       \le C_7 U a\cdot g+C_8 H^2(\|g\|^2+e_*+E_*).          \tag{12}
\]
Call a row marked if a gate counted in $r_j^*$ has
$m_i\le1$. On a marked row $a_j^2\le C e_*$, so
$|a_jg_j|$ costs at most $C(e_*+\|g\|^2)$.
For each unmarked row
\[
      \gamma|a_jg_j|\le \gamma H A r_j^*+\gamma b_j f_j
                          \le U r_j^*+E_* .
\]
Thus it suffices to show
$U a\cdot g\ge U\sum_{\rm unmarked}r_j^*/2
-C H^2(\|g\|^2+e_*+E_*)$. If neither is marked,
$a\cdot g=\sum_i\beta_i m_i$ is at least half the
sum of $r_j^*$ minus $E_*$, since all nonlight
inputs use only gates of heights below $b_j$ or zero.
If both are marked use $U\le2H^2$ directly. If only
$l$ is marked, the other row contributes
$a_jg_j\ge (1-H|a_l|) r_j^*-b_j f_j$ as in the
[quartic calculation](QUARTIC-READOUT-DRIFT.md#1-paying-the-deep-residual-by-a-quartic-potential).
Use
\[
   U H |a_l| r_j^*
            \le (H^2 a_l^2+U^2(r_j^*)^2)/2\le C H^2 e_*
\]
since $U\le2H A$ and $A^2=a_l^2+a_j^2$.
This proves (12).

All covered intervals together form a single consecutive
piece. The sum of $U a\cdot g$ on it is at most $C H^4/\eta$
by telescoping. The important motion-dependent charge is
\[
       \sum_{\rm covered} E_* =2B^2\eta \sum_{I,j}L_j(I)^2
                                   \le 4B^2\eta N Z .
\]
Thus (10)–(12) give (9) for sufficiently small $\eta N$
and $\eta N H$, with $\epsilon_0,c_6$ fixed. The empty
covered piece needs just the uncovered-step bound.

## 4. Conclusion and probability

Take $C_0$ large enough to absorb the $Q+Z$ coefficient
from (9) in (8), using $N\ge C_0 H^2$ and
$N<2C_0 H^2$. Then decrease the step threshold to
fulfil all preceding smallness conditions. By the cap
the total gain is at most $C H^2$. Hence (8) gives
$Q+Z\le C H^2/\eta$, and (9) proves (1).
On a capped tail the positive lower residual bound
for surviving rows and [finite endpoint argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
give convergence to finite balanced zero-readout endpoints.

Use [the capped stopping result](POLYNOMIAL-CAP-DRIFT.md#5-width-two-and-growing-initial-caps)
with initial cap $D_0=d_0\eta^{-1/3}$ on $A$ and the
rectified training heights, $d_0>0$ sufficiently small.
The stopped cap is $H=6K_0(D_0+1)$ with fixed $K_0$.
Each imbalance increases by at most
$B^2\eta^2D\le C\eta H^4=o(H^2)$ as the step goes to
zero, uniformly on all stopped prefixes. In the
projection comparison, with $M=3(D_0+1)$, the increase
in hidden squared norm is now at most $4M^2+o(M^2)$,
so the bound by $K_0 M$ still holds for the same
$K_0=8 C_{\rm proj}$. The step-scaled limiting Gram
norm on the convergent alternative is at most
$\eta H^2/2=O(\eta^{1/3})$. Thus the same escape
and endpoint tests apply.

In particular for
$(L,\varepsilon)\in\{4\}\times(0,28/55)\cup
\{5\}\times(0,110/239)\cup\{6\}\times(0,16/37)$,
the [Gaussian bracket around the positive stopping sum](POLYNOMIAL-CAP-DRIFT.md#6-selection-under-the-original-gaussian-law)
at sufficiently small fixed step now has upper error
\[
          (1+2L^2)\exp\!\left(-\frac{d_0^2}{2B^2\sigma^2}
                                                 \eta^{-2/3}\right).
\]
The proof does not supply a numerical step bound or
give zero error at any fixed step. In particular this
leaves the full Gaussian support open.

## 5. Verification

A separate AI review checked the dyadic overlap, readout
error, depth and potential estimates. Run
`python -B verify_o8_adaptive_cap.py` for finite checks.
The replay tested 1,519 terminal bins, including 1,062
short intervals between cuts. On actual logistic updates
it checked 350 endpoint decompositions and 162,176
gate bounds including 1,215 deviations from the initial
mask bit. These tests do not establish the limiting
probability or the uniform constants.
