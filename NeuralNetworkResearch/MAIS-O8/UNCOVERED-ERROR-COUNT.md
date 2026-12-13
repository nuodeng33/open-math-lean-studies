# O8 — recurrent errors outside the permanently active rows

Use positive diversity, any finite width $m$, $L\ge4$
and a sufficiently small fixed positive step. Exclude
finite gate ties and readout zeros as usual. Keep the
[permanent tests](FINITE-ACTIVITY-TESTS.md) running on
all rows. A row is tested once the test first succeeds.
A tested row stays live with the sign at testing.
The set $U_k$ of tested rows increases to a set $U$,
and the set of dead rows also stabilizes in finite time
on every trajectory. Let $R$ be the remaining live rows
that are never tested. At step $k$, count one error
if some input has **strictly negative** margin and is
inactive on every row in $U_k$. Let $J_n$ count these
steps before $n$. Errors on examples touching even one
tested row have no charge in $J_n$. Other rows may
also be active at such errors.

**Theorem.** There are constants $a>0$ and $\eta_0>0$
depending only on the data and width such that for
$0<\eta\le\eta_0$, almost surely on
\[
 U\ne\varnothing,\qquad |R|\le2,\qquad
 \limsup_{n\to\infty}\frac{J_n}{\log\log(n+3)}
                              <\frac{a}{\eta^2},               \tag{1}
\]
the probe verdict eventually equals
\[
           \mathbf1_{\{\text{no negative test ever}\}}\,
           \mathbf1_{\{Z_{\rm dead}>0\}},                     \tag{2}
\]
where $Z_{\rm dead}$ is the final sum of frozen probe
outputs. All training errors may recur. With $|R|\le1$
the restriction on $J_n$ drops out altogether by
[one remaining row](ONE-REMAINING-ROW.md).
For width three a single successful test suffices for
the row count in (1). This criterion uses only the
count of exceptional steps. The same conclusion holds
if $J_n$ is replaced throughout by the smaller quantity
\[
    \sum_{k<n}\ \sum_{\substack{i:F_{ik}<0\\
                        i\ {\rm inactive\ on}\ U_k}}\beta_{ik}.
\]
Indeed the additional external mass in §1 is at most
$\eta$ times this sum. Both versions are asymptotic
criteria.

## 1. Error charges and imbalances

Reset after all deaths, tests and locks. A row of $R$
might enter the basic cone without passing the permanent
test, but in that case it is bounded. Indeed an unbounded
fixed-sign row eventually passes the permanent test.
Write $R_0$ for the rows of $R$ that never enter the
[larger cone](SQUARED-RESIDUAL-ESCAPE.md#1-rows-that-never-lock).
For any that do enter, increase the reset so they have
already done so. In fact we may transfer all such rows
to the locked set $W$, starting $W$ with $U$. This
can only decrease the error count outside the locked
set. All rows in $W$ stay live by the choice of reset.
They obey cone inequalities (use the larger constants
if necessary). Put
\[
 S_k=1+\sum_{j\in W}t_{j,k}^2,\qquad
 t_j=\operatorname{sgn}(a_j)v\cdot u_j,\qquad
 v=(0,-1,1).
\]
Then $S_k$ is nondecreasing. Let $e_k$ be the total
mass of $w_i=\eta\omega_i/(1+\exp F_i)$ on inputs active
on $W$. On each such row $\Delta\log t_j\ge r_j/4$
for $r_j$ its active mass. Thus
\[
                 \sum_{k<n}^{\rm tail}e_k\le C_0+C\log S_n. \tag{3}
\]
Here and below $C_0$ can depend on the reset and
trajectory, $C$ only on the fixed data and width.

For the one or two rows of $R_0$ declare an input
external whenever it touches $W$ **or** has a strict
error. Ignore completely inactive inputs, which do not
affect the iteration. Every other input at use has
strictly positive signed output from $R_0$, by
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
and the nonzero logit polynomial on every mask with an
active row. Total external mass through $n$ is at most
$\sum e_k+\eta J_n$.

Let $D_n$ be the maximum of one, the reset squared joint
norm in $R_0$ and the subsequent individual imbalances
$\|u_j\|^2-a_j^2$ through time $n$. For empty $R_0$
take $D_n=1$. Their historical squared norm is at most
$C D_n$ by the never-locked estimate. On each interval
$[l,n]$ with total external mass at most one, the
[two-row estimate](TWO-REVERSER-ESCAPE.md#1-a-finite-interval-estimate)
yields
\[
 D_n-D_l\le B^2\sum_{l\le k<n,j\in R_0}r_{j,k}^2 a_{j,k}^2
                                               \le C\eta D_n .
\]
No assumption on margins of external inputs enters
this comparison. Greedy intervals cost at least $1/2$
except for the last since $\eta\le1/2$. Summing the
log increments for sufficiently small $\eta$ gives
\[
               \log D_n\le C_0+C\eta\log S_n+C\eta^2 J_n .   \tag{4}
\]
Choose $\eta_0$ and then $a$ small enough that (1) implies
\[
                      D_n\le C_0 S_n^{1/4}(\log(n+3))^{1/4}  \tag{5}
\]
on the tail. The constants used before these choices
are uniform at all sufficiently small steps.

## 2. Why the locked scale must reach logarithmic size

Until horizon $n$ after reset the full squared norm is
at most $C_0+C(S_n+D_n)$ by monotonicity of the two
bounds, without monotonicity of the actual norm.
At every step at least one input has a live tested row.
Hence
\[
  C_0+C\log S_n \ \ge\ \sum_{k<n}^{\rm tail}e_k
                   \ \ge\ c_0 n\exp(-C(S_n+D_n))            \tag{6}
\]
at large horizons for a trajectory-dependent $c_0>0$.
If $S_n=o(\log n)$ on a subsequence, then
$D_n=o(\log n)$ there by (5), contradicting (6).
Therefore $S_n=\Omega(\log n)$ and $D_n=O(\sqrt{S_n})$.
In particular an unbounded locked group $V\subseteq W$
exists. Its squared separator scale is $S_n-O(1)$
and the squared norm of all rows outside $V$ is
$o(S_n)$. We may apply [the smaller-group theorem](SMALLER-REVERSING-GROUPS.md).
In the mixed-sign case the probe tends to minus infinity.
For one common sign all rows outside $V$ are bounded.
In the common negative case the probe again tends to
minus infinity by the tilted barrier. In the common
positive case the [frozen-offset result](LEFTMOST-POSITIVE-RESIDUAL.md#4-the-residual-and-strict-verdict-at-arbitrary-finite-width)
gives exactly positivity of $Z_{\rm dead}$ almost surely.

Every unbounded locked negative row is eventually tested.
Conversely a tested negative row keeps $(L,1)$ active
forever. In the common positive case the negative-label
margin there is bounded above by the bounded complement.
Its mass is bounded below, contradicting the boundedness
of a tested negative row by growth of $t_j$. This rules
out a negative test in that case. It also identifies the
[one remaining row](ONE-REMAINING-ROW.md) verdict with
(2) without the error condition.

## 3. A signed series of finite-time probabilities

Define $b_{-1}=0$. At time $k$ let $b_k=1$ exactly if
there has been no negative test and the sum of the
probe outputs of **already dead** rows is strictly
positive. This needs only finite data through $k$.
A row dies at most once and the first negative test
sets the bit permanently to zero. Thus $b_k$ converges
on every path to (2), called $b_\infty$, and
\[
  p_*=\mathbb E b_\infty
    =\sum_{k\ge0}\left[
       \Pr(b_{k-1}=0,b_k=1)-\Pr(b_{k-1}=1,b_k=0)\right],
       \qquad
    \sum_{k\ge0}\Pr(b_k\ne b_{k-1})\le m+1 .                \tag{7}
\]
The series is absolutely convergent. The summands can
be computed to arbitrary absolute precision for computable
parameters by [the finite horizon argument](FINITE-ACTIVITY-TESTS.md#3-two-sided-probability-bounds).
In particular when the frozen sum vanishes identically
because no dead probe gate is active, the test is false.
Otherwise it is a nonzero polynomial at the current
vertex on each fixed mask, since the frozen parameters
are still present. Absolute convergence alone does not
supply a computable tail rate.

Let $G$ be the union of complete training death, the event
(1), and the event $U\ne\varnothing, |R|\le1$ without
any count restriction. On complete death a tested row
is impossible, so (2) gives the exact frozen verdict.
Write $I_k=\mathbf1_{\{f_k(X_*)>0\}}$. Then
\[
          q_\varepsilon(k)=p_*+
                 \mathbb E[(I_k-b_k)\mathbf1_{G^c}]+o(1).    \tag{8}
\]
Indeed $I_k-b_k$ tends to zero almost surely on $G$.
This yields a bound of $\Pr(G^c)$ on the oscillation
of $q_\varepsilon(k)$ by using convergence of the
$b_k$ term on $G^c$ as well. One can enlarge $G$
by the eventual nonnegative-margin event at width
at most three: the [nonnegative probe theorem](NONNEGATIVE-TRAINING-PROBE.md)
gives both a negative unbounded locked row and hence
a negative test unless complete death occurs.

[The finite replay](verify_o8_error_count.py) tests the
two directions of bit changes, cancellation of dead outputs,
external-mass accounting and the interval count.

The signed expectation in (8) need not vanish by this
argument. In particular an initialization with no
permanent test and recurrent strict errors is not
settled by the series calculation.
