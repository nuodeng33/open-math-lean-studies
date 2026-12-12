# O8 — readout contractions in arbitrary dimension and drift at every finite width

Use the simultaneous iteration with any fixed finite
width $m$, $L\ge4$ and $0<\varepsilon\le1$. On a finite
segment including both endpoints assume
$A=\|a\|\le H$ and $z_{ji}=[u_j\cdot x_i]_+\le H$,
where $H\ge1$. Use $G$ for $\log2$ minus training loss,
$g=\nabla_a G$,
\[
   m_i=y_i\sum_j a_j z_{ji},\qquad
   \beta_i=\omega_i/(1+e^{m_i}),\qquad
   R_j=\sum_{i:z_{ji}>0}\beta_i,\quad f_j=|a_j|R_j,\qquad
   D=\sum_{k,j}a_{j,k}^2 R_{j,k}
\]
with sums over pre-steps. There is no bound on negative
depths, switching, sign changes or the lifetime of a row.

**Theorem.** For constants $c,C>0$ depending only on
data and width, the following estimate holds:
\[
              \eta H^4\le c\quad\Longrightarrow\quad
                          \eta D\le C H^6 .                   \tag{1}
\]
In particular, on a trajectory eventually satisfying
the cap, every survivor converges to a balanced finite
zero-readout endpoint under this step condition. This
improves the sufficient sixth power in
[the residual-scale proof](RESIDUAL-SCALE-DRIFT.md).
The [quadratic condition for two rows](QUADRATIC-CAP-DRIFT.md)
is stronger at width two. The different exponents come
from the last work estimate in §3. No separation
assumption on the readout eigenvalues is needed.

## 1. A dimension-dependent length bound with no condition number

Suppose $C_t$ are symmetric positive semidefinite $m$-by-$m$
matrices, $0\le t<T$, and
\[
 (1-\delta_t) C_t\preceq C_{t+1}\preceq (1+\delta_t)C_t,
 \quad \delta_t\ge0,\quad \sum_{t+1<T}\delta_t\le1/32,
                  \qquad \eta\max_t\|C_t\|_{\rm op}\le1 .
\]
Here the inequalities mean comparison of all quadratic
forms. For $x_{t+1}=(I-\eta C_t)x_t$ we claim
\[
              \sum_{t<T}\|x_{t+1}-x_t\|\le K_m\|x_0\|.         \tag{2}
\]
All matrices have the same kernel. On its orthogonal
complement all ordered eigenvalues stay between $0.96$
and $1.04$ times their initial values by the min-max
principle and the product bounds. Order those initial
positive eigenvalues decreasingly and cut whenever
the next one is less than half its predecessor.
Use the resulting consecutive index sets at every
time. Inside a set, the ratio of largest to smallest
is bounded by $2^{m+1}$. Across different sets, even
at consecutive times, any two eigenvalues differ by
at least one third of their maximum. Let $P_{t,j}$
be the spectral projection onto set $j$ at time $t$.

These projections have bounded total variation.
For a unit eigenvector $u$ at time $t$ with positive
eigenvalue $\lambda$ and $w$ at time $t+1$ in a
different set with eigenvalue $\mu$,
\[
 \begin{split}
 |\lambda-\mu|\,|u^\top w|
   &= |u^\top(C_t-C_{t+1})w|\\
   &\le \delta_t\sqrt{(u^\top C_t u)(w^\top C_t w)}
      \le \delta_t\sqrt{\lambda\mu/(1-\delta_t)} .
 \end{split}
\]
The first bound follows by scaling by $C_t^{-1/2}$
on the common support. It implies $|u^\top w|\le C\delta_t$.
The common kernel introduces no mixed terms. Expanding
both cross projections in orthonormal eigenbases gives
$\|P_{t+1,j}-P_{t,j}\|_{\rm op}\le C_m\delta_t$,
using $P-Q=P(I-Q)-(I-P)Q$ for projections.

In a fixed step the motion of component $j$ has norm
at most $\eta\lambda_{\max,j}\|P_{t,j}x_t\|$.
Its norm decreases by at least
$\eta\lambda_{\min,j}\|P_{t,j}x_t\|$, measured in
the same projection. The kernel component does not
move. Thus the total step length is bounded by
$2^{m+1}\sum_j(\|P_{t,j}x_t\|-\|P_{t,j}x_{t+1}\|)$.
Telescope, using $\|x_t\|\le\|x_0\|$ and the total
variation bound. This proves (2), also when every
matrix vanishes. Superposition from a zero start
gives the corresponding sum-of-impulses bound
for arbitrary additive errors as in
[the planar argument](QUADRATIC-CAP-DRIFT.md#1-products-of-near-constant-positive-contractions-in-the-plane).
The constant here depends on dimension only.

## 2. Transfer of the finite gain bound

Use the dyadic intervals and cuts of
[the two-row theorem, §§2–4](QUADRATIC-CAP-DRIFT.md#2-the-bins-and-their-cuts)
with size parameter $N$ any sufficiently large dyadic
integer satisfying
\[
                    \eta H^2\le c_1,\qquad \eta N\le c_1 .    \tag{3}
\]
For each interval $I=[a,b)$ write $T=b-a$ and
\[
 R_I=\sum_I\|g_k\|,\qquad L_j=\sum_I f_{j,k},\quad
 Y_I=R_I+\sum_j L_j,\qquad Z=\sum_I Y_I^2/T .
\]
Here the first two sums run over steps of that interval,
the last over the intervals. We claim
\[
      (G_{\rm end}-G_{\rm start})/\eta
                 \ge c_2 Z-C_2(D/N+NH^2).                    \tag{4}
\]

For clarity the changes to the two-row proof are as
follows. The dyadic motion cutoff is $K H$ and there
are at most $2^{mL^2}$ joint masks. Thus after retaining
the half of each bin with small readout derivative,
the median of a most frequent mask supplies both
endpoint frequency bounds with width-dependent constants.
The interval sum $Y_I$ is at most $2KH$. All gate and
margin comparisons for (5) of that proof use
$C_m(\eta N+\eta K H^2)$ small. The vector norm
in its readout error estimate uses $\|z_{\cdot i}\|
\le\sqrt m H$. The proof of the hidden gain treats
rows separately and uses the same
[long-path lemma](RESIDUAL-SCALE-DRIFT.md#1-a-long-path-lemma-with-bounded-endpoint-masses);
irregular rows cost at most $C_m(\eta T)^2 R_I^2/T$
in total.

For the auxiliary readout path $p_k$ started at $a_a$
with frozen hidden gates, the only dimension-sensitive
linear step is controlling the response to the perturbations.
The matrices in the difference recursion have the form
\[
 C_k=\int_0^1\sum_i\omega_i
    \chi(y_i z_i^\top((1-t)p_k+t a_k))\,z_i z_i^\top\,dt,
 \qquad \chi(x)=e^x/(1+e^x)^2 ,
\]
where $z_i$ is the fixed initial activation vector.
Set $v_k=\sqrt m H(\|p_{k+1}-p_k\|+\|a_{k+1}-a_k\|)$.
Since $\log\chi$ is 1-Lipschitz, the coefficient
ratio on consecutive pre-steps for each $i,t$ is
between $e^{-v_k}$ and $e^{v_k}$. The comparison
survives the sum and integral in quadratic form order.
On every pre-step prefix with auxiliary length at most
$4\eta K H$, $\sum v_k\le 6\sqrt m\,\eta K H^2$ up
to its last pre-step. This is small enough for §1 with
$\delta_k=e^{v_k}-1$. Also $\|C_k\|_{\rm op}\le m H^2$.
The impulse estimate therefore gives
\[
    \sum_I\|g_k-\nabla\phi(p_k)\|\le C_m \sum_I\|g_k-\nabla\phi(a_k)\|
\]
with $\phi$ the gain at the fixed initial gates.
This holds through the first step that would exceed
the auxiliary length bound, so the same bootstrap from
(5) of the two-row proof excludes that step. No lower
eigenvalue or trajectory-dependent constant is needed.

The rest of the readout argument is the concavity and
terminal cut calculation (7) there, followed by the
dyadic charges. Use $R_I^2/T+\sum_j L_j^2/T
\ge Y_I^2/((m+1)T)$. This proves (4). Choose the
terminal error allowance small and $K$ large, then
$c_1$ small depending on those choices. The constants
$c_2,C_2$ are independent of $N$.

## 3. Closing by a truncated readout square

Use [the depth test](QUADRATIC-CAP-DRIFT.md#5-recovering-the-linear-residual-charge)
on each covered interval. Put $b_j=2 B^2\eta L_j$,
$B=2L+1$, and let $r_j^*$ count the residual mass
at active gates of height at least $b_j$. Such gates
are active throughout the interval. Mark a row at
a step if it has such a gate with $m_i\le1$.
The proof of (10)–(11) there is rowwise and gives
\[
     \sum_{\rm covered}\sum_j b_j f_j\le C\eta N Z,\qquad
     \sum_{\rm covered}\sum_{j\ {\rm marked}}
                            (a_j^2+|a_j g_j|)\le C Z .         \tag{5}
\]
Indeed if marked at any step, the row's active mass
is bounded below throughout the interval by a data
constant. Its maximum magnitude $M_j$ satisfies
$T M_j\le C(L_j+\eta T R_I)\le C'Y_I$. This yields
the second estimate even charging the whole interval
for each such row.

For $\gamma=1/2$ the [band estimate](QUARTIC-READOUT-DRIFT.md#2-using-all-deep-gates)
gives, with $r_j^\gamma$ the active mass at heights
at least $\gamma|a_j|$,
\[
 D\le C\left(H^2/\eta+\sum_{k,j}
                         (a_j^2 r_j^\gamma+|a_jg_j|)\right).
\]
It treats the rows separately and permits zero readouts.
At uncovered steps the sum costs $O(NH^2)$.
On regular intervals $r_j^\gamma\le r_j^*$ up to
irrelevant zero multipliers. Irregular rows satisfy
$M_j\le C\eta R_I$, so their total first term costs
$O((\eta N)^2 Z)$. This leaves a bound in terms of
$a_j^2 r_j^*+|a_jg_j|$ on covered intervals.
At a single step let $P=\sum_{i:m_i>1}\beta_i$.
On unmarked rows this last sum costs at most
$C H^2 P+\sum_j b_j f_j$ since every gate counted
by $r_j^*$ is light. On marked rows use (5).

To bound $P$, let $h=1/(4mH)$ and
$W=\sum_{j:|a_j|>h} a_jg_j$. On a light input the
margin from just these rows is at least $3/4$ since all
omitted contributions together cost at most $1/4$.
On inputs with $m_i\le1$ the shallow contributions
cost at most $\sum_j b_j f_j$ after residual weighting.
The other contributing rows are marked and their
negative work in total is bounded by
$\sum_{j\ {\rm marked},\,|a_j|>h} H|a_j|
\le 4m H^2\sum_{j\ {\rm marked}} a_j^2$.
Thus
\[
          3P/4\le W+\sum_j b_j f_j+
                       4m H^2\sum_{j\ {\rm marked}}a_j^2.
\]
The convex function $\sum_j (a_j^2-h^2)_+$ increases
by at least $2\eta W$ including when a coordinate
is exactly at threshold. Telescope over the consecutive
covered piece. By (5) the total light mass there is
bounded by $C H^2(\eta^{-1}+Z)$. We obtain
\[
                           D\le C_3 H^4(\eta^{-1}+Z).         \tag{6}
\]
All constants in (6) are independent of $N$ under (3).

Choose $N$ dyadic of order $C_4 H^4$ for sufficiently
large $C_4$ after the preceding constants. Then
$\eta H^4$ small ensures (3). Substitute (6) in (4)
and absorb the term proportional to $Z$. The total gain
is bounded above by $C H^2$, and $NH^2\le C H^2/\eta$.
Thus $\eta Z\le C H^2$ and (6) proves (1).
As in [the original cap argument](POLYNOMIAL-CAP-DRIFT.md#4-summing-the-simultaneous-steps),
on a capped tail every surviving row has $R_j$ bounded
below by a positive constant at fixed cap. This gives
square summability of the surviving readouts and hence
actual convergence.

This does not assume an initial cap implies a cap on
all future states for a general number of rows.
Convergence to a zero-readout endpoint also leaves a
strict sign question when the limiting probe is zero.

## 4. Finite checks

Run `python -B verify_o8_finite_width_contractions.py`
with mpmath installed. The 60-digit calculations covered
360 updates in dimensions three, four and six, including
12 singular paths and 2,888 cross-direction bounds.
The separate rational work test used 600 states at
widths three, four and eight, including 525 with a
threshold tie. These check the spectral inequalities
and truncated work locally, without asserting any
uniform step threshold from numerical observations.
