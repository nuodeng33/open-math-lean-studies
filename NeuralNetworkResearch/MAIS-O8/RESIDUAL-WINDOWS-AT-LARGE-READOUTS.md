# O8 — large readouts require long intervals with little active residual

Use the actual simultaneous iteration at positive diversity
and width two, after the last death, keeping the live rows.
Let $B=2L+1$, $0<\eta<1/B^2$ and assume at least one row
survives. Use the [original notation](SECANT-EXPANSION.md),
writing $Z_{ij}=[u_j\cdot x_i]_+$,
$P=\max_{i,j}Z_{ij}$, $a=(a_1,a_2)$, $A=\|a\|$,
$f=Za$, $m_i=y_i f_i$. A missing second row can be
padded by an identically inactive zero row. Let $I$ be
the **current** union of active inputs. Use the clock
\[
 R_j=\sum_{Z_{ij}>0}\beta_i,\quad R=\sum_{i\in I}\beta_i,\quad
 \tau=\eta R,\quad \theta_k=\sum_{n<k}\tau_n,\quad
 V=\frac{\sum_j a_j^2 R_j}{A^2 R}
\]
with $V=0$ at $A=0$. Thus $0\le V\le1$. For $T>0$ put
\[
 H_k(T)=\sum_{n\ge k:\ \theta_n<\theta_k+T}\tau_n V_n .
\]

**Theorem.** Suppose along all vertices with $A\to\infty$
one has
\[
 E=\max_i[-m_i]_+ + [\min_{i\in I}m_i]_+=o(A^2).           \tag{1}
\]
If the readout norm is unbounded, then
\[
          \sup_{T>0}\ \liminf_{A_k\to\infty} H_k(T)<\infty . \tag{2}
\]
The liminf is the limit of the infima on $A_k\ge M$
as $M\to\infty$. Thus arbitrarily long intervals in the
residual clock, starting at arbitrarily large readout
norms, must have uniformly bounded cumulative $V$.
In fact the liminf in (2) is **zero at each duration**
by (15) below.
It suffices for bounded readouts that this lower envelope
diverge, however slowly.

In particular bounded training logits imply **bounded
readouts**, without a bound on the training activations
or on the amount of cancellation. Indeed $R_j$ has a
positive lower bound on every live row, so $V$ is
bounded below away from zero when $A>0$. On a large
start the norm remains nonzero on each fixed clock
horizon by §1. More generally (1) permits unbounded
positive margins and a vanishing union residual.
The conclusion goes beyond the
[comparison at bounded $P/A$](LOSS-OSCILLATION-ON-ESCAPE.md#1-a-scaled-zero-output-obstruction).

## 1. Scaling at large starts

Suppose $A$ unbounded. The clock diverges since one
update multiplies the full parameter norm by at most
$1+B\tau$. Write $\lambda_i=\beta_i/R$ on $I$, zero
elsewhere, and $r_i=y_i\lambda_i$. Then
\[
        \sum_i\lambda_i|m_i|\le E+C_L,\qquad
        \Delta a=\tau Z^\top r,\quad
        \Delta u_j=\tau a_j\sum_{i:Z_{ij}>0} r_i x_i .        \tag{3}
\]
The constant may depend on the minimum weight. If the
smallest active margin is nonpositive, $R\ge\omega_*/2$
and the positive contribution is bounded by exponential
decay. Otherwise put $h=\min_{i\in I}m_i$ and use
$R\ge\omega_* e^{-h}/2$ and the same bound on the
excesses $m_i-h$.

Start at norm $S\to\infty$, reset $\theta$ there, and
use
\[
 b=a/S,\quad w=(u-u_0)/S,\quad X=Z/S,\quad
                    \Delta b=\tau X^\top r .
\]
On any fixed clock interval, including one step across
its end, $A/S\ge1-o(1)$. Indeed
\[
    (A')^2-A^2=2\tau\sum_i\lambda_i m_i+\|\Delta a\|^2 .     \tag{4}
\]
Until the first drop below $S/2$, the relative loss per
step is at most $o(1)\tau$ uniformly by (1), which
precludes that drop. When $A/S$ is also bounded we
therefore have $\sum\lambda_i |m_i|/S^2=o(1)$ uniformly.
The negative margins at **any** earlier vertex of such
a window are also uniformly $o(S^2)$.

Assume for contradiction that (2) fails. In the rest
of the argument this means the following. Given any
$M$ there is a **fixed** length $T$ such that every
sufficiently large start has $H_k(T)\ge M$.
The constants to be contradicted will be fixed before
this length is chosen.

## 2. First exclude $P=O(A)$ at divergent starts

Suppose $P_0=O(S)$ along such a sequence. On any fixed
clock horizon $P/S$ and $A/S$ are bounded by iteration
of $|\Delta P|\le B^2\tau A$ and $\|\Delta a\|\le
\sqrt2\tau P$. Pass to limiting initial preactivations
divided by $S$ in $[-\infty,C_0]$ for some finite $C_0$.
For each row replace its scaled initial vector by its
projection on the span of the inputs with finite limiting
evaluations. This is bounded, by taking a basis of the
span. The remaining inputs in this row stay inactive
on every fixed horizon for sufficiently late starts.
Use the projected vectors plus $w$ as effective hidden
vectors, keeping the original masks. Their evaluations
on active inputs are exact. Their joint norm $U$ is
bounded at the start independently of the horizon.

### Reference signs

We may pass to a subsequence, possibly resetting at
bounded clock time, so that on every fixed future horizon
each readout in scaled units has a fixed reference sign
$s_j$ with $[-s_j b_j]_+=o(1)$ uniformly. Here is a
justification.

If some bounded-clock sequence of vertices has both
readouts strictly of the same sign and bounded away from
zero in scaled units, reset there. While both retain
that sign and at least half that lower bound,
$\sum_i\lambda_i Z_{ij}/S=o(1)$ by (3) and additivity
of the two signed magnitudes. Thus both scaled readouts
change by $o(1)\tau$ per step. They stay in this regime
on every bounded horizon. One may rescale by the new
starting norm, comparable to $S$, and make the initial
projection at this new start.

Otherwise on every fixed horizon the smaller magnitude
at a same-sign pair is uniformly $o(1)$. The sign of
$b_1-b_2$ cannot change there for sufficiently late
starts. Indeed a violating step has limiting nonzero
endpoints in the two opposite closed quadrants, with
inner product at most zero. But (3)–(4) give
$b\cdot b'=\|b\|^2+o(1)\ge1-o(1)$. Fix the initial
order on a subsequence and assign opposite reference
signs according to this order. This proves the assertion.

### Displacement and energy

Use the path sum
\[
         T_n^*=\sum_{t<n}\tau_t\sum_j |b_{j,t}| R_{j,t}/R_t.
\]
At the first vertex with $\theta_n\ge T$ this is at
least $(1-o(1))H_0(T)$ by §1 and $|b_j|\ge b_j^2/\|b\|$.
The stacked signed separators $s_j(0,-1,1)$ and the
reference signs give
\[
                   U_n\ge T_n^*/2-U_0-o(1)                  \tag{5}
\]
on each fixed horizon, since the sign errors cost
$o(1)\sum_{t<n}\tau_t$.

The effective row imbalance, hidden squared norm minus
$b_j^2$, is bounded below by its initial value or zero,
whichever is smaller. This is exactly [identity (3)](LOSS-OSCILLATION-ON-ESCAPE.md#1-a-scaled-zero-output-obstruction)
using the effective vectors and the actual active bits.
Thus $\max_j|b_j|\le U+C_1$ with $C_1$ fixed independently
of the horizon. Equations (3) and (4) give
\[
    (U')^2-U^2
      \le o(1)\tau+\eta B^2(U+C_1)\Delta T^*.                \tag{6}
\]
Indeed the cross term is $2\tau\sum_i\lambda_i m_i/S^2$,
and each squared hidden step is bounded using
$\tau R_j/R\le\eta$.

Choose a large fixed $D$ and $\kappa<1/2$ so that
$\eta B^2(1+C_1/D)/2<\kappa$. When $U\ge D$, concavity
of the square root in (6) gives
$U'-U\le o(1)\tau+\kappa\Delta T^*$. A step from
$U<D$ reaches at most $D+B\eta\sqrt{2}\|b\|$, bounded
by a fixed constant using the imbalance. Starting at
the last such exit, or at the initial state, gives
$U_n\le C_2+\kappa T_n^*+o(1)$. Together with (5)
this bounds $T_n^*$ by a constant independent of the
fixed horizon after taking limits. This contradicts
failure of (2).

Consequently $A\le\epsilon P+C_\epsilon$ along the
trajectory for each $\epsilon>0$. The upper bound
$P'\le P+B^2\tau A$ now gives
\[
              \limsup_{k\to\infty}
                 \log(1+A_k)/\theta_k\le0.                  \tag{7}
\]
Indeed add $C_\epsilon/\epsilon+1$ to $P$ and iterate
the multiplier $1+B^2\epsilon\tau$.

## 3. Discounted maxima and an almost constant readout

For the $j$-th start, after a vertex with $A\ge j$,
maximize $A_n\exp(-\theta_n/j)$ over the remaining
vertices. A maximum exists by (7), its norm $S$ is
at least $j$, and on resetting the clock there
$A_t/S\le\exp(\theta_t/j)$. On each bounded horizon
we have uniformly
\[
         \|b_t\|=1+o(1),\qquad \sum_t\|\Delta b_t\|^2=o(1)    \tag{8}
\]
by §1 and telescoping (4). No upper bound on $P/S$
is available here.

For vertices $s\le t$ on a fixed window use (3) to get
\[
 (b_t-b_s)\cdot\Delta b_t
   =\tau_t r_t\cdot\left((f_t-f_s)/S^2-(X_t-X_s)b_s\right)
   \le\tau_t\left(o(1)-r_t\cdot(X_t-X_s)b_s\right).          \tag{9}
\]
Only the negative margins at $s$ and the current weighted
margins are needed. Hidden displacements are Lipschitz
in clock time on this scale. Thus
$\|X_t-X_s\|\le C_3(\theta_t-\theta_s)$. Sum (9),
using (8) to telescope:
\[
             \|b_e-b_s\|^2
          \le o(1)+C_4(\theta_e-\theta_s)^2.                \tag{10}
\]

Take subsequences on increasing compact clock intervals.
The polygonal $w,b$ have Lipschitz limits, denoted by the
same letters. For $b$ one can use the preceding vertex
at both points of a gap to see that its oscillation on
a single step is $o(1)$ by (8). For points in different
steps use the next vertex at the earlier point and the
preceding vertex at the later one with (10). Take also
a closed limiting set $\mathcal D$ of vertex times.
For example take locally uniform limits of distances
to the vertex sets and use their zero set. Every point
of $\mathcal D$ is approximated by vertices and every
finite cluster point of vertex times belongs to it.
Each complementary interval has length at most $\eta$
and $b$ is constant there by (8).

We claim $b$ is constant on the whole limiting half-line.
Pass to limits of every initial scaled preactivation
in $[-\infty,+\infty]$. Fix $s\in\mathcal D$ and approach
it by vertices (using the same symbol for such a vertex).
On a sufficiently short fixed interval to the right,
each nonzero limiting evaluation at $s$, including
infinite ones, retains its sign. For a limiting zero
at $s$, replacing a rectified difference by the final
activity bit times the raw difference has error bounded
by the absolute scaled evaluation at $s$, which is $o(1)$.
Consequently for every pre-step $l$ of this interval
\[
 (X_{ij,l}-X_{ij,s})
   =\mathbf1_{\{Z_{ij,l}>0\}} x_i\cdot(w_{j,l}-w_{j,s})+o(1).
\]
In (9) replace $b_s$ by $b_l$ in the last term for
a cost bounded by $C(\|b_l-b_s\|^2+\|w_l-w_s\|^2)$
inside the parentheses. The term with $b_l$, including
$\tau_l$, then equals $-(w_l-w_s)\cdot\Delta w_l+o(1)\tau_l$.
With $D_l^*=\|b_l-b_s\|^2+\|w_l-w_s\|^2$ we obtain
\[
 D_{l+1}^*\le(1+C\tau_l)D_l^*
      +o(1)\tau_l+\|\Delta b_l\|^2+C\tau_l^2 .
\]
Here and below constants in this local argument are fixed
on the window. For a nearby $t>s$ also in $\mathcal D$,
iterate to vertices approaching $t$. By (8) this gives
for the limiting curves
\[
 \|b(t)-b(s)\|^2+\|w(t)-w(s)\|^2
   \le C'(t-s)\,|[s,t]\setminus\mathcal D| .                 \tag{11}
\]
Indeed the sum of the squared mesh lengths is at most
the elapsed time times the largest mesh length. A positive
subsequential limit of that largest length gives an open
interval missing $\mathcal D$ by convergence of the
distance functions.

At almost every $s\in\mathcal D$ the set has density
one and $b$ is differentiable. Taking $t\downarrow s$
in $\mathcal D$ in (11) gives $b'(s)=0$. Absolute
continuity and constancy on all gaps prove the claim.
Write $b_*$ for this constant unit vector. Thus the
actual scaled readouts tend uniformly to $b_*$ on every
fixed window of the extracted subsequence. This proof
does not assume that the largest step in residual time
goes to zero.

## 4. Finite cumulative movement of a nonvanishing coordinate

For any fixed starting vertex time in $\mathcal D$ take
approximating vertices $s$. Call a coordinate strong if
$b_{*,j}\ne0$. At $s$, the finite limiting scaled
evaluations have absolute values bounded by some $H$.
On any fixed longer horizon the infinite ones retain
their signs. Hence for each strong row, for every use at $l$,
\[
 (X_{ij,l}-X_{ij,s})=
      \mathbf1_{\{Z_{ij,l}>0\}} x_i\cdot(w_{j,l}-w_{j,s})
              +\text{an error of magnitude at most }H+1.
                                                               \tag{12}
\]
For example a finite initially negative value costs
only its initial depth, even if the opening occurs late.

If both rows are strong take $s=0$ and $q=b_s$.
If just one is strong, relabel so $b_*=(1,0)$, changing
the signs of all labels and readouts together if needed.
We specify $s$ and a comparison vector $q$ in this case.
It will satisfy $q\to b_*$, with
\[
    y_i(X_s q)_i\ge-o(1)\quad\text{for every }i,\qquad
    y_i(X_l q)_i\ge-o(1)\quad\text{whenever } Z_{i1,l}=0.    \tag{13}
\]
The second requirement is for pre-steps on every fixed
horizon after $s$, uniformly as the starts diverge.

Consider the finite set of positive-label inputs whose
limiting scaled height on row one is zero at **some**
finite time in $\mathcal D$. If nonempty, choose from
it an input $i_0$ maximizing the initial scaled height
on row two, fixing that choice by a further subsequence
using the actual initial heights. Take $s$ at a limiting
vertex time of zero height on row one for $i_0$. Otherwise
take $s=0$. In either case use
\[
                     q=(b_{1,s},\min(0,b_{2,s})).
\]
The first requirement holds by (1) when $b_{2,s}\le0$.
When clipping a positive coefficient, the negative
labels only improve and the positive ones remain
nonnegative. For the second requirement the negative
labels are automatic. Every positive-label input with
a row-one inactivity on the fixed window is eventually
in the specified finite set, since any contrary sequence
has a limiting vertex time there. At $s$ the first
requirement gives $q_2 X_{i_0 2,s}\ge-o(1)$ because
the first height tends to zero. By maximality at the
original start, all the indicated second heights at
$l$ are at most $X_{i_0 2,s}+O_T(1)$, using Lipschitz
movement over this fixed horizon. Since $q_2=o(1)$
the second requirement follows. If the set is empty
there are no such uses to check.

Now retain all inputs when both rows are strong,
and just inputs active on row one in the one-strong
case. For the latter, the omitted contributions to
$(b_l-q)\cdot\Delta b_l$ are at most $o(1)\tau_l$
in total per step by the second part of (13) and
$\sum_i\lambda_{i,l}|m_{i,l}|/S^2=o(1)$. For the
retained inputs subtract $X_s q$ as in (9), using
the first part of (13) or $q=b_s$. In the pairing
with $X_l-X_s$ replace $q$ by $b_l$ at cost $o(1)$
on every fixed horizon. Any weak row contributes
$o(1)$ to this pairing since its scaled readout
tends to zero. Use (12) on active strong rows.
If both rows are strong, inactive terms in (12)
can also cost $H+1$ but their total residual is
bounded by the sum on active strong rows, since
$I$ is the union. Thus
\[
 (b_l-q)\cdot\Delta b_l+
 \sum_{j\ {\rm strong}}(w_{j,l}-w_{j,s})\cdot\Delta w_{j,l}
       \le C_5 \tau_l p_l+o(1)\tau_l,\qquad
        p_l=\sum_{j\ {\rm strong}}R_{j,l}/R_l.              \tag{14}
\]
Here $C_5$ depends on the fixed reset and its finite
evaluations but not on the final horizon. The errors
may depend on the horizon before taking the limit.

For $W=\sum_{s\le l<e}\tau_l p_l$,
$\sum_{s\le l<e,j\ {\rm strong}}\|\Delta w_{j,l}\|^2
\le C_6 W$ since $\tau_l\le\eta$ and $\|b_l\|\le2$.
Telescope (14), use (8) and $b_s-q=o(1)$, and discard
the final squared readout distance. This gives
\[
 c_* W^2\le \sum_{j\ {\rm strong}}\|w_{j,e}-w_{j,s}\|^2
                 \le C_7 W+o(1).
\]
The first inequality follows from the signed separators
since every strong readout has its fixed sign and
magnitude at least half its limiting magnitude.
All displayed constants are independent of the chosen
fixed duration after $s$. Taking $e$ at first crossing
of that duration bounds the limsup of $W$ by $C_7/c_*$.
The weak row contributes $o(1)$ to $H_s(T)$ for each
fixed $T$, while the strong rows contribute at most
$W$. Since $A_s\to\infty$, this proves (2), the final
contradiction.

### In fact the lower envelope vanishes

Fix a duration $T>0$. If the liminf of $H_k(T)$ at
diverging starts were positive, each sufficiently large
start would cost at least some $\delta>0$ on that
window. Concatenate $N$ windows, each starting at the
first vertex at or after the previous target time.
They use disjoint pre-steps and total duration at most
$N(T+\eta)$. For each fixed $N$, §1 ensures that every
one of these starts is large whenever the original start
is large enough. Thus the liminf at $N(T+\eta)$ would
be at least $N\delta$, contradicting (2). We have proved
\[
                 \liminf_{A_k\to\infty} H_k(T)=0
                                 \qquad\text{for every }T>0. \tag{15}
\]
In particular, one can choose starts tending to infinite
norm with durations tending to infinity but total
$\sum_j\eta a_{j,t}^2 R_{j,t}/A_t^2$ over those windows
tending to zero. This also holds for any fixed sequence
of requested positive durations, by choosing each start
sufficiently late and large separately.

The condition left by (15) is compatible with one
readout carrying nearly all the norm while almost all
the residual is on gates exclusive to its companion.
The proof does not eliminate those windows.

## 5. Finite checks

Run `python -B verify_o8_residual_windows.py` with mpmath.
The script checks the clipping comparison and disjoint
window endpoints in exact rational arithmetic. On actual
grid updates it tests the radial and two-time identities,
including changed gate signs, at 100 digits. It also tests
the single-column projection and Taylor calculation of
[the rank threshold estimate](BOUNDED-PRODUCT-ABOVE-RANK-THRESHOLD.md).
These finite tests do not certify a limiting clock or
an infinite-time estimate.
