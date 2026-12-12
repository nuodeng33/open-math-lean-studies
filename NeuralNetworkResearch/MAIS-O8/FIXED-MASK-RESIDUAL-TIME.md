# O8 — a finite persistence estimate in residual time

Use the [simultaneous logistic iteration](RESIDUAL-PERSISTENCE.md)
with $L\ge4$, positive diversity and step $\eta>0$.
Reset after the last death and omit frozen rows. Suppose
the training masks are fixed from this reset. The readout
signs may change. Let $I$ be the fixed union of active
examples, $I_j$ the set for row $j$ and
\[
  m_i=y_i\sum_j a_j[u_j\cdot x_i]_+,\quad
  \beta_i=\frac{\omega_i}{1+\exp m_i},\quad
  R=\sum_{i\in I}\beta_i,\quad R_j=\sum_{i\in I_j}\beta_i,
  \qquad f_j=|a_j|R_j .
\]
Assume $I$ is nonempty. Write $\theta=(a,u)$ and
$d_k=(g_k,(a_{j,k}h_{j,k})_j)$, so
$\theta_{k+1}-\theta_k=\eta d_k$ where
\[
  g_j=\sum_{i\in I_j}y_i\beta_i(u_j\cdot x_i),\qquad
  h_j=\sum_{i\in I_j}y_i\beta_i x_i.
\]
All horizon sums are over $0\le k<T$ unless specified,
and $D_2=\sum_{k,j}f_{j,k}^2$. The constants below
may depend on the data. Constants marked by a subscript
zero can also depend on the trajectory and step, and
are independent of $T$.

**Theorem.** For two survivors with both readouts
reversing infinitely often and no finite-time readout
zeros, take any sufficiently small fixed step. There is
a fixed $\kappa>0$ such that on every horizon, using
$\sigma_t=\sum_{k<t}R_k$ for $0\le t\le T$, we have
\[
 \begin{split}
 \sum_{k,j} a_{j,k}^2R_{j,k}
       \sum_{\substack{0\le l<T\\
          |\sigma_{l+1}-\sigma_{k+1}|\le\kappa/\eta}}R_{j,l}
     &\le C_0+C D_2,                                           \tag{1}\\
 \sum_k\min_j |a_{j,k}|^2 R_k
     &\le C_0+C\eta D_2 .                                      \tag{2}
 \end{split}
\]
For any fixed $\lambda>0$, row-times at which the
inner sum in (1) is at least $\lambda/\eta$ therefore
satisfy
\[
        \sum_{\text{such }(j,k)} a_{j,k}^2 R_{j,k}
                    \le C_{0,\lambda}+C\eta D_2/\lambda .       \tag{3}
\]
At a nonconvergent pair $D_2$ must diverge by
[residual persistence, §4](RESIDUAL-PERSISTENCE.md#4-what-a-nonconvergent-reversing-pair-would-require).
The fraction of $D_2$ at the indicated row-times is
then at most $C\eta/\lambda$ in upper limit. This uses
$R_j^2\le R_j$. In particular a fixed positive lower
fraction along any sequence of growing horizons suffices
for convergence at small enough step.

This criterion allows the residual of the whole
network to be concentrated at widely separated steps
or to decrease towards zero. For example a row active
on the entire union satisfies the criterion in (3)
at **every** time once the full residual duration is
at least $\kappa/\eta$, using $\lambda=\kappa$.
With two rows, disagreement between their active sets
can leave one row with arbitrarily little of the
union's residual over an entire such window. The
result does not exclude that possibility.

## 1. Exact change of loss and clock

Let $\ell=\sum_{i\in I}\omega_i\log(1+e^{-m_i})$.
Choose $K\ge1/\min_i\omega_i$ and set
\[
       \Psi=-K^{-1}\log(e^{K\ell}-1),\qquad
       p=1-e^{-K\ell},\qquad
       \tau_t=\sum_{k<t}p_k .
\]
We have $R\le p\le KR$. Indeed with $b_i=1/(1+e^{m_i})$
we have $1-p=\prod_{i\in I}(1-b_i)^{K\omega_i}$.
Thus $p\ge\max_{i\in I} b_i\ge R$ and
$p\le\sum_i K\omega_i b_i$ by the product inequality
and Bernoulli's inequality. In particular the time mesh
is at most one, with no positive lower bound assumed.

The function $\Psi$ is **concave in the margins** and
has derivatives $\partial_i\Psi=\beta_i/p$. For concavity
it suffices by differentiation to show
\[
    \frac{K}{e^{K\ell}-1}\left(\sum_i\beta_i z_i\right)^2
              \le\sum_i\omega_i b_i(1-b_i)z_i^2 .
\]
Cauchy–Schwarz gives the needed coefficient estimate
since
\[
   K\sum_{i\in I}\omega_i\frac{b_i}{1-b_i}
       =K\sum_{i\in I}\omega_i e^{-m_i}
       \le\prod_{i\in I}(1+e^{-m_i})^{K\omega_i}-1 .
\]
All products and sums here use only $I$.

On the fixed masks the margins have just one bilinear
term per contributing row. Consequently for two states
$s,t$ with these masks,
\[
 \Psi_t-\Psi_s\ge
      \frac{d_t}{p_t}\cdot(\theta_t-\theta_s)
                       -B\|\theta_t-\theta_s\|^2 ,             \tag{4}
\]
where $B=2L+1$ bounds $\|x_i\|$. Use the terminal
gradient of the concave function of the margins, expand
the product difference at the terminal parameters, and
use $R_t/p_t\le1$ and Cauchy–Schwarz over rows for
the product correction. This does not require the
parameter segment to be followed by the updates.

## 2. A variable-mesh square identity

We prove a finite estimate also valid with any number
of rows and fixed masks, allowing a separate term for
the maximum of $\Psi$. Put
\[
  V=\sum_k\|d_k\|^2,\qquad
  H(x)=\sum_{\tau_{k+1}\le x}d_k,\qquad
  X_b=\int_{\mathbb R}\|H(x)-H(x-b)\|^2\,dx .
\]
The sum in $H$ uses just the horizon. Set
$X_*=\max_{0\le b\le N}X_b$ for a real $N\ge1$.
This maximum exists by continuity, also clear from
the square expansion. Write
$U=\max_{0\le k<T}(\Psi_k-\Psi_0)$ on a nonempty horizon.
For a fixed sufficiently small constant $c$ and
$\eta N\le c$,
\[
                       X_*\le C(N V+N^2 U/\eta).               \tag{5}
\]

To see this, extend $\Psi$ and $\theta$ constantly on
each cell $[\tau_k,\tau_{k+1})$ with the pre-step values,
and constantly at the initial values on negative times.
Then $\theta(x)=\theta_0+\eta H(x)$ for $x<\tau_T$.
For $0<b\le N$ integrate (4) with terminal time
$x\in[0,\tau_T)$ and starting time $x-y$ for
$0\le y\le b$. At each lag the integrated left side
is at most $y U$, by cancellation except at the ends.
The product error costs at most $B\eta^2 b X_*$.
The remaining right-hand term divided by $\eta$ is
\[
    A_b=\sum_k d_k\cdot\frac1{p_k}
           \int_{\tau_k}^{\tau_{k+1}}F_b(x)\,dx,\qquad
       F_b(x)=\int_0^b(H(x)-H(x-y))\,dy .
\]

Replace each cell average of $F_b$ by its left limit
at the cell's **right** endpoint. This gives exactly
$(X_b-bV)/2$ for the sum. Indeed a pair $l<k$ has
coefficient $[b-(\tau_{k+1}-\tau_{l+1})]_+$ there.
It appears twice in $X_b$ with this coefficient and
the diagonal contributes $bV$. Inside each open cell
$F_b'(x)=-(H(x)-H(x-b))$ almost everywhere and $F_b$
is absolutely continuous on that cell with its one-sided
endpoint values. Thus the total replacement error is
at most
\[
   \sum_k\|d_k\|\int_{\tau_k}^{\tau_{k+1}}
                                  \|H(x)-H(x-b)\|\,dx
           \le\sqrt{V X_b},
\]
using $\max p_k\le1$. This proves
\[
        X_b/2\le bV/2+b^2 U/(2\eta)+B\eta b X_*+\sqrt{V X_b}.
\]
Apply Young's inequality and use a maximizing $b$,
taking $Bc\le1/8$. This proves (5).

## 3. Removing the maximum loss term on reversing paths

For every row $I_j=\|u_j\|^2-a_j^2$ is bounded below
by $\min(0,I_{j,0})$ at $\eta B<1$. Summing its
increment gives $V\le C_0+2B^2D_2$ as in
[the ordinary-time proof](RESIDUAL-PERSISTENCE.md#3-from-velocities-to-persistence).
On two infinitely reversing rows the
[historical comparison](TWO-REVERSERS-LARGE-READOUTS.md#5-iteration-and-proof-of-the-theorem)
also gives
\[
      \max_{k\le T}\|\theta_k\|^2
        \le C_0+C\sum_j\max_{k\le T}(I_{j,k})_+
        \le C_0+C\eta^2 D_2 .
\]
The last inequality uses the same imbalance identity
up to each tested time. Since $I$ is nonempty, the
product estimate in §1 bounds $\Psi$ above by
$\max_{i\in I}|m_i|/K\le B\|\theta\|^2/(2K)$.
Consequently $U\le C_0+C\eta^2D_2$.
Take $N=c/\eta$ and the step small enough that $N\ge4$.
By (5),
\[
                            X_*\le C_0+C N D_2.                \tag{6}
\]
The initial constant here includes negative powers
of the fixed step but the coefficient of $N D_2$ does not.

## 4. Positive row sums and time pairs

For $x\in\mathbb R$ use the box of step indices
$\mathcal K(x)=\{k:x-N<\tau_{k+1}\le x\}$.
Set $F_j(x)=\sum_{k\in\mathcal K(x)} f_{j,k}$. We have
\[
                         \sum_j\int F_j^2\le C X_* .          \tag{7}
\]
Indeed take $\sigma_j$ to be a sign of the $j$-th
readout at time $x-N$, extending by its initial and
terminal values outside the horizon. The sign is used only
when the box is nonempty. On a matching sign the
projection on $\sigma_j v$, $v=(0,-1,1)$, dominates
$f_{j,k}$ since $y_iv\cdot x_i\ge1$. At the other
sign the deficit is at most $(L+1)R_{j,k}$ times
the change in the readout from $x-N$ to $\tau_k$.
Hence, writing $H_{a_j}$ for the readout coordinate,
\[
  F_j(x)\le \sigma_j v\cdot (H(x)-H(x-N))_{u_j}
    +(L+1)\eta\sum_{k\in\mathcal K(x)}p_k
                   |H_{a_j}(\tau_k)-H_{a_j}(x-N)|.
\]
The total $p_k$ here is at most $N+1$, and the cells
are contained in $[x-N-1,x]$. Square by Cauchy–Schwarz
and integrate. The last term squared and summed over
$j$ is bounded by
\[
   (L+1)^2\eta^2 (N+1)
        \int_{-1}^{N} X_{|y|}\,dy
   \le (L+1)^2\eta^2 (N+1)^2 X_* .
\]
This proves (7) by $\|v\|^2=2$.

Now sum over ordered pairs with
$|\tau_{k+1}-\tau_{l+1}|\le N/2$. By the box-square
expansion and (7),
\[
             \sum_{k,l,j}^{\rm pairs} f_{j,k} f_{j,l}
                                               \le 2 C X_*/N .
\]
Further,
\[
   \sum_{k,l}^{\rm pairs} p_k p_l \|a_k-a_l\|^2
       \le \eta^2\int_{-N/2-1}^{N/2+1} X_{|y|}\,dy
       \le 2\eta^2 N X_* .
\]
Indeed $H$ equals its respective pre-step values
through the two cells and the full product of their
cell lengths is used. These inequalities hold without
a lower bound on $p_k$ or $p_l$.

Use $a_{j,k}^2\le2|a_{j,k}a_{j,l}|+(a_{j,k}-a_{j,l})^2$
and $R_j\le p$ in these estimates. The resulting
pair sum with summands $a_{j,k}^2R_{j,k}R_{j,l}$
is at most $C X_*/N$. Take $\kappa=c/(2K)$ in
(1). Every pair used in (1) then belongs to this
larger sum by $p\le KR$. This proves (1) using (6).

## 5. The smaller magnitude

If $\tau_T\ge N/4$, partition the clock interval into
consecutive pieces of equal real lengths between $N/4$
and $N/2$, assigning each step to the piece containing
its right endpoint. This is possible by taking
$\lceil2\tau_T/N\rceil$ pieces. Take $N\ge16$, so
in each piece the total $p$ mass of assigned steps
is between $N/8$ and $N$. A piece of real length at
least $N/4$ loses at most one unit to the initial or
terminal cells, since the partition is by right endpoints.
All pairs within it are among the pairs in §4.

For two rows choose an index $j$ maximizing the
piece sum of $R_j$. Since $R_1+R_2\ge R\ge p/K$,
this sum is at least $N/(16K)$. On each piece
\[
 \sum_{k\ {\rm there}} p_k\min_i |a_{i,k}|^2
  \le \frac{16K}{N}\sum_{k,l\ {\rm there}}p_k R_{j,l}
                      \big(2a_{j,l}^2+2\|a_k-a_l\|^2\big).
\]
The first term on the right is at most a data constant
times $\sum_l R_{j,l}a_{j,l}^2$, which is at most
$16K/N$ times the within-piece pair charge from §4
by the same lower bound on $\sum R_j$. Sum over
pieces and use the last two estimates of §4 and (6).
This gives $C_0+C D_2/N$ as required in (2).
If $\tau_T<N/4$ the historical bound in §3 gives
the same conclusion directly from
$\sum p_k\min_i |a_{i,k}|^2\le (N/4)\max\|\theta_k\|^2$.

## 6. Application to the costs on long blocks

On a tail with fixed masks consider the admissible blocks
of [the radial estimate](RADIAL-BLOCK-COST.md), retaining
all its cutoffs and the off-block test. In its running
term $\sum_h a_{h,k}^2 R_{h,k}$ one may retain just
\[
       a_{j,k}^2 R_{j,k}\,
       \mathbf1_{\{\text{inner sum of (1) for }(j,k)
                                               <\lambda/\eta\}},
\]
where $j$ is the larger readout index at that time.
The step must be sufficiently small for the fixed
$\lambda>0$. Indeed the smaller term even over the whole
horizon is covered by (2), and all removed larger terms
by (3). The radial estimate multiplies these by
$C\eta^2$, whereas its left side contains at least
$\eta^2D_2/2$ from the squared hidden steps by the
separator. Absorb their combined coefficient by taking
the step small after the other constants are fixed.
This works for every length of chosen block, without
an additional charge for large residuals in recently
closed gates. The argument applies equally to the
[quadratic block estimate](QUADRATIC-BLOCK-COST.md).

One can state (1) without first choosing a threshold.
On horizons with $D_2>0$ sample $(j,k)$ with mass
$f_{j,k}^2/D_2$. The expected ratio
\[
   \frac{\sum_{l:\ |\sigma_{l+1}-\sigma_{k+1}|
                                \le\kappa/\eta}R_{j,l}}{R_{j,k}}
\]
is bounded by $C+C_0/D_2$. Thus even when the sampled
residual is tiny, a diverging sequence of horizons
with $D_2\to\infty$ must have a fixed positive fraction
of this squared mass on row-times whose entire nearby
row residual is at most a fixed multiple of that one
value. For example take the multiple $4(C+1)$ and use
Markov's inequality. If the union's residual duration
diverges, at such row-times the other row alone must
account for at least $\kappa/\eta-4(C+1)$ in the window
for all sufficiently long horizons. Indeed every input
in the union contributes to at least one row.

### Sign changes between concentrated row-times

Here is a restriction on sparse reversals. Fix
$0<\alpha<1$ and any $K_*>1$. Suppose the two-row
fixed-mask path is nonconvergent. For sufficiently
small fixed step depending on these choices, on
**each** sufficiently late doubling of $D_2$ there
are at least $K_*/\eta$ distinct row sign runs
containing a time with both
\[
  |a_{l,k}|\le\alpha |a_{j,k}|,\qquad
  \sum_{l':\ |\sigma_{l'+1}-\sigma_{k+1}|\le\kappa/\eta}
                R_{j,l'} \le C_* R_{j,k} .                    \tag{8}
\]
Here $j$ is the row of the run, $l$ is its partner
and $C_*$ is data dependent. Count runs separately
for the two rows, cutting each at the endpoints of
the doubling. The sum in (8) uses the entire horizon
through that doubling. No assumption on the frequency
of mask-preserving reversals is made.

For precision let $T_i$ be the first horizon at which
$D_2(T_i)\ge2^i$ and count the pre-steps in
$[T_{i-1},T_i)$. Write $H_i=\eta\sqrt{D_2(T_i)}$.
By §3 the maximum parameter norm through $T_i$ is
at most $C_2 H_i$ for all late $i$ with fixed $C_2$
independent of the sufficiently small step. Each
increment of $D_2$ is at most the pre-step readout
square. Hence the overshoot at $T_{i-1}$ is at most
$C_2^2\eta^2 D_2(T_{i-1})$, and at least one third
of $D_2(T_i)$ is in the indicated epoch for small step.

Row-times outside the first condition in (8) contribute
at most $2\alpha^{-2}\sum_k R_k\min_h |a_{h,k}|^2$
to $D_2$. Those outside the second contribute at most
the left side of (1) divided by $C_*$. Fix $C_*$
large by (1), then the step small by (2), so on
every late epoch the two conditions together retain
at least $D_2(T_i)/6$. On any one row sign run
$[a,b)$ inside the epoch the separator gives
\[
    \eta\sum_{k=a}^{b-1} f_{j,k}
       \le\sqrt2\|u_{j,b}-u_{j,a}\|\le 2\sqrt2 C_2 H_i .
\]
Let $P$ for this run be the maximum of $|a_{j,k}|$
only over its retained row-times, zero if none.
Its retained $\eta^2\sum f_{j,k}^2$ is at most
$2\sqrt2 C_2\eta H_i P$. Thus summing the peaks gives
$\sum P\ge H_i/(12\sqrt2 C_2\eta)$.

By the [record inequality](TWO-REVERSERS-LARGE-READOUTS.md#51-historical-maxima)
with any fixed $K_0$, the readout norm through
$T_i$ is bounded by a constant plus
$BC_2H_i/K_0$ at sufficiently small step depending
on $K_0$. Take $K_0>24\sqrt2 B C_2^2 K_*$. For
all sufficiently late epochs this proves the run count.
In particular an asymptotic number of sign changes
sublinear in $\log(2+D_2)$ precludes divergence.
For the run count without the two extra conditions
in (8), the same separator and historical proof works
with changing masks, since it then needs neither (1)
nor (2).

## 7. A cost for changing masks

The finite estimates also give a version without any
eventual mask condition. Partition the horizon into
maximal nonempty runs $J$ of pre-steps with fixed
training masks. Evaluate $\Psi,p$ on each run using
its own active union, and let
\[
      U_J=\max_{k\in J}\Psi_k-\Psi_{\min J}.
\]
In (1) restrict the inner sum to $l$ in the same run
as $k$. The resulting sum is at most
\[
                  C_0+C D_2+C\eta^{-2}\sum_J U_J .           \tag{9}
\]
For this version any finite number of survivors can
be used and reversals are unnecessary. Indeed (5)
and §4 on one run give $C(V_J+N U_J/\eta)$ for the
sum there. The step out of that run is included.
Neither the comparisons nor the cell argument needs
the same masks in the following state. Sum before
using the global imbalance identity for $\sum_J V_J$.
In particular there is no new trajectory constant per
run.

For two reversing rows the corresponding version of
(2) has the upper bound
\[
 C_0 + C\eta D_2+
   \frac C\eta\left(\sum_J U_J+
       \sum_{J:\ \sum_{k\in J}p_k<N/4}\min_i |a_{i,\min J}|^2
                                                    \right).   \tag{10}
\]
For runs with $\sum_{k\in J}p_k\ge N/4$ use §5,
retaining the $U_J$ term of (5). For a shorter run
choose the smaller row at its start and bound its
contribution by
\[
           2N\min_i |a_{i,\min J}|^2+2\eta^2 X_N
\]
with the local $X_N$ of §2. In fact $H(x-N)=0$
on its entire clock interval, using local time, so
the integral of the squared change of the readout
from its initial value is at most $\eta^2 X_N$.
Sum and apply (5) and the same global imbalance bound.

In particular (9) controls persistence across a
sequence of changing mask configurations when their
within-run increases in the transformed improvement
sum to at most $C_1\eta^2 D_2$ plus a trajectory
constant. No such increase condition is needed for
the single fixed-mask run on two reversing rows.

## 8. Scope and checks

For the convergence criterion, fix $\lambda,\mu>0$
first. Choose the step small enough, depending on
the data and these constants, so that $C\eta/\lambda<\mu$
in (3). A lower fraction $\mu$ of $D_2$ on these
row-times along any unbounded sequence of horizons
then contradicts the divergent alternative.

This is an aggregate estimate. It leaves open rapid
concentration of the residual on one row during long
episodes dominated by the other. For changing masks,
(9) does not relate one run's improvement to the next
or bound the sum of their separate increases.

Run [the replay](verify_o8_fixed_mask_residual_time.py)
with assertions enabled. It passed 660 exact variable-mesh
identities including the cell-average error, 1,324 exact
piece bounds, 12,599 numerical tangent tests, 70
finite trajectories for the square estimates and
140 sign-run projection checks. The
checks do not simulate the infinite-time alternatives.
