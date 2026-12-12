# O8 — a quadratic step condition for two moving rows

Use the [adaptive interval setting](ADAPTIVE-CAP-DRIFT.md)
for the simultaneous logistic iteration with two rows,
$L\ge4$ and $0<\varepsilon\le1$. Put $B=2L+1$,
$z_{ji}=[u_j\cdot x_i]_+$, $A=\|a\|$,
$m_i=y_i\sum_j a_j z_{ji}$, $\beta_i=\omega_i/(1+e^{m_i})$,
$R_j=\sum_{i:z_{ji}>0}\beta_i$ and $g_j=\sum_i y_i\beta_i z_{ji}$.
Write $G$ for $\log2$ minus the training loss, so
$\Delta a=\eta g$ with $g=\nabla_a G$.
Let $f_j=|a_j| R_j$, $d=\sum_j a_j^2R_j$ and $D=\sum_k d_k$
over the pre-steps of a finite segment.

**Theorem.** For data constants $c,C>0$, if throughout
the segment including the last vertex $A,z_{ji}\le H$
with $H\ge1$, then
\[
                 \eta H^2\le c
                    \quad\Longrightarrow\quad
                       \eta D\le C H^4 .                     \tag{1}
\]
There is no restriction on gate switches, readout sign
changes, training deaths, duration or negative depths.
On a capped tail this implies convergence of the survivors
to finite balanced zero-readout endpoints. For the three
width-two selection ranges in §6 this gives an initial
cap of order $\eta^{-1/2}$ and a Gaussian probability
error $O(\exp(-c'/\eta))$ at fixed scale.

The proof estimates the sum of readout **speeds**, then
squares it and divides by the interval duration. It does
not assert the old bound on the sum of squared readout
speeds at this larger cap. The new linear estimate in §1
is uniform even when a frozen readout Hessian is singular.

## 1. Products of near-constant positive contractions in the plane

Let $C_*$ and $C_0,\ldots,C_{T-1}$ be symmetric positive
semidefinite two-by-two matrices. Write $R=\|C_*\|_{\rm op}$.
Suppose $\eta R\le1/2$ and
\[
       \|C_0-C_*\|_{\rm op}
       +\sum_{t+1<T}\|C_{t+1}-C_t\|_{\rm op}\le R/32 .
\]
For the recursion $x_{t+1}=(I-\eta C_t)x_t$ we claim
\[
                 \sum_{t<T}\|x_{t+1}-x_t\|\le C\|x_0\|       \tag{2}
\]
with an absolute $C$, also on any subinterval with its
own starting vector. When $R=0$ this is immediate.
The norms are nonincreasing. If the smaller eigenvalue
of $C_*$ is at least $R/4$, every factor contracts by
at least $\eta R/8$ in relative norm, while each step
has length at most $2\eta R\|x_t\|$. Telescope.

Otherwise the eigenvalue gaps are at least $R/2$ by
the Rayleigh quotient bounds. Use orthonormal eigenbases
$V_t$ with consecutive first vectors having nonnegative
inner product and the second given by a fixed quarter
turn. Their total variation is bounded by an absolute
constant. Indeed for consecutive top unit eigenvectors
$u,u'$ and a lower unit eigenvector $v$ of the first
matrix,
\[
       (\lambda'_{\rm top}-\lambda_{\rm low})\, v\cdot u'
                  =v^\top (C_{t+1}-C_t)u'.
\]
The gap on the left is at least $R/2$ and the chosen
sign gives $\|u'-u\|\le\sqrt2\,|v\cdot u'|$. Sum this
bound. In the current basis each component is multiplied
by a number in $[0,1]$. Thus
\[
 \|x_{t+1}-x_t\|
       \le\|V_t^\top x_t\|_1-\|V_t^\top x_{t+1}\|_1 .
\]
The sum telescopes with a cost at most $\sqrt2\|x_0\|$
times the total basis variation in addition to the
initial norm in this basis. This proves (2).
The same proof applies on a subinterval since the
individual closeness and total variation bounds still hold.

In particular a sequence $x_0=0$,
$x_{t+1}=(I-\eta C_t)x_t+e_t$ satisfies
\[
       \max_t\|x_t\|\le\sum_t\|e_t\|,\qquad
       \sum_t\|x_{t+1}-x_t\|\le C'\sum_t\|e_t\| .             \tag{3}
\]
Hold the realized matrices fixed and sum the responses
to single impulses by linearity, including each initial
jump. This does not require the matrices to be chosen
independently of the path.

## 2. The bins and their cuts

Use the [dyadic construction](ADAPTIVE-CAP-DRIFT.md#1-intervals-with-a-limited-total-motion-budget)
with $l_k=\|g_k\|+\sum_j f_{j,k}$, bin mass bound $KH$,
and maximum dyadic length $N$ in $[C_0 H^2,2C_0 H^2)$.
Here $C_0$ denotes a scalar unrelated to §1.
Use the following extra condition at the cuts in complete
bins. In bin $i$ of length $n_i$ and mass $l(i)$,
first keep only the pre-steps with
$\|g_k\|\le 2 l(i)/n_i$. There are at least $n_i/2$.
Among them use a most frequent joint mask, cutting at
its median occurrence. With $K,C_0$ sufficiently large
the conclusions of the dyadic construction still hold,
changing fixed mask-count constants. In particular each
interval $I=[a,b)$ between cuts has length $T$ comparable
to the two corresponding bin lengths, and both endpoint
masks occur at least $c_B T$ times among its pre-steps.
Since $b$ was selected in the bin on the right,
\[
                     T\|g_b\|\le C_B l(i_{\rm right}).
\]

For each interval let
\[
   R_I=\sum_{k\in I}\|g_k\|,\quad L_j=\sum_{k\in I} f_{j,k},
   \quad Y_I=R_I+\sum_j L_j\le 2KH,\qquad
                    Z=\sum_I Y_I^2/T .
\]
The same dyadic charge with these sums gives
\[
    \sum_i l(i)^2/n_i\le C_B(Z+NH^2),\qquad
    \sum_{I\ {\rm short}} H^2/T\le (C_B/K^2)(Z+NH^2).          \tag{4}
\]
For the first inequality split each bin into its at
most two covered parts and the uncovered remainder.
Each covered part has mass at most the corresponding
$Y_I$ and length divisor comparable to $T$. The at most
$3N$ uncovered pre-steps cost $C_B NH^2$ by Cauchy–Schwarz.
For the second use (2) of the dyadic construction on
bins with $n_i<N$, each used at most twice.

## 3. The comparison to a fixed readout problem

On a kept interval write $\phi(u)=G(u,\mathbf u_a)$
where $u$ here is a two-dimensional readout and
$\mathbf u_a$ denotes the pair of starting hidden
vectors. Put $e_k=g_k-\nabla\phi(a_k)$ for $a\le k\le b$.
Fix any small $\delta>0$. After fixing $K,C_0$, take
the upper bound on $\eta H^2$ sufficiently small. We have
\[
           E_I:=\sum_{k\in I}\|e_k\|\le\delta Y_I,\qquad
                         T\|e_b\|\le\delta Y_I.                \tag{5}
\]
Indeed take $M_j=\max_{a\le k\le b}|a_{j,k}|$. With
$r_{j,k}$ the mass on row $j$'s mask at $k$ using the
initial residuals $\beta_{i,a}$, put $S_j=\sum_{k\in I}r_{j,k}$.
The endpoint property gives $T(r_{j,a}+r_{j,b})\le C_B S_j$.
The [readout error bound (6)](ADAPTIVE-CAP-DRIFT.md#readout-part)
holds also at $b$. It uses only the total motion and
$\eta K H^2$ small. Thus both left sides in (5) are at most
\[
     C_B\eta\sum_j (1+H M_j)L_j S_j .
\]
Now $S_j\le T$, and relative residual comparison gives
$M_j S_j\le C(L_j+\eta T R_I)$ by readout variation.
Use $T\le2N$, $\eta N$ small and $Y_I\le2KH$.
The last display is at most
$C_B(\eta N+\eta K H^2)Y_I$, proving (5).

Start the auxiliary iteration $p_a=a_a$,
$p_{k+1}=p_k+\eta\nabla\phi(p_k)$ on $I$. We claim
\[
 \|a_b-p_b\|\le\eta E_I,\qquad
     \sum_{k\in I}\|g_k-\nabla\phi(p_k)\|\le C E_I             \tag{6}
\]
for an absolute constant after decreasing the step bound.
For $x_k=(a_k-p_k)/\eta$ the difference equation is
exactly (3), with
\[
        C_k=\int_0^1 -\nabla^2\phi\big((1-t)p_k+t a_k\big)\,dt .
\]
These matrices are positive semidefinite and globally
bounded by $C H^2$. Thus the first assertion follows
already from nonexpansion.

For the variation hypothesis of §1 use
$C_*=-\nabla^2\phi(a_a)$. If $z_i$ is the vector of
the two fixed starting activations on input $i$, the
negative Hessian at readout $u$ is
\[
         \sum_i \omega_i\,\chi(y_i z_i\cdot u)\,z_i z_i^\top,
              \qquad \chi(t)=e^t/(1+e^t)^2 .
\]
The derivative of $\log\chi$ has magnitude at most one.
On any pre-step prefix where the auxiliary path has
traveled at most $4\eta K H$, each interpolated path
in the integral has length at most $6\eta K H$.
For each input the coefficient in the last display
has total variation at most $C\eta K H^2$ times its
initial value, by relative comparison and integration.
After multiplying by $\|z_i\|^2$, the initial sum is
$\operatorname{tr} C_*\le 2\|C_*\|_{\rm op}$. Thus the
matrix condition holds, including if $C_*=0$.
The initial matrix is exactly $C_*$.

If the auxiliary length were to exceed $4\eta K H$,
apply (3) through the first step producing that excess.
Its matrix uses only pre-step vertices before the
excess. The resulting auxiliary length is at most
$\eta(R_I+C'E_I)\le 2\eta K H(1+C'\delta)$, a contradiction
for small $\delta$. This proves (6) throughout.

For sufficiently small $\eta H^2$ ordinary smooth ascent
on $\phi$ gives
\[
       (\phi(p_b)-\phi(a_a))/\eta
          \ge \tfrac12\sum_{k\in I}\|\nabla\phi(p_k)\|^2
          \ge c R_I^2/T-C E_I^2/T
\]
by Cauchy–Schwarz and (6). Concavity gives
$\phi(a_b)-\phi(p_b)\ge\nabla\phi(a_b)\cdot(a_b-p_b)$.
Use (5) and the choice of the right cut. Hence
\[
  (\phi(a_b)-\phi(a_a))/\eta
      \ge c R_I^2/T-C_B\delta\big(Y_I^2/T+
                                  l(i_{\rm right})^2/n_{i_{\rm right}}\big).
                                                                  \tag{7}
\]
Only the terminal perturbation is paid directly in
the objective comparison. This is why (5) suffices
in place of a sum of squared errors at all pre-steps.

## 4. Summed gain

Use the [hidden part of the endpoint calculation](ADAPTIVE-CAP-DRIFT.md#hidden-part)
on exactly these intervals. Its hypotheses are the
endpoint mask frequencies and the relative residual
comparison for $\eta K H^2$ small. On regular rows
it yields, in units of $1/\eta$, a gain at least
$c_B L_j^2/T$ with possible deductions bounded by
$C_B H^2/T$ on short intervals and
$(C_B/N)\sum_{k\in I}a_{j,k}^2R_{j,k}$ otherwise.
Here regular means readouts differing by at most
$\epsilon_0 M_j$ on the interval including endpoints,
as in that proof. On irregular rows replace its
variation bound by $M_j\le\eta R_I/\epsilon_0$.
Both the absolute hidden contribution in those units
and the desired $L_j^2/T$ are then bounded by
$C_B \eta^2 T^2 R_I^2/T$.

Add (7) and sum, using (4). Take $\delta$ small and
$K$ large for these coefficients, then any sufficiently
large $C_0$, then $\eta H^2$ small for all stated
conditions and for absorbing the irregular-row error.
With the same $O(NH^2)$ uncovered charge, this gives
\[
          (G_{\rm end}-G_{\rm start})/\eta
                     \ge c_1 Z-C_1(D/N+NH^2).                 \tag{8}
\]
The constants in (8) are independent of $C_0$ after
these choices. In particular $R_I^2/T+\sum_j L_j^2/T
\ge Y_I^2/(3T)$ since there are two rows.

## 5. Recovering the linear residual charge

We need the following estimate with no $\sum\|g_k\|^2$
on the right:
\[
                         D\le C_2(H^4/\eta+H^2 Z).             \tag{9}
\]
Use (10) of [the adaptive proof](ADAPTIVE-CAP-DRIFT.md#3-a-depth-cutoff-set-by-the-displacement)
with a **constant** $\gamma\in(0,1]$, for instance $1/2$.
That inequality is just the band displacement bound
for any $\eta\le\gamma$. Retain its notation $r_j^\gamma$
for the active residual at heights at least $\gamma|a_j|$.
At each covered interval take $b_j=2B^2\eta L_j$ and
$r_j^*$ the current active residual at heights at least
$b_j$. Every such gate stays active throughout the
interval. Indeed its variation is at most $b_j/2$,
and if $b_j=0$ there is no motion. Hence
$r_j^*\le C S_j/T$. On regular rows we have
$r_j^\gamma\le r_j^*$ by $T\le2N$ and small $\eta N$,
with zero readout steps immaterial. The full charge
of $a_j^2r_j^\gamma$ on an irregular row is at most
$M_j^2T\le C_B(\eta T)^2R_I^2/T$. We also have
\[
      \sum_{\rm covered}\sum_j a_j^2(r_j^*)^2\le C_B Z,\qquad
      \sum_{\rm covered}\sum_j b_j f_j\le C_B\eta N Z .        \tag{10}
\]
For the first bound use $M_j S_j\le C(L_j+\eta T R_I)$.
For the second sum the squares of $L_j$.

Mark a row at a pre-step when a gate contributing to
$r_j^*$ has margin at most one. For every row ever
marked within an interval, $S_j\ge c_B T$: such a gate
stays active and its residual remains comparable to
the one at the mark. It follows that
\[
 \sum_{\rm covered}\sum_{j\ {\rm marked}}
                         (a_j^2+|a_jg_j|)\le C_B Z.            \tag{11}
\]
Indeed on such an interval $M_j T\le C_B Y_I$, so the
charge even over **all** its steps for this row is at
most $M_j^2 T+M_j R_I\le C_B Y_I^2/T$.

At one pre-step take $U=H A$, $E_*=\sum_j b_j f_j$,
$e_*=\sum_j a_j^2(r_j^*)^2$, and
$p_*=\sum_{j\ {\rm marked}}(a_j^2+|a_jg_j|)$.
We claim
\[
   \sum_j\big(a_j^2 r_j^*+\gamma |a_jg_j|\big)
        \le C_3 U a\cdot g+C_4 H^2(p_*+e_*+E_*).              \tag{12}
\]
On unmarked rows all gates counted in $r_j^*$ have
margin greater than one. Their row charge on the left
is at most $2U r_j^*+ b_j f_j$ since $\gamma\le1$.
If there are no marks, $a\cdot g=\sum_i\beta_i m_i
\ge \sum_j r_j^*/2-E_*$. If both rows are marked,
the absolute work and left side are controlled by $p_*$
before multiplying work by $U\le H^2$. If only $l$ is
marked, the other row $j$ gives
\[
             a_jg_j\ge(1-H|a_l|)r_j^*-b_j f_j.
\]
Here all its counted inputs have margin greater than one
from both rows together. In the product with $U$ the
missing contribution costs at most
\[
 U H |a_l| r_j^*
      \le \tfrac12 H^2(a_l^2+A^2(r_j^*)^2)\le C H^2(p_*+e_*).
\]
Thus in all cases $U a\cdot g$ bounds half the sum of
$U r_j^*$ over unmarked rows from below up to the stated
error, proving (12).

Convexity of $\tfrac43 H\|a\|^3$ gives a one-step
increment at least $4\eta U a\cdot g$. Telescope on
the contiguous covered segment, at cost $O(H^4/\eta)$
in (12). Apply (10)–(11) and the band bound. Uncovered
steps cost $O(NH^2)$, and $\eta N\le1$. This proves
(9) with constants independent of $C_0$.

Choose $C_0$ large enough to absorb $C_1C_2 H^2 Z/N$
in (8). The gain is at most $C H^2$ by the cap.
Taking $\eta H^2$ small after this choice, (8) gives
$Z\le C H^2/\eta$, then (9) gives (1). On a capped tail
each surviving row has a positive lower bound on $R_j$
at fixed $H$. Therefore its readout is square summable
and the [finite-endpoint argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
applies.

## 6. Consequence under the Gaussian law

Use the [width-two initial stopping proof](INITIAL-CAP-WIDTH-TWO.md#1-a-forced-escape-alternative-at-any-positive-diversity)
with $D_0=d_0\eta^{-1/2}$ on the initial readout norm
and rectified training gates. Put $M=3(D_0+1)$, with
$K_0=8C_{\rm proj}$ and stopped cap $H=2K_0M$.
Every stopped prefix satisfies (1) on choosing $d_0$
then the upper step bound sufficiently small. The increase
in each imbalance is at most $B^2\eta^2 D\le C\eta H^4$.
Since $\eta H^2$ can be made arbitrarily small with
fixed $K_0$, this is at most $M^2$. The increase in
each hidden squared norm is at most $5M^2$, giving
the required strict height bound by
$C_{\rm proj}(D_0+\sqrt5M)<K_0M$. On the convergent
alternative the limiting step-scaled Gram norm is
at most $\eta H^2/2$, small enough for the
[positive-overlap](NEARLY-SINGULAR-PAIR.md) and
[zero-overlap](DISJOINT-PAIR-SCALES.md) theorems by
one more **fixed** decrease in $d_0$ and then in the
step threshold. No vanishing norm assumption is needed.

Thus for
$(L,\varepsilon)\in\{4\}\times(0,28/55)\cup
\{5\}\times(0,110/239)\cup\{6\}\times(0,16/37)$,
the [initial-cap selection conclusion](INITIAL-CAP-WIDTH-TWO.md#2-an-initial-cap-limit)
holds on this larger event, including almost-sure
stabilization on ever entering it with both units live.
For independent Gaussian initialization with scale
$\sigma>0$, let $P_S$ be the
[positive stopping sum](INITIAL-CAP-WIDTH-TWO.md#3-probability-by-finite-stopping-events)
at the given step. The original Gaussian estimates give
\[
 P_S\le\liminf_k q_\eta(k)\le\limsup_k q_\eta(k)
       \le P_S+(1+2L^2)
                \exp\!\left(-\frac{d_0^2}{2B^2\sigma^2\eta}\right).
\]
The theorem supplies no numerical value of $d_0$.
At any one fixed positive step the uncontrolled mass
is still positive in this bound. The ordinary limit
on full Gaussian support remains unresolved.

## 7. Verification

A separate AI review checked the singular Hessian case,
the auxiliary path length bound, the terminal errors
and the choice of constants. Run
`python -B verify_o8_quadratic_cap.py`. The finite
checks include 180 products of planar contractions with
45,000 updates, 9,600 integrated Hessian comparisons
on actual logistic paths and 160 objective comparisons.
In 49 intervals the initial activation columns were
identical. The tests cover local identities, including
singular cases. They do not establish a universal
numerical threshold or compute an infinite-time limit.
