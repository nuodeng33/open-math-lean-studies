# O8 — a sharper cap estimate with changing training masks

Use the simultaneous logistic update and the setting of
[the polynomial cap estimate](POLYNOMIAL-CAP-DRIFT.md).
At fixed finite width $m$, $L\ge4$ and $0<\varepsilon\le1$,
put $B=2L+1$, $v=(0,-1,1)$,
\[
 \begin{gathered}
 z_{ji}=[u_j\cdot x_i]_+,\quad
 m_i=y_i\sum_j a_j z_{ji},\quad
 \beta_i=\omega_i/(1+\exp m_i),\quad
 R_j=\sum_{i:z_{ji}>0}\beta_i,\\
 g_j=\sum_i y_i\beta_i z_{ji},\qquad
 h_j=\sum_{i:z_{ji}>0}y_i\beta_i x_i,\qquad
 \Delta a_j=\eta g_j,\quad\Delta u_j=\eta a_j h_j .
 \end{gathered}
\]
In particular $1\le y_i v\cdot x_i\le L$ and
$\omega_*=\min_i\omega_i>0$. Assume on a finite segment
of $n$ steps, including both endpoints,
$\|a\|\le H$, $z_{ji}\le H$, $H\ge1$.
Put $Q=\sum_{k<n}\|g_k\|^2$ and
$D=\sum_{k<n,j}a_{j,k}^2R_{j,k}$.

**Theorem.** There are constants depending only on the data
and width such that
\[
     0<\eta H^{10}\le c
       \quad\Longrightarrow\quad
          \eta Q\le C H^2,\qquad \eta D\le C H^6 .            \tag{1}
\]
There is no restriction on negative preactivations, changes
of mask, training deaths or zero readouts. The previous
sufficient power was 38. In particular the growing Gaussian
cap in the width-two selection estimate can use
$d_0\eta^{-1/10}$, giving a tail exponent of order
$\eta^{-1/5}$ as detailed in §5.

The main estimate treats a single row on a short block
of actual iterations. If $S$ is the length of the
normalized hidden path and $T$ its step count, the gain
has a lower bound of order $S^2/T$ up to a uniform
endpoint cost and a squared readout error. The endpoint
cost is independent of the minimum positive residual.
Small residuals are handled by choosing two vertices
with minimum active mass, then using induction on the
remaining mass levels and on the rank of the normals.

## 1. A row on a short interval

Fix one row $j$ and an interval of at most $N$ steps,
where $N\ge1$ and
\[
                              \eta H^2 N\le c_1 .             \tag{2}
\]
Constants $c_1$ and $\epsilon_0$ below can be taken
sufficiently small depending only on the data and width.
Write $M>0$ for the largest pre-step $|a_j|$ on the
interval. In §§1–2 suppose the pre-step readouts of
this row differ from one another by at most $\epsilon_0 M$.
Their common sign is $s$. Use
\[
   w_k=u_{j,k}/(\eta M),\qquad
   b_{ik}=\beta_{i,k}|a_{j,k}|/M,\qquad
   Z_i(w)=[x_i\cdot w]_+,\qquad
   \mathcal A_k=\{i:Z_i(w_k)>0\}.
\]
The last state of the interval contributes a mask but
does not need a readout comparison. The steps satisfy
\[
 \begin{split}
    d_k&=w_{k+1}-w_k=\sum_{i\in\mathcal A_k}s y_i b_{ik}x_i,\\
    s v\cdot d_k&\ge\sum_{i\in\mathcal A_k} b_{ik},\qquad
     \|d_k\|\le B\sum_{i\in\mathcal A_k} b_{ik}\le B .
 \end{split}
\]
Write $S_{a,b}=\sum_{a\le k<b}\|d_k\|$ for the path length.
The norm of the displacement on every subinterval is at
least $\rho S_{a,b}$ with $\rho=1/(\sqrt2 B)$.

At consecutive states every logit changes by at most
$C\eta H^2$ by the simultaneous update and rectifier
Lipschitz bound. The logarithm of a logistic residual
has derivative of magnitude at most one in its margin.
Thus over the interval all residuals individually stay
within factors $\exp(\pm C c_1)$ of their starting values.
Write $\beta_i^0$ for those starting values and set
\[
                  r_k=\sum_{i\in\mathcal A_k}\beta_i^0
\]
at all vertices. This assignment is fixed once even
when taking subintervals. At the pre-steps
$c r_k\le\|d_k\|\le C r_k$ and $R_{j,k}$ is comparable
to $r_k$, with data constants. Also, for consecutive
pre-steps,
\[
  |b_{ik}-b_{i,k-1}|
      \le C\beta_i^0\left(\eta H^2+\frac{\eta}{M}|g_{j,k-1}|\right).
                                                               \tag{3}
\]

For a subinterval $[a,b)$ of $T=b-a>0$ steps abbreviate
$S=S_{a,b}$, $Q_{a,b}=\sum_{a\le k<b}g_{j,k}^2$ and
\[
 \begin{split}
  \mathcal W_{a,b}
     &=\sum_{a\le k<b,i} s y_i b_{ik}
                                    (Z_i(w_{k+1})-Z_i(w_k)),\\
  F(w)&=\sum_i s y_i b_{ia}Z_i(w),\qquad
  h_k^0=\sum_{i\in\mathcal A_k}s y_i b_{ia}x_i .
 \end{split}
\]
Thus $\eta M^2\mathcal W_{a,b}$ is exactly the hidden
gain of this row on that interval, using the pre-step
residual at every update. We have $F(w_k)=h_k^0\cdot w_k$
and
\[
           \|d_k-h_k^0\|\le C(c_1+\epsilon_0)\|d_k\|
                       \qquad(a\le k<b).                      \tag{4}
\]

A useful estimate applies when $r_a,r_b\le r$.
Discrete summation by parts gives
\[
 \begin{split}
 \mathcal W_{a,b}-F(w_b)+F(w_a)
      &=\sum_{a<k<b,i}s y_i(b_{ik}-b_{i,k-1})
                                      (Z_i(w_b)-Z_i(w_k)),\\
 |\mathcal W_{a,b}-F(w_b)+F(w_a)|
      &\le C\eta H^2 S(S+rT)
        +\frac{C\eta}{M} S\sqrt{(S+r^2T)Q_{a,b}} .            \tag{5}
 \end{split}
\]
Indeed a summand can be nonzero only if its gate is
active at $k$ or $b$. On their union the sum of the
$\beta_i^0$ is at most $r_k+r$, and the absolute
gate difference is at most $BS$. Apply (3), using
$\sum r_k\le C S$ and $\sum r_k^2\le C S$ on the
pre-steps. In particular if $r_a=r_b=r$ is the minimum
mass on the interval, then $rT\le C S$. For every
fixed $\mu>0$, taking $c_1$ small enough, (5) gives
\[
 |\mathcal W_{a,b}-F(w_b)+F(w_a)|
              \le\mu S^2/T+C_\mu\eta^2N^2 Q_{a,b}/M^2 .       \tag{6}
\]
For the second term use Young's inequality with
$S/\sqrt T$ and $C\eta\sqrt{T S Q_{a,b}}/M$, then
$S\le B T$.

## 2. Length gain without an inverse minimum mass

**Lemma.** Under the assumptions of §1, every subinterval
satisfies
\[
       \mathcal W_{a,b}
         \ge c_2 S^2/T-C_2-C_2\eta^2N^2 Q_{a,b}/M^2 .         \tag{7}
\]
The constants are uniform in the normalized masses,
the interval length and the cap. The contribution
$S^2/T$ is understood as zero on an empty interval.

Here is the proof. Add $C_\mu\eta^2N^2Q_{a,b}/M^2$ to
$\mathcal W_{a,b}$ and denote this additive quantity
by $G_{a,b}$. The sole use of this adjustment is to
pay for (6) on intervals with minimum mass at both ends.
We choose $\mu$ sufficiently small below.

Let $q\le3$ be a bound on the rank of the normals whose
mask bits change anywhere among the vertices, including
the last. For any interval with such normals let $P$
project on their common kernel. There is a uniform
constant $K$ bounding the distance to this kernel by
$K$ times the largest absolute evaluation by one of
the normals. This follows by taking bases of their
span and using the finite list of possible bases.
For an empty list use $P=I$. The vectors $P h_k^0$
are all identical, say $h$. For the displacement
$D_0=w_b-w_a$, (4) implies
\[
          \|P D_0-T h\|\le C(c_1+\epsilon_0)S .
\]

First take an interval with minimum mass $r$ at both
endpoints. Both $\|h_a^0\|,\|h_b^0\|\le C r$.
If both endpoints are within distance $\xi S$ of
the common kernel, with $\xi>0$ small, we get
$\|P D_0\|\ge(\rho-2\xi)S$. Consequently
\[
  F(w_b)-F(w_a)\ge
      h\cdot P D_0-C r\xi S
      \ge \big((\rho-2\xi)^2-C(c_1+\epsilon_0+\xi)\big) S^2/T .
\]
Here $r\le C S/T$. Fix $\xi,\epsilon_0,c_1$ small
and then $\mu$ small in (6), further reducing $c_1$
if necessary. This gives $G_{a,b}\ge c_* S^2/T$
for a fixed $c_*>0$. On an arbitrary interval with
minimum mass at both endpoints we still have
\[
                          G_{a,b}\ge-C S^2/T .                \tag{8}
\]
Indeed all changing normals vanish somewhere on the
polygonal path, so each has endpoint absolute values
at most $BS$. This bounds each endpoint's distance
to the kernel by $KB S$. Bound the projected part by
$\|h\|S$ and the two endpoint errors by $C r S$.
Use (6) again. This is the bound that allows large
$S$ when $S^2/T$ is small.

For clarity choose strictly decreasing constants
$c_0'>c_1'>c_2'>c_3'>0$ below $c_*$. We prove
\[
                  G_{a,b}\ge c_q' S^2/T-C_{q,p}              \tag{9}
\]
where $p$ bounds the number of distinct mass levels
$r_k$ on the vertices. There are at most $2^{L^2}$
levels, independently of the path, since the weights
$\beta_i^0$ are fixed. Induct first on $q$, then on
$p$, then on the step count at fixed $q,p$. Empty
paths are automatic. At rank zero the kernel is the
whole space and the mass is constant, so the first
bound above applies directly.

At positive rank take the first and last vertices
of the minimum mass. Call the interval between them
the middle interval, possibly empty. The portions
strictly before and after these vertices have one
fewer mass level. Use (9) on them, setting aside
the at most two individual steps connecting them
to the middle interval. Each such step costs only
a constant since $\|d_k\|\le B$ and the absolute
normalized gain is bounded by $B^2$. Thus these
outside pieces, including the connecting steps,
cost at most a fixed constant $C_{\rm out}$ in excess
of their respective target lower bounds with $c_q'$.
It is zero if there are no outside steps.
Whenever adjoining estimates, use
$\sum_i S_i^2/T_i\ge(\sum_i S_i)^2/\sum_i T_i$
on the nonempty pieces.

It remains to handle the middle interval, now denoting
its length and step count by $S,T$. Whenever $S^2/T$
is below a fixed threshold chosen below, (8) suffices
with a fixed additive constant in addition to
$C_{\rm out}$. Otherwise take path pieces at both
ends of this middle interval with lengths between
$\alpha S/2$ and $\alpha S$, where
$0<\alpha\le1/4$ and $KB\alpha\le\xi$.
They exist by first passage as soon as $S\ge2B/\alpha$,
which is ensured by a large threshold on $S^2/T$
since $S/T\le B$.

If both pieces have the full rank of the middle
interval's changing normals, they span that same
space of normals. The two endpoints of the middle
interval are then within $\xi S$ of the kernel
since the evaluations on the corresponding pieces
are bounded by $B\alpha S$. Use the $c_*$ bound.
Otherwise one end piece has rank below $q$.
Apply the lower-rank estimate there with all
$2^{L^2}$ levels allowed. Its surplus over the target
with $c_q'$ is at least
\[
        (c_{q-1}'-c_q')\alpha^2 S^2/(4T)
                                      -C_{q-1,2^{L^2}} .
\]
Take the threshold large enough for this surplus
to cover $C_{\rm out}$. On the remainder of the
middle interval use the shorter-path induction at
the original $q,p$. Its additive cost $C_{q,p}$
is then the only cost left. The threshold depends
only on earlier induction constants. Choose $C_{q,p}$
to cover the bounded-threshold case as well as
$C_{\rm out}$. This completes (9) and proves (7).

## 3. Applying the length bound to actual gate changes

Write $\ell=\omega_* /(1+e)$ and define the deep sum
as in [the cap proof](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights),
\[
 D_*=\sum_{k,j} a_j^2
       \sum_{\substack{i:m_i\le1,\ z_{ji}>0\\z_{ji}\ge\gamma|a_j|}}
                        \beta_i,\qquad 0<\gamma\le1 .
\]
Use a residual threshold $0<t<\ell/8$ and set
$T_0=\lceil C_3 t^{-2}\rceil$, $N=2T_0$ with fixed
large $C_3$. In addition to (2) require
$\eta N\le c_4\gamma$ for a small fixed $c_4$.
Write
\[
       W_{j,k}=a_{j,k}\sum_i y_i\beta_{i,k}
                                        (z_{ji,k+1}-z_{ji,k}).
\]
We claim
\[
 \eta^{-1}\sum_{j,k} W_{j,k}
      \ge c_5 D_* - C_5 t D-C_5\eta^2N^2 Q-C_5 N H^2 .        \tag{10}
\]

Use [the quiet-vertex partition](POLYNOMIAL-CAP-DRIFT.md#3-a-hidden-gain-estimate-with-a-separate-clock-for-each-row)
for each row separately with threshold $t$ and length
$T_0$. A vertex is quiet if $R_j<t$, including the
terminal vertex in the test. Keep intervals between
consecutive quiet vertices at distance at most $T_0$
as short blocks. Divide all longer gaps into long
blocks of length from $T_0$ to $2T_0$ with at most
one quiet pre-step per block. Do this also on any
initial or final portions of length at least $T_0$,
using the same convention if there are no quiet
vertices. Put aside the shorter boundary portions.
These cost $O(N H^2)$ per row, including their
deep contribution, since
$|W_{j,k}|/\eta\le B^2 a_j^2 R_j$.

On a block take $M$ as in §1. Zero $M$ costs nothing.
If two pre-step readouts on that row differ by more
than $\epsilon_0 M$, then
\[
     \sum_{\rm block} a_j^2 R_j\le N M^2
                \le\epsilon_0^{-2}\eta^2 N^2
                                    \sum_{\rm block}g_j^2
\]
by Cauchy–Schwarz. This pays for the possible negative
gain and the desired deep gain. On the remaining
blocks the comparison of §1 holds. If there is a
deep pre-step then the corresponding input has
residual at least $\ell$ there, hence at least
$\ell/2$ at every vertex by (2). It stays active
through the last vertex since the gate variation
is at most $B^2\eta N M$ and its deep value is
at least $\gamma M/2$. Thus short blocks have no
deep pre-steps.

On each remaining long block of $T$ steps,
$S\ge c t(T-1)$ and hence $S^2/T\ge c' t^2 T$
for $T\ge2$. In (7) fix $C_3$ large enough to
absorb the constant cost by half this gain.
If the block has a deep pre-step, then in fact
$S^2/T\ge c'' T$ since the specified input persists.
Multiplication by $M^2$ therefore pays a fixed
positive multiple of its deep sum, with the stated
readout error. All the constants in (7) were
chosen before $C_3$.

On a remaining short block the two endpoint masses
are at most $C t$ under the fixed reference weights.
If $S\ge C_6/t$ for a sufficiently large fixed
$C_6$, then $S^2/T$ again absorbs the constant in
(7) since $T\le T_0$. Otherwise
$S\le C_6/t$, and the frozen potential has
\[
                        F(w_b)-F(w_a)\ge-Ct S ,
\]
since only gates active at one or both ends
contribute, with total frozen weight $O(t)$.
For the first error term in (5) use
$\eta H^2\le C t^2$ and $T\le N=O(t^{-2})$
to bound it by $C t S$. For the second use
\[
  \frac{C\eta}{M} S\sqrt{(S+C t^2 T)Q_{a,b}}
     \le t S+C'\frac{\eta^2}{M^2}\frac{S(S+C t^2 T)}{t}Q_{a,b}
     \le t S+C''\frac{\eta^2 N^2}{M^2}Q_{a,b}.
\]
Here the coefficient of $\eta^2 Q_{a,b}/M^2$ only
needs order $t^{-3}$. Finally
$M^2 S\le C\sum_{\rm block}a_j^2 R_j$ by the
readout comparison. This proves (10) by disjoint
summation on each row.

## 4. Closing the estimates

Use [the truncated readout square and displacement argument](POLYNOMIAL-CAP-DRIFT.md#2-using-a-truncated-readout-square).
It gives data constants $c_0,C_0$ such that with
$\gamma=c_0 H^{-2}$ and $\eta\le\gamma$,
\[
                         D\le C_0 H^4(1/\eta+D_*+Q).          \tag{11}
\]
This part uses no block length or residual threshold.
For $G$ the improvement over logistic loss $\log2$,
the [simultaneous increment estimate](POLYNOMIAL-CAP-DRIFT.md#4-summing-the-simultaneous-steps)
is
\[
        (G_n-G_0)/\eta
       \ge Q+\eta^{-1}\sum_{j,k}W_{j,k}-C\eta H^2(Q+D).
\]
In particular this estimate does not linearize the
rectifier at a switch.

Fix $t=c_7 H^{-4}$ with $c_7>0$ sufficiently small,
after fixing the constants in (10) and (11).
Then $N\le C H^8$. Taking $\eta H^{10}$ sufficiently
small enforces (2), $\eta N\le c_4\gamma$,
$\eta\le\gamma$ and makes $\eta^2N^2$ uniformly small.
The combined coefficient of $D$ is bounded by
$C(t+\eta H^2)$, which times $C_0 H^4$ can be made
arbitrarily small by these successive choices.
Absorbing into $Q+c_5 D_*$ gives
\[
               Q+D_*\le C\big(H^2/\eta+N H^2\big)
                                    \le C' H^2/\eta
\]
using $|G_n-G_0|\le C H^2$. Apply (11) to conclude
(1). On a capped tail the active residual of any
survivor has a positive lower bound depending on
$H$. Thus its readout is square summable and the
[finite-endpoint argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
gives convergence to a finite balanced zero-readout
endpoint for the surviving rows.

## 5. A larger width-two initial rectangle

In [the width-two stopping argument](POLYNOMIAL-CAP-DRIFT.md#5-width-two-and-growing-initial-caps)
take
\[
                 D_0=d_0\eta^{-1/10},\quad
                    \|a_0\|\le D_0,\quad Z_0\le D_0 .
\]
Indeed its stopped calculation uses a cap
$H=6K_0(D_0+1)$ with fixed $K_0$.
Choose $d_0$ sufficiently small and then the step
small to apply (1). The increase in each imbalance
is at most $B^2\eta^2 D\le C\eta H^6=o(1)$.
The active projection and first-stop comparison
therefore apply unchanged. The limiting activation
Gram norm after step scaling on the convergent
alternative is at most $\eta H^2/2=O(\eta^{4/5})$.

Consequently for the same three parameter ranges
\[
 \{4\}\times(0,28/55)\ \cup\
 \{5\}\times(0,110/239)\ \cup\
 \{6\}\times(0,16/37)
\]
the [Gaussian selection inequalities](POLYNOMIAL-CAP-DRIFT.md#6-selection-under-the-original-gaussian-law)
hold with the error
\[
           (1+2L^2)\exp\!\left(
              -\frac{d_0^2}{2 B^2\sigma^2}\eta^{-1/5}\right).
\]
The stopping event itself is unchanged. The new
bound does not imply zero error at fixed step,
nor does it supply a numerical step threshold.
There is still a gap to a step condition controlled
by $\eta H^2$ alone.

## 6. Finite checks

Run `python -B verify_o8_sharper_cap.py`. On prescribed
variable-weight paths the exact checks of summation
by parts and projection passed on 2,240 intervals
covering ranks zero through three, with 828 mask changes
in those paths. The replay also passed 12,282 quiet
partitions and 30 exact comparisons of the powers.
On actual logistic updates of widths one, two and four
the logit and relative residual bounds passed 103,488
input comparisons, with 140 changed gates.
These tests concern local formulas and bookkeeping.
The uniform constants and the rank induction are analytic.
