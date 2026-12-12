# O8 — a single radial drawdown on each selected block

Use [the quadratic block estimate](QUADRATIC-BLOCK-COST.md),
with two infinitely reversing survivors at positive diversity
and no finite-time zero readouts. Use the same $L\ge4$,
$K,T\ge1$, $0<\rho<\omega_*/4$, $\xi>0$ and all notation
there. In particular $A=\|a\|$, $\mathcal E=\sum_i
\omega_i[-m_i]_+$, $\beta_i=\omega_i/(1+\exp m_i)$,
$R_h=\sum_{z_{hi}>0}\beta_i$, $z_{hi}=[u_h\cdot x_i]_+$,
$V=\sum_h a_h^2 R_h/(A^2R)$ with $R$ the active-union
residual, and $j,l$ index the larger and smaller readout
magnitudes. Write
\[
 \begin{split}
 \mathcal X&=\{A\ge M_0,\ Z_->KA,\ W_j>\gamma|a_j|,\,
       \max_h W_h>TA,\ V<\rho,\ 0<\mathcal E\le\xi A^2\},\\
 \mathcal Y&=\mathcal X\cap
   \{z^->\delta |a_l|,\ \|g_k\|^2+\|g_{k+1}\|^2<D_g\mathcal E_k\}.
 \end{split}
\]

**Theorem.** There are $M_0,C,\delta,D_g>0$ and a positive
upper step bound depending
only on the data and the displayed initial choices such
that the following holds on every horizon at any sufficiently
small positive fixed step. Choose disjoint nonempty blocks
$I=[a,b)$ whose pre-steps satisfy $\mathcal X$.
Require $\max_{[a,b]}A\le2\min_{[a,b]}A$ including state
$b$. Write $\mathcal U$ for their union of steps. Then
\[
 \begin{split}
 D_I^{\rm rad}&=\max_{a\le x\le y\le b}(A_x^2-A_y^2),\\
 \max_{k\le n}N_k^2+\sum_{k<n}S_k
 &\le C_{\rm init}+C\eta\sum_I
         \left(D_I^{\rm rad}+\sum_{k\in I}\eta\sum_h a_{h,k}^2R_{h,k}\right)\\
 &\qquad +C\eta^2\sum_{k\notin\mathcal U,\ 0\le k<n}
                                 \mathcal E_k\mathbf 1_{\mathcal Y_k}.
                                                               \tag{1}
 \end{split}
\]
Here $N$ is the joint parameter norm and $S$ sums the
squares of that step's parameter increments. The initial
constant is independent of horizon and block choices.
[Persistence](PERSISTENT-BLOCKS.md) applies to (1) too,
with its new constants, by the same final absorption.

Thus a transfer of squared magnitude between the two
readouts is free in the drawdown term as long as their
sum does not fall. The block conditions and the
off-block tests are the same as in the quadratic estimate,
with constants chosen anew.
Two arguments are needed. Logistic monotonicity controls
large relative rises of a tiny weak readout. For the
remaining small angular changes we compare to a cone
of directions with a moving upper boundary.

## 1. Local budget and radial oscillations

Use [the quadratic clock and band](QUADRATIC-BLOCK-COST.md#2-the-local-clock-and-a-putative-constant-radius)
on no-mark, nonshallow portions of $cM\le A\le DM$,
$0<c<1<D$. Put
\[
 r=a/M,\quad b_{hi}=z_{hi}/M,\quad E=\mathcal E/M^2,
 \quad B=\max_i\|x_i\|,\quad Q=\|r\|^2 .
\]
A special step has $V<\rho$ and $0<E\le\xi Q$.
Let $\mathcal C$ denote special steps and steps with
$E=0$. Use $p=\sum_h r_h^2R_h$ on $\mathcal C$ and
$p=R$ elsewhere, time increment $\eta p$. At every
$\mathcal C$ step the signs are opposite and every
strong-active margin is nonnegative, strictly positive
on special steps. Use the local budget
\[
 \mathcal B=\sum\|\Delta r\|^2+
   \sum_{\rm special,\ undeleted}\eta E+
   \sum_{\rm deleted}\eta p+\sum_I D_I^{\rm rad}/M^2,          \tag{2}
\]
where deleted steps are in the chosen blocks and $I$
uses their actual intersections with the piece.
Test sequences with $\eta\to0$, $M\to\infty$,
duration at most two,
$E_{\rm start}\to0$ and $\mathcal B\to0$.

As before choose $e_*\downarrow0$ slowly enough that
$E_{\rm start}\le e_*$, $\mathcal B\le e_*^2$ and
$1/(e M^2)\le e_*/2$, where $e$ is Euler's number.
The [ordinary-duration argument](GROUPED-DISPLACEMENT.md#3-small-hinge-anchors-without-a-hinge-sum-on-deleted-blocks)
uses the radial drop bound on a deleted intersection
$[x,y)\subset I$. When $E>e_*$ throughout, this gives
\[
        e_*\eta(y-x)\le D_I^{\rm rad}/M^2+
                  \sum_{[x,y)}\|\Delta r\|^2
\]
A block meets at most
two such maximal runs containing an undeleted step.
A maximal run made entirely of deleted steps also has
individual ordinary duration $o(1)$ by this same estimate,
summing over its blocks, each used only once in that
run. Consequently the ordinary comparison from the
preceding anchor $E\le e_*$ gives vanishing readout
oscillation on each such gap, including the last.
No estimate on the sum of their ordinary durations
is needed. The result is
\[
    \sum_{\rm undeleted}\eta E=o(1),\qquad
           Q_t-Q_s\ge-o(1)\quad(s\le t)                       \tag{3}
\]
and preceding anchors uniformly near in clock time
and in readout.

Suppose now that duration lies in $[1,2]$ but the net
change of $Q$ tends to zero. We will derive a contradiction.
The limit radius is a positive constant after subselection.
The [interior comparison](GROUPED-DISPLACEMENT.md#4-strict-gain)
applies since when both magnitudes exceed $d>0$ the
clock has $p\ge\min(1,d^2)R$. Thus one fixed strong
index $j$ has $r_j$ converging uniformly to a nonzero
constant and $r_l\to0$ uniformly. Denote the signs on
anchors and $\mathcal C$ steps by $\sigma_j=-\sigma_l$.
Write
\[
          u=\sigma_j r_j,\quad w=\sigma_l r_l,\quad
          t=|w|,\quad u\to u_*>0 .
\]
These are scalar variables. On $\mathcal C$ we have
$w=t$. Call labels $\sigma_j$ and $-\sigma_j$ respectively
$C$ and $W$. In this orientation a $W$ input contributes
$+\eta\beta_i b_{li}$ to $\Delta w$ and $-\eta\beta_i b_{ji}$
to $\Delta u$. A $C$ input has the reverse signs.

On the full piece and on any shortened local interval,
\[
 \sum_{\rm und}|\Delta Q|+\sum_I \operatorname{osc}_I Q=o(1),
 \qquad
 \sum_{\rm und}\eta\sum_i\beta_i[m_i/M^2]_+=o(1).               \tag{4}
\]
Here and below $\rm und$ means undeleted. Indeed each
undeleted drop is at most $2\eta E$ and each deleted
block's drop at most its normalized radial drawdown.
Thus the sum of positive changes counting each block
as one transition is $o(1)$ as well. Its internal
oscillation is at most the endpoint change plus twice
its drawdown. The positive work statement follows by
the exact radial identity. All shortened statements
use the same argument.

## 2. Local slopes

Pass to limits of the duration, the strong hidden
displacement and the strong gate changes in clock
time as in the quadratic proof. Strong speeds are
bounded, and each strong gate height has a continuous
finite limit or tends uniformly to infinity. Fix an
interior time $s$, a preceding anchor $b$ with time
tending to $s$, and a local interval from $b$ to a
grid endpoint tending to $s+d$ for sufficiently small
fixed $d>0$. All $o(1)$ terms below are first taken
on the sequence at fixed $s,d$.

Let $I_s$ consist of the $W$ inputs whose limiting
strong height at $s$ is positive, including infinity.
Use
\[
 \alpha=\max\left(\{0\}\cup\left\{
       \frac{[u_b b_{ji,b}-e_*/\omega_*]_+}{b_{li,b}}:
                                            i\in I_s\right\}\right).
\]
The [stopping argument](QUADRATIC-BLOCK-COST.md#3-a-local-lower-scale-for-the-weak-amplitude)
uses only the clock, strong convergence and margin signs.
In particular
\[
  0\le\alpha\le t_b=o(1),\qquad
  \alpha\le8t_k\quad(k\in\mathcal C),\qquad
  u_k b_{ji,k}\le16\alpha b_{li,k}\quad(i\in I_s).              \tag{5}
\]
The last inequality holds on all steps. The weighted
weak motion satisfies
$\alpha\sum\|\Delta u_l/M\|\le O(d)+o(1)$ so far.
Here $u_l$ with row subscript denotes the hidden vector.
For $W$ inputs outside $I_s$, $b_{ji,k}\le O(d)+o(1)$.

We need the stronger conclusion
\[
                           \sum\eta t^2 R_l=o(1)               \tag{6}
\]
on the full piece, just as in the quadratic proof.
Only its amplitude partition needs a new argument.
On the local interval write
\[
   a_*=32\alpha,\qquad P_k=a_*^2+[t_k-a_*]_+^2,\qquad
                         F_k=\sqrt{P_k}.
\]
Then $P\ge t^2/2$, $F\le257 t$ on $\mathcal C$, and
\[
                  \sum_{\rm und}[\Delta P]_+\le C d^2+o(1).  \tag{7}
\]
Indeed [the undeleted part of the variation estimate](QUADRATIC-BLOCK-COST.md#4-variation-after-truncation-and-deletion)
uses only (4)–(5) and squared jumps. A positive weak
contribution at $t>32\alpha$ is at most twice the
positive margin on $I_s$, or bounded by positive work
plus an $O(d)+o(1)$ strong height on newly opened $W$
inputs. Their integrated strong residual costs $O(d)+o(1)$.

## 3. A large relative rise of the weak row

We show that a rise of $F$ from $F_a$ to
$F_b\ge K_0 F_a$, for a sufficiently large fixed
$K_0$, costs
\[
 F_b^2\le C\left(
   \sum\|\Delta r\|^2+
   \sum_{\rm und}(|\Delta Q|+[\Delta P]_+)+
   \sum_I\operatorname{osc}_I Q+
   P_D+\sqrt{P_D(G+W_0)}\right),                              \tag{8}
\]
where this use of $a,b$ denotes any two states of
the local interval. All sums use $[a,b)$ and its
actual block intersections. Put
\[
   P_D=\sum_{\rm deleted}\eta p,\qquad
       G=\sum\eta R_j,\qquad W_0=\sum\eta t^2R_l .
\]
Both $G$ and $W_0$ are bounded by a constant times the
clock duration since $u$ is bounded below. The estimate
is uniform for sufficiently late members of the
sequence, and constants can be taken independent of
small $d$. We can allow a fixed small right neighborhood
from §2 also when taking shorter intervals within it.

Suppose the right side without its constant is $o(H^2)$,
where $H=F_b/8$. A contradiction for fixed large $K_0$
will give the asserted estimate. We have
$a_*\le8H/K_0$, $t_a\le8\sqrt2 H/K_0$ and $t_b\ge7H$.
Jumps are $o(H)$. Go to the first state with $t\ge4H$,
with entering pre-step $y$. Start at $x$ just after
the last state with $t<H$ before this crossing, and
end the early part at the first state $e$ thereafter
with $t\ge2H$. Thus $t_x=(1+o(1))H$, $t_e=(2+o(1))H$
and $t_y=(4+o(1))H$. The whole crossing from $x$ has
$t$ between $H$ and $5H$ and one weak sign. On $[x,e)$
the sum of the positive changes of $t^2$ on undeleted
steps is $o(H^2)$ by the corresponding term for $P$.
Indeed on that range
$t\mapsto a_*^2+(t-a_*)^2$ as a function of $t^2$
has derivative at least $1/2$. Thus the early part
includes a deleted step, and the weak sign throughout
is the prescribed one. In particular $\Delta w_y>0$.

For every early deleted pre-step $k$, $u_k\ge u_y$.
Indeed the oscillation of $Q$ through the crossing is $o(H^2)$
by the assumed bounds, and $t_y^2-t_k^2\ge 8H^2$
for sufficiently late members. From $k$ through $y$
the height changes on $j,l$ are bounded respectively
by $C G$ and $C W_0/H$, using $t\ge H$.
Put $L_0=G+W_0$. For every input
\[
 (t_y b_{li,y}-u_y b_{ji,y})-
 (t_k b_{li,k}-u_k b_{ji,k})
                \ge H b_{li,k}-C_1 L_0.                    \tag{9}
\]
This is the change of normalized margin at a $W$ input
and its negative at a $C$ input.

Let $\mathcal H_k$ be the $W$ inputs with
$H b_{li,k}\ge 2 C_1 L_0+4/M^2$.
These inputs have nonnegative margins at $k$ whether
or not the strong gate is active. By (9) the raw margin rises
by at least four. Hence
$\beta_{i,y}\le\beta_{i,k}/2$ there. On all inputs
with $H b_{li,k}\ge C_1 L_0$ the residual comparison
favors the oriented weak derivative at $k$ over the one
at $y$, since $\beta$ decreases with margin. Use
$|b_{li,y}-b_{li,k}|\le C W_0/H$ and bound smaller
heights directly. This proves
\[
 \Delta w_k/\eta\ \ge\ \Delta w_y/\eta+
             \tfrac12\sum_{i\in\mathcal H_k}\beta_{i,k}b_{li,k}
                        - C L_0/H .                          \tag{10}
\]
All gates here are rectified, so openings and closings
need no exception. The sum of the input weights is one.

The only adverse contributions to $\Delta u_k$ are
from $W$. For $i\in\mathcal H_k\cap I_s$ use (5).
Outside $I_s$ the strong height is bounded, and on
$W$ inputs outside $\mathcal H_k$ we have
$u_k b_{ji,k}\le t_k b_{li,k}\le C(L_0+1/M^2)$
by nonnegative margin. As $L_0$ is bounded, (10) gives
\[
 \begin{split}
       [-\Delta u_k]_+
        &\le C\alpha [\Delta w_k]_+
                    +C\eta(\alpha L_0/H+R_{j,k}),\\
       [-\Delta(t^2)_k]_+&\le C\eta L_0 .                     \tag{11}
 \end{split}
\]
Here $\Delta(t^2)_k=t_{k+1}^2-t_k^2$.
The second bound uses $\Delta w_y>0$ and $t_k\le2H$.
The constants in (11) are independent of $K_0$.

On early deleted steps $\sum\eta\le 2P_D/(\omega_*H^2)$
since $R_l\ge\omega_*/2$. Also
$\sum_{\rm deleted}\eta R_j\le C P_D$.
The total negative variation of $t^2$ on these steps is
therefore $o(H^2)$, using $P_D L_0=o(H^4)$.
The signed sum of $\Delta Q$ on them is $o(H^2)$
by telescoping on each deleted intersection. If $X$
is their total positive variation of $t^2$, use
$\Delta(t^2)\le\Delta Q+2u[-\Delta u]_+$
and $[\Delta w]_+\le[\Delta(t^2)]_+/(2H)$ to get
\[
                         X\le C(\alpha/H)X+o(H^2).
\]
Choose $K_0$ large enough once to absorb, by
$\alpha/H\le1/(4K_0)$. The rise to $e$ is now
impossible. This proves (8). In particular we did
not need an upper bound on the total variation of the
radius inside a block.

## 4. Coarse scales with few resets

Keep the endpoints and one minimum of $F$ on each
deleted intersection, discarding its other interior
states. Keep every other state. On this ordered list
start at its first value $H_1=F_{\rm first}$. Change
from $H_i$ to the actual value $H_{i+1}$ at the first
subsequent retained state outside
$[H_i/K_0,K_0 H_i]$, continuing until none remains.
This construction includes jumps over many scales.
We have
\[
                            \sum_i H_i^2\le C d^2+o(1).        \tag{12}
\]
Indeed (8) pays $H_{i+1}^2$ on upward changes. The
tested intervals have disjoint step sets, and each
deleted intersection meets at most two of them
because it has only one retained interior state.
Thus (4), (7), (2) and Cauchy–Schwarz give the bound
on the upward sum, using
$\sum\sqrt{P_D(G+W_0)}\le
\sqrt{\sum P_D\sum(G+W_0)}=o(1)$.
Downward changes between rises sum geometrically in
square, and $H_1^2=o(1)$.

Use the current scale $h=H_i$ at retained states.
Between consecutive retained states inside a deleted
block use the smaller of their assigned scales.
Then
\[
 \operatorname{Var}(h^2)\le C d^2+o(1),\qquad
 h\le K_0 F,\qquad F\le K_0 h\quad\text{on undeleted steps}.
\]
The middle upper bound holds everywhere since each
discarded gap has a minimum at one endpoint. The
interpolation costs only the variation of the retained
values. This gives exactly the comparisons needed by
[the weighted movement estimate](QUADRATIC-BLOCK-COST.md#1-a-finite-estimate-for-movement-near-gate-ties).
On $\mathcal C$ we have $h\le257 K_0 t$,
while on undeleted steps $t\le\sqrt2 K_0 h$.
Repeat [its application to the weak row](QUADRATIC-BLOCK-COST.md#5-vanishing-of-the-weak-quadratic-cost)
using (3)–(4) for the absolute weak-exclusive work
and (2) on deleted steps. This bounds the local
$\sum\eta t^2R_l$ by $C d^2+o(1)$. The bounded
density $t^2 R_l/p$ therefore has zero weak limit
by differentiation, proving (6). In particular
\[
                        \alpha\sum\|\Delta u_l/M\|=o(1)       \tag{13}
\]
on the local interval by (5) on $\mathcal C$ and the
ordinary residual clock on its complement.

## 5. A moving cone of feasible slopes

Still on the local interval let $J_s$ consist of the
$C$ inputs with strictly positive limiting strong height
at $s$, allowing infinity. Shrink the fixed neighborhood
if necessary so all these gates are active throughout,
by the strong speed bound and finiteness. Choose any
fixed $0<\epsilon<1$, to be taken to zero after the
sequence limit. Set
\[
 \lambda=\alpha/u_b,\qquad
 H_k^{-1}=\max\left(\{1\}\cup
           \left\{\frac{b_{li,k}}{b_{ji,b}+\epsilon}:
                                      i\in J_s\right\}\right).
\]
The lower slope $\lambda$ is fixed. The upper
slope uses **current weak heights** with **anchor
strong heights**. For sufficiently late members
$0\le\lambda\le H_k\le1$ throughout the interval.
Indeed on **all** $C$ inputs the anchor and $\alpha\le t_b$
give $\lambda b_{li,b}\le b_{ji,b}+e_*/(\omega_* u_b)$.
Then use (13). In full, throughout the local interval,
\[
       \lambda b_{li,k}\le b_{ji,b}+o(1)\quad(C),\qquad
       \lambda b_{li,k}\ge b_{ji,b}-o(1)\quad(W).              \tag{14}
\]
For the second inequality use the defining maximum on
$I_s$ and (13). The
other $W$ inputs have anchor strong height $o(1)$.

Define
\[
       \Phi_k(u,w)=\max_{\lambda\le m\le H_k}
                                  \frac{u+mw}{\sqrt{1+m^2}}.
\]
The maximizing slope is $w/u$ clipped to this interval,
since $u$ stays bounded below. Both $w$ and $\lambda$
tend uniformly to zero, so this slope does too.
The change of the upper bound at the updated state
satisfies
\[
 \sum_k|\Phi_{k+1}(u_{k+1},w_{k+1})
                  -\Phi_k(u_{k+1},w_{k+1})|=o(1).             \tag{15}
\]
Indeed $|\Delta(1/H_k)|\le C\eta t_k R_{l,k}/\epsilon$.
A nonzero change requires
$\min(H_k,H_{k+1})\le t_{k+1}/u_{k+1}$. Use
$|\Delta H_k|=H_kH_{k+1}|\Delta(1/H_k)|$,
bounded derivatives in the slope and
$\sum\eta t_k t_{k+1}R_{l,k}=o(1)$ by (6) and the
squared jump budget. The same estimate holds for any
positive upper-cap deficit at a test angle of slope
at most $t_{k+1}/u_{k+1}$ and bounded radius.

At a deleted pre-step set $v_k=t_k/u_k$. We claim
\[
 \begin{split}
    (1-H_k/v_k)_+[-\Delta u_k]_+&\le C\eta R_{j,k},\\
    (\lambda/v_k-1)_+[\Delta u_k]_+&\le C\eta R_{j,k}.          \tag{16}
 \end{split}
\]
They do not require a bound on any maximal gate.
In proving them write $\mu_i=m_i/M^2$.
For any strong-active witness $i_0$ with
$0\le\mu_{i_0}\le C_0$, and any other strong-active
input $i$ at this step,
\[
                   \beta_i\mu_i\le C R_j .                    \tag{17}
\]
Indeed $\mu_i\ge0$ and
$\beta_i/\beta_{i_0}\le(2/\omega_*)
 \exp(-M^2(\mu_i-\mu_{i_0}))$ when $\mu_i\ge\mu_{i_0}$.
Use the bounded threshold directly below it.
The constant is uniform for $M\ge1$.

If $v_k>H_k$, the cap is attained by some input
in $J_s$, since $v_k=o(1)$. This input is strong-active
and $v_k b_{li,k}>b_{ji,b}+\epsilon$.
Thus it witnesses (17), since
$\mu_i\le u_k|b_{ji,k}-b_{ji,b}|$ and strong height
changes are bounded. On each strong-active $W$ input,
suppressing the step index,
\[
      (1-H/v)b_{ji}
         = b_{ji}-H b_{li}+(H/v)\mu_i/u
                                     \le O(1)+\mu_i/u
\]
by (14) and $H\ge\lambda$. Summing with $\eta\beta_i$
proves the first inequality in (16).

If $v_k<\lambda$, the binding $W$ input in $\alpha$
has positive limiting strong height and is active
throughout this neighborhood. There
$\lambda b_{li,k}\le b_{ji,b}+o(1)$ by (13), so
$\mu_i=u_k(v_k b_{li,k}-b_{ji,k})$ is bounded above.
On every strong-active $C$ input
\[
      (\lambda/v-1)b_{ji}
       =\lambda b_{li}-b_{ji}+(\lambda/v)\mu_i/u
                                        \le O(1)+C\mu_i
\]
by (14) and $\lambda/v\le C$ from (5). Apply (17)
to prove the second inequality. These are the only
adverse signs in (16).

## 6. Paying for the angular change of a deleted intersection

We show
\[
          \sum_{I=[x,y)}
          \big(\Phi_y(u_y,w_y)-\Phi_x(u_x,w_x)\big)\ge-o(1)     \tag{18}
\]
on the local interval. Radial oscillation inside $I$
can occur many times. We use two fixed radii, one on
each side of its range, to avoid a total variation
assumption.

For $w\ge0$, decompose $\sqrt Q-\Phi$ into two
nonnegative parts. For a trial squared radius $P$,
let $v(P,u)=\sqrt{P-u^2}/u$ when $P\ge u^2$.
The upper deficit $D^+(P,u,H)$ is zero if $P\le u^2$
or $v(P,u)\le H$, and otherwise equals
\[
            \sqrt P-\frac{u+H\sqrt{P-u^2}}{\sqrt{1+H^2}} .
\]
The lower deficit $D^-(P,u,\lambda)$ is defined for
$P\ge u^2$ and is zero if $v(P,u)\ge\lambda$, with
the same formula using $\lambda$ otherwise. For actual
$P=Q$ and $w\ge0$ at most one deficit is nonzero and
their sum is exactly $\sqrt Q-\Phi$.

Write $O_I=\operatorname{osc}_I Q$, including the end
state, and choose
\[
       P_+=\min_I Q-K O_I,\qquad P_-=\max_I Q+K O_I
\]
for a sufficiently large fixed $K$ in this argument only.
These remain in a compact positive interval by (4).
Use $P_+$ in the upper deficit and $P_-$ in the lower.
At the initial and final states the replacement error
in the sum of the deficits is at most
\[
                     C O_I + C\|\Delta r_{y-1}\|^2 .          \tag{19}
\]
For the upper deficit its derivative in $P$ is bounded
on the active region since $H/\sqrt{P-u^2}\le1/u$.
For the lower deficit use $\lambda\le C t$ by (5)
at the first state and at all pre-steps. At the final
state this bound with twice the constant still suffices
when $w_y\ge0$, since $P$ is only increased in that
deficit. If the comparison fails there, $t_y$ and
$\lambda$ are both $O(|\Delta w_{y-1}|)$.
The same is true if $w_y<0$ since $w_{y-1}>0$.
In these cases the actual deficit is $O((t_y+\lambda)^2)$
by comparison with slope $\lambda$. The two trial deficits
are at most $C(t_y^2+\lambda^2)$ as well, since the upper
one decreases with decreasing $P$ and the lower one
decreases with increasing $P$. This proves (19).

At a fixed upper slope $H$ the upper deficit as a
function of $u$ has nonpositive derivative of magnitude
\[
           (1-H/v(P_+,u))_+/\sqrt{1+H^2}
\]
on its domain of positive values, and is flat elsewhere.
The lower deficit has nonnegative derivative
$(\lambda/v(P_-,u)-1)_+/\sqrt{1+\lambda^2}$.
The derivatives are nondecreasing in $u$ wherever used.
Thus on a decreasing $u$ step the upper increase is
bounded by the corresponding magnitude at the new $u$
times $|\Delta u|$, keeping $H=H_k$ fixed. On an increasing
$u$ step use the analogous endpoint bound for the lower
deficit. If the lower endpoint has $t_{k+1}$ too small
for $\lambda\le 2C t_{k+1}$ with $C$ the pre-step
constant above, simply bound the lower increase by
$C'\lambda^2\le C''|\Delta w_k|^2$ as in (19).

We detail why these two bounds give, respectively,
\[
  (1-H_k/v_k)_+[-\Delta u_k]_+ + C\|\Delta r_k\|^2,\qquad
  (\lambda/v_k-1)_+[\Delta u_k]_+ + C\|\Delta r_k\|^2 .        \tag{20}
\]
First fix a large data constant $C_1$ depending on
the positive bounds for $u,Q$. If
$|\Delta u|\le C_1 O_I$, take $K$ large enough that
\[
           P_+/u_{k+1}^2\le Q_k/u_k^2
                     \le P_-/u_{k+1}^2 .
\]
This follows from the uniform bound on the derivative
of $1/u^2$ and the slack $K O_I$. The trial endpoint
slope then gives a derivative no worse than the actual
pre-step slope in each adverse direction. Otherwise
choose $C_1$ large enough that
\[
             |\Delta u|\le C(t_k+t_{k+1})|t_{k+1}-t_k|
\]
by $|\Delta Q|\le O_I$ and $Q=u^2+t^2$.
In this case the trial derivative at the endpoint
is at most its counterpart using $t_{k+1}/u_{k+1}$
by the directions of the two radius changes.
Replacing that actual endpoint slope by $v_k$ increases
the required bound on the derivative magnitude by at most
\[
              C\left(|\Delta u|+
                       \frac{|t_{k+1}-t_k|}{\max(t_{k+1},t_k)}
                \right).
\]
Indeed the two positive parts in (20) have this
relative modulus, since $\lambda/v$ is bounded at both
ends for the lower one. For the upper one use directly
$|(1-H/v)_+-(1-H/v')_+|\le |v-v'|/\max(v,v')$
for positive slopes, with the value zero at zero.
Multiplication by $|\Delta u|$ gives the squared
jump error. This proves (20), including a zero
oscillation interval.

The upper slope changes after each such comparison
are paid by (15) since the upper trial slope
$v(P_+,u_{k+1})$, when defined, is at most
$t_{k+1}/u_{k+1}$. Summing (20), the adverse angular
costs vanish by (16), the strong speed bound and
$\sum_{\rm deleted}\eta p=o(1)$. The endpoint errors
and possible radial losses in (18) vanish by (4),
(19) and the squared jump bound. This proves (18).

## 7. Strict gain and the global estimate

Use the retained inputs of
[the strong comparison](QUADRATIC-BLOCK-COST.md#6-strong-motion-and-strict-gain)
on undeleted steps, namely all active inputs except
weak-exclusive ones on $\mathcal C$. Their total
density divided by $p$ is bounded. Use weak limits
$\lambda_i$ for these densities, zero on deleted steps,
and let $B_{ji}$ be the limiting strong gate changes.
The letter $\lambda_i$ here denotes a density, distinct
from the lower slope $\lambda$.

Choose $s$ also to be a differentiability point of
all finite limiting strong heights. At each undeleted
pre-step use the maximizing slope
$m$ of $\Phi_k$ to bound its increment from below,
paying (15) for the subsequent cap change. Pair the
readout update with $(1,m)/\sqrt{1+m^2}$ in the
oriented coordinates. On every retained $W$ input
and every retained input in $J_s$,
\[
  \sigma_j y_i(b_{ji,k}-m b_{li,k})
       \ge \sigma_j y_i(b_{ji,k}-b_{ji,b})
                                      -\epsilon-o(1)
\]
by (14) and $m\le H_k$.

For a retained $C$ input outside $J_s$ the nonnegative
limiting strong height is zero at $s$, so its derivative
there is zero. There is a function $\chi_s(d)=o(d)$
as $d\downarrow0$, independent of $\epsilon$, such that
$b_{ji,k}\le\chi_s(d)+o(1)$ on the local interval
for all such inputs. If $m=\lambda$, (14) gives the
same projection inequality without $\epsilon$. Otherwise
$m\le w_k/u_k$ by the maximizing rule, so
\[
 b_{ji,k}-m b_{li,k}\ge \frac{m_{i,k}}{M^2 u_k}
       \ge b_{ji,k}-b_{ji,b}-\chi_s(d)-o(1)
                        -\frac{[-m_{i,k}]_+}{M^2 u_k} .
\]
Here $m_{i,k}$ is the actual signed margin. The last
error costs $o(1)$ integrated against $\eta\beta_{i,k}$
by (3). This explains why no upper slope constraints
from gates approaching zero at $s$ are needed.

On an omitted weak-exclusive input $m\le C t_k$
by (5) and the maximizing rule.
Thus its adverse contribution is paid by (3).
Now $\Phi$ has the same constant limit as $u$,
$m\to0$ uniformly and the integrated retained
mass is $O(d)+o(1)$. Sum, use (18), and take the limit
first at fixed $\epsilon$ and then as $\epsilon\downarrow0$.
The result is
\[
    C d\,\chi_s(d)\ge\int_s^{s+d}\sum_i\lambda_i(z)\sigma_j y_i
                      (B_{ji}(z)-B_{ji}(s))\,dz .             \tag{21}
\]
The density limits and the local neighborhood used
here were chosen independently of $\epsilon$.

Multiply by $u_*>0$. At common Lebesgue and
differentiability points divide by $d^2/2$ and let
$d\downarrow0$. The left side tends to zero.
Since all active
strong inputs are retained on undeleted steps, the
right side after multiplication and differentiation
is the squared speed of the limiting strong hidden
displacement. At a limiting gate tie the strong
preactivation and its positive part have zero derivative
almost everywhere there, justifying the identity for
either mask. The strong increments on deleted steps
have vanishing total length by (2). Hence this limiting
velocity is zero. But (6) implies that $\sum\eta R_j$
is bounded below on a duration of at least one. On
$\mathcal C$ use the quadratic clock, and off it
with $V\ge\rho$ use $\rho c^2p\le u^2 R_j+t^2 R_l$.
The other steps have $E>\xi c^2$ and vanish in
duration by (3). The signed strong separator then
forces positive displacement, a contradiction.
This proves strict gain.

Apply [the quadratic restart, endpoint and level argument](QUADRATIC-BLOCK-COST.md#7-from-the-local-estimate-to-2)
with (2). In particular the radial drawdown decreases
under restriction and can be charged half to each
extreme pre-step. A band entirely inside one block
uses only the quadratic running sum. The off-block
height omission still costs at most
$2\delta p/\omega_*$ in normalized hinge per step.
First take a common coarse restart threshold by
contradiction with the budget tending to zero.
For the finite chain and late-start contradictions
let the height threshold $\delta$, step and relative
budgets tend to zero, keeping $\xi>0$ fixed. This
is the same
[finite choice of thresholds](EXCLUSIVE-HEIGHT-TEST.md#2-fixing-the-threshold-and-removing-large-gradients)
since the level factor and finite chain bounds are
independent of the height cutoff. It yields a fixed
positive $\delta$ before the final summation.
The gradient absorption and prefix truncation are
unchanged. This proves (1).

Run `python -B verify_o8_radial_blocks.py` for the finite
algebra checks. These do not certify the compactness
arguments or numerical thresholds. This reduction
does not prove convergence on every path. Radial
drops themselves, the unabsorbed residual terms and
the steps outside the selected blocks still require
control.
