# O8 — infinite reversals force almost-sure strict alternation

Take the width-one setting of the
[reversal endpoint theorem](REVERSAL-ENDPOINTS.md), with $N=L^2$,
$B=2L+1$, $\omega_{\min}=\varepsilon/L^2$ and
$0<\varepsilon\le1$. Use the sufficiently small steps there, for
example the [effective sufficient conditions](EFFECTIVE-REVERSAL-BLOCKS.md).
Write $Q=Q_\infty$, $D=\eta^2 B^2/4$, $\theta=1/(16N)$.
Use the small-step bounds in the [curvature argument](REVERSAL-CURVATURE-WINDOW.md)
and $\eta\le1/(512B^3)$, so $D<\theta/32$.

**Theorem.** Under any absolutely continuous initial law, almost surely
every infinitely reversing trajectory eventually changes readout sign
at **every** step, and its limit satisfies
\[
           1+\theta/16 < Q \le 2-\eta^2\omega_{\min}^2/16.    \tag{1}
\]
The upper bound is deterministic. The lower exclusion uses volume in
the hidden variables alone, including when a limiting full update
Jacobian is singular. It works with any number of tied training gates.

## 1. Energy about the actual limiting point

Finite-time ties and zero readouts are null by
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md).
On an infinitely reversing trajectory the earlier result gives
$a_i\to0$, $u_i\to u_*$ and
$H(u_*)=0$ for $H(u)=\tfrac12\sum_j\omega_j y_j[u\cdot x_j]_+$.
Set $w_i=u_i-u_*$, $A_i=|a_i|$. On a late tail every occurring mask
$M$ agrees on the strict gates at $u_*$, so
\[
 h_M=\tfrac12\sum_{j\in M}\omega_j y_j x_j,\qquad
 h_{M_i}\cdot w_i=H(u_i),\qquad
 u_{i+1}=u_i+\eta a_i(h_{M_i}+O(A_i)).
\]
The last bound uses bounded hidden parameters and the scalar sigmoid
Lipschitz estimate. Write $a_{i+1}=(1-Q_i)a_i+\eta H(u_i)$ as in
the earlier curvature proof, with $Q_i\to Q$. Direct expansion gives
\[
 \Delta(\|w_i\|^2+a_i^2)
 =(a_i+a_{i+1})^2+
 (2Q-4+\eta^2\|h_{M_i}\|^2+o(1))a_i^2 .                 \tag{2}
\]
Indeed the hidden cross term is $2\eta a_i H(u_i)+o(a_i^2)$.
Every mask is live, and $(0,-1,1)\cdot h_M\ge\omega_{\min}/2$.
If the upper bound in (1) failed, the energy would eventually increase
strictly although it tends to zero.

## 2. Fast decay near curvature one

By the previous window, $Q\ge1-D$. Suppose $Q\le1+\theta/16$.
Use the exact recurrence
\[
 a_{i+2}=(1-r_{i+1})a_{i+1}+(r_i+\delta_i)a_i,
 \quad r_i=Q_i-1,\quad
 \delta_i=\eta(H(u_{i+1})-H(u_i))/a_i,\quad
 \limsup|\delta_i|\le D .
\]
Eventually $|r_i|\le\theta/8$, $|\delta_i|\le\theta/8$. If
$A_{i+1}\ge\theta A_i$, the next readout has the same sign as
$a_{i+1}$ and magnitude at least
$(1-\theta/8-1/4)A_{i+1}>\theta A_{i+1}$. Iteration precludes
infinitely many reversals. Thus on the proposed exceptional tail
\[
 A_{i+1}<\theta A_i,\qquad
 \|u_i-u_*\|\le\eta B A_i/(1-\theta).                     \tag{3}
\]

## 3. Why the fast tail has zero volume

The limit lies on a fixed hyperplane after specifying the strict
active set $J$ at $u_*$: $h_J\cdot u_*=0$. Here $J$ is nonempty
since $Q>0$, and $h_J\ne0$ by the separator. We need only one
such hyperplane, even in the presence of many ties.

About each possible limit choose a bounded open ball in the four
parameters, so every strict training gate keeps its sign. Each
remaining tied normal lies in the two-dimensional plane perpendicular
to the nonzero hidden limit. The strict signs of its dot product
with a varying hidden vector depend only on that vector's projection
to this plane. At most $2N$ strict masks occur in the ball: the
central lines cut the plane into at most twice their number of
sectors, with one mask if no lines occur.

On a fixed mask use the analytic extension, writing the update as
$(a,u)\mapsto(a',U)$. At the center its derivative blocks are
\[
 \begin{pmatrix}
  1-Q &\eta h_M^\top\\
  \eta h_M&I
 \end{pmatrix}.
\]
Here all choices of tied status give the same scalar $Q$ because the
tied gates vanish at the center. Shrink the ball so the two off-diagonal
block norms are at most $1/20$, the upper left block has absolute
value at most $1/4$, and the lower right block differs from $I$ in
operator norm by at most $1/20$, for every relevant extension.
The bounds are strict at the center. By convexity of the ball and
integration of the derivative, for any two states in it with the same
mask and $|\Delta a|\le\|\Delta u\|$ we have
\[
 |\Delta a'|\le(1/4+1/20)\|\Delta u\|,\qquad
 \|\Delta U\|\ge(9/10)\|\Delta u\|.
\]
The differences refer to the two trajectories. In particular the
cone persists for as long as the mask words agree.

Localize by a countable subcover for each $J$, a tail start time, and
a bound on the starting magnitude. Restrict each tail to one ball
containing its limit. At the start of this tail slice by the scalar
readout. For one fixed strict mask word of length $n$,
the map from initial hidden variable to the hidden variable at step
$n$ on this slice is injective with inverse Lipschitz constant at most
$(10/9)^n$, since all initial differences satisfy the cone.
By (3) the terminal hidden variables lie in a bounded ball and within
$C\theta^n$ of the hyperplane $h_J^\perp$, with a common constant
on this localization. Their three-dimensional volume is at most
$C'\theta^n$. Taking the Lipschitz inverse costs at most
$(10/9)^{3n}$ in volume, by the defining covering inequality for
three-dimensional Hausdorff measure. Summing over words bounds the
initial slice volume by
\[
 C'\big[2N\theta(10/9)^3\big]^n\to0 .
\]
The events are measurable by the convergence and countable tail
conditions. Fubini, the countable localization, and absolute
continuity at the tail start prove the claimed nullity.

## 4. The remaining sign patterns

In the remaining interval (1) both coefficients of the exact
two-step recurrence are eventually positive. Two successive readouts
of the same sign would then keep that sign forever. This proves the
alternation assertion.

With several neurons the same deterministic argument applies after
resetting time to a one-live tail. The volume assertion at each
fixed reset also follows by finite-time absolute continuity of the
whole network, taking the marginal in the four live parameters and
then a countable union over possible resets. None of this controls
trajectories with multiple interacting live units.

Strict alternation on an exceptional event need not balance its two
phases in probability. The theorem does not identify an event of
positive probability or establish that its probability is zero.

## 5. Two subsequential limits and a Cesàro limit without sign assumptions

Take $m=1$ and let $X=(1,\lceil L/2\rceil,0)$. For each training input
$x_i$, take both directions of $X\times x_i$. For each resulting ray
$u$ with some strictly active training input put
\[
 T=\sum_{c_i=L}[u\cdot x_i]_+,\qquad
 R=\sum_{c_i<L}y_i[u\cdot x_i]_+.
\]
Require for this assertion that no ray in this list has
$(L-(L-1)\varepsilon)T+\varepsilon R=0$. This is a finite test.
If no ray has $T=R=0$, it excludes only a finite list of rational
diversities. For $L=4$ this list is
\[
 4/11,\quad 16/25,\quad 48/67,\quad 24/29,\quad 13/14.
\]
The exact replay `python -B verify_o8_alternation.py` checks that
no persistent ray occurs for $4\le L\le16$, and that all thirteen
lengths pass at $\varepsilon=1/50$. Persistent rays do occur for
$L=17$, so the test cannot be dropped on the basis of these cases.

On the event of infinite reversals the limiting hidden vector is
nonzero and has some strictly active training input by (1). Almost
surely it has a training tie: otherwise the network converges with
a fixed nonempty mask, a null event by the fixed-mask argument.
Consequently it cannot tie the probe under our test. Indeed that
would make it one of the tested rays and $H(u_*)=0$ would give the
forbidden equation.

Write $p$ for the limiting contribution from eventually fixed signs
in [the all-length probe theorem](PROBE-TIES-ALL-LENGTHS.md).
Let $C_j$ be the event of infinite reversals, $u_*\cdot X>0$, and
eventual positive readouts on indices congruent to $j$ modulo two.
With $q_k=\Pr(f_k(X)>0)$ we have
\[
 \lim_{k\to\infty}q_{2k+j}=p+\Pr(C_j),\qquad
 \lim_{K\to\infty}K^{-1}\sum_{k<K}q_k=
 p+\tfrac12\Pr(C_0\cup C_1).
\]
This follows by eventual strict alternation and dominated convergence
on the two subsequences. In particular, at these parameters the
ordinary limit exists exactly when the two phase masses are equal.
No equality is assumed. The probability formulas above are in terms
of dynamical events, without a general effective evaluation algorithm.
