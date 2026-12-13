# O8 — one recurring gate with opposite strict projections

This extends
[the single-tie argument, §4](SINGLE-TIE-AND-PERSISTENT-RAY.md#4-opposite-gate-slopes)
to arbitrary inner product of the two gradients. For the
unequal neutral case we count **changes** in the paired mask
word. We need no a priori bound on either individual frequency.

## 1. Hypotheses and conclusion

Use the one-live endpoint and alternation hypotheses of
[the local equations](SINGLE-TIE-AND-PERSISTENT-RAY.md#1-local-equations).
In particular the trajectory converges to $(0,u_*)$ with
$u_*\ne0$, its readouts alternate strictly on a tail, and
there are no finite-time readout zeros or gate ties. Exactly
one training gate $X$ is assumed recurrent. All other mask bits
are fixed on this tail, including any other limiting ties.
Orient by reversing all labels and the readout together if
necessary, so that $X$ has positive label. The oriented
readout is denoted $a$ and the oriented labels $y_i$.
Let
\[
\begin{gathered}
 H(u)=\tfrac12\sum_i\omega_i y_i[u\cdot x_i]_+,\qquad
 w=u-u_*,\qquad z=X\cdot w=X\cdot u,\\
 k_i=\tfrac12\sum_{j\in M_i}\omega_j y_j x_j,\quad
 K_i=\|k_i\|^2,\quad c_i=X\cdot k_i,\qquad
 k_1=k_0+\tau X,\qquad c_0<0<c_1 .
\end{gathered}
\]
Here $M_0,M_1$ are the masks with $X$ off and on respectively
and $\tau=\omega_X/2>0$. We have $H(u_*)=0$ and
$k_i\cdot u_*=0$ for both masks. They are nonempty, and
$k_0,k_1$ are independent. Indeed the oriented separator
has strictly positive inner product with each gradient, so
opposite projections onto $X$ preclude collinearity.
Put
\[
 h=k_i-\frac{c_i}{\|X\|^2}X,\qquad b=\|h\|^2>0,\qquad
 Y=h\cdot w,\qquad H(u)=Y+\frac{c_i z}{\|X\|^2}
 \quad\text{on side }i .
\]
The vector $h$ is common to both sides and $H(u)\ge Y$.
Write
\[
 Q=\frac{\eta}{4}\sum_j\omega_j [u_*\cdot x_j]_+^2,\qquad
 q=Q-1\ge q_*>0,\qquad
 \kappa=2-Q>0,\qquad
 \lambda_i=\eta^2 K_i-2\kappa .
\]
The curvature bounds here are those supplied on the relevant
tail by [alternation and fast-limit exclusion](ALTERNATION-AND-NULL-FAST-LIMITS.md).
Use a sufficiently small fixed step depending only on the
data. In addition to the cited step restrictions we can
take $\eta^2\max_i K_i<\min(1/2,q_*/4)$.
All subsequent tail bounds may depend on the fixed limit
and step. Label the two sides $L,U$ in order of nondecreasing
$K_i$, breaking ties arbitrarily.

**Theorem.** If $\lambda_L\ne0$, recurrent changes of the
tie are impossible. If $\lambda_L=0<\lambda_U$, trajectories
with recurrent changes have Lebesgue-null basin. In the
latter case recurrence is deterministically impossible under
the additional condition $\Lambda_L>0$ defined in §4.
There is no condition on the sign of $k_0\cdot k_1$.
The case $\lambda_0=\lambda_1=0$ is outside this theorem.

## 2. Pair equations and the sign at a crossing

Use $P>0$ at the start of a pair, $-N<0$ at its middle,
$d=P-N$, and $x=d/P$. Subscript $+$ denotes the next
positive start. By the
[single-step ratio bounds](SINGLE-TIE-AND-PERSISTENT-RAY.md#ratios-of-successive-amplitudes),
successive magnitudes and successive $P$'s have ratios
bounded above and bounded away from zero. In particular
$x$ is bounded and $x<1$. Since the positive step moves
the tied gate by $\eta P(c_i+O(P))$ away from zero, both
pre-steps have the same mask $M_i$. The local Taylor
expansions give
\[
\begin{split}
 w_+-w &=\eta d\, k_i-\eta(P^2+N^2)(V+o(1)),\qquad
 V=\tfrac14\sum_j\omega_j [u_*\cdot x_j]_+ x_j,\\
 d &=(\kappa+o(1))P+\eta H(u),\\
 P_+ &=(1+\lambda_i)P+\kappa d+o(P),\\
 d_+ &=(1+\kappa^2+\eta^2 B_i)d+\kappa\lambda_i P+o(P).
                                                               \tag{1}
\end{split}
\]
Here $B_i=\bar k\cdot k_i$, with $\bar k$ the mean gradient
of $H$ on the straight segment between the positive starts.
This follows by subtracting the two start equations for
$d$ and using the change of $H$. A crossing may give
$B_i<0$. What is uniform on **all** pairs is
\[
       \tfrac12<1+\kappa^2+\eta^2 B_i\le 3,                    \tag{2}
\]
by Cauchy–Schwarz. At a change of side the first line of
(1) gives
\[
               d\le O(P^2),\qquad |z|\le C(|d|+P^2).         \tag{3}
\]
In particular an exit from a side with $\lambda_i<0$
gives $x_+\le-\delta$ for some fixed $\delta>0$ on a late
tail. This uses the upper bound in (2) for the positive
part of $d$, the lower bound for the negative part, and
the upper bound for $P_+/P$.

On any pair with no side change, $B_i=K_i$ and
\[
 \frac{d_+-xP_+}{P}
        =\kappa[(2+\kappa)x-x^2+\lambda_i]+o(1).             \tag{4}
\]
Thus if $\lambda_i\le0$ a negative ratio bounded away
from zero stays at least that far below zero until the
crossing pre-step. If $\lambda_i\ge0$, a sufficiently
late $x\ge\delta>0$ would preclude all later crossings.
Indeed (3) excludes the current change, and (4) gives
a fixed positive increase of the ratio while $\delta\le
x<1$. We will use this for any fixed positive $\delta$.

## 3. The cases with nonzero smaller exponent

If $\lambda_L>0$, on either step in mask $M_i$ the
single-step identity is
\[
 \Delta(\|w\|^2+a^2)=(a+a')^2+(\lambda_i+o(1))a^2 .
\]
It follows by expanding the squares with
$a'=-(q+o(1))a+\eta H(u)$ and
$\Delta u=\eta a k_i+O(a^2)$. This contradicts
convergence to zero of the nonnegative left-hand
potential.

Suppose $\lambda_L<0$ and $\lambda_U\le0$.
Under recurrence, after every late exit from $L$ we
have $x\le-\delta$ at entry to $U$. By (4) this
persists through the last pre-step pair of that run,
also when there is just one pair. On its exit, (1)–(2)
and $\lambda_U\le0$ give $x_+\le-\delta'$ for a fixed
$\delta'>0$. This in turn persists on $L$ up to the
next exit, where the original bound is restored.
We never require that the magnitude of a negative
ratio increase **at** a crossing. Every sufficiently
late pair now has $d\le-cP$ for some $c>0$.
But $Y\le H(u)<0$ there by (1), while
\[
                        Y_+-Y=\eta b d+O(P^2)                 \tag{5}
\]
is strictly negative. This is inconsistent with $Y\to0$.

Suppose next that $\lambda_L<0<\lambda_U$.
Here we use estimates on complete runs. Every late $U$ run starts
with $x\le-\delta$. If $d\ge0$ on $U$, equations
(1)–(2) give $x_+\ge\delta_1>0$ for some fixed
$\delta_1$. By (4) and (3) this is impossible if
the next pair is also on $U$. Hence the only possible
nonnegative $d$ is on the exit pair, where it is
$O(P^2)$. Moreover, either its last ratio is bounded
away from zero on the negative side or the preceding
ratio in that run is. In detail, if the last ratio
is greater than $-\delta_2$ for a sufficiently small
$\delta_2<\delta$, the run has at least two pairs.
For its penultimate pair the last line of (1) gives
\[
 (1+\kappa^2+\eta^2 K_U)d_{\rm prev}
 \le -\kappa\lambda_U P_{\rm prev}/2
\]
eventually. Here $\delta_2$ is chosen using the upper
bound on $P_{\rm last}/P_{\rm prev}$. Thus
\[
 \sum_{\text{one }U\text{ run}} d
   \le -c(P_{\rm first}+P_{\rm last})+C P_{\rm last}^2 .     \tag{6}
\]
One negative term can cover both endpoints by decreasing
$c$. On a complete intervening $L$ run, sum
$\Delta z/c_L=\eta d+O(P^2)$. The initial value of
$z/c_L$ is positive and its value just after exit
is negative. This gives
\[
                 \sum_{\text{one }L\text{ run}}d
                             \le C\sum_{\text{run}}P^2 .      \tag{7}
\]

On either side the sum of $P^2$ over a run is bounded
by a constant times its two endpoint squares by
[the smooth-run estimate](SINGLE-TIE-AND-PERSISTENT-RAY.md#finite-runs-in-one-smooth-mask).
Indeed both $\lambda_i$ are nonzero. The first and last
pre-step magnitudes in that estimate are comparable with
the corresponding $P$'s, and the adjacent endpoints
across a switch are comparable too. In particular over
a finite list starting at the first pair of a late $U$
run and ending with the last pair of any later $U$ run,
all errors in (5)–(7) are bounded by $C$ times the sum
of the $U$ endpoint squares. On a late tail the negative
linear terms dominate. Summing (5) gives a change at
most $-c'P_{\rm first}$, with $c'>0$ independent of
the length of this list. Let its end tend to infinity.
We obtain $Y>0$ at the original entry, whereas the
negative entry ratio gave $Y\le H(u)<0$. This proves
the nonneutral cases.

## 4. Unequal norms with the smaller exponent zero

Let $\lambda_L=0<\lambda_U$. By (3)–(4) recurrence
implies $\limsup x\le0$ on the whole paired tail.
There is also a deterministic exclusion in the case
\[
 l_L=k_L-(K_L/c_L)X,\qquad \Lambda_L=l_L\cdot V>0 .
\]
Indeed $d\ge0$ on side $U$ forces $x_+\ge\delta_1>0$
by (1)–(2), now impossible on either side. Thus
$d<0$ at all late $U$ starts. Since
$l_L\cdot k_i=b(1-c_i/c_L)$, the first line of
(1) gives
\[
 l_L\cdot(w_+-w)=\eta b(1-c_i/c_L)d-
                    \eta(P^2+N^2)(\Lambda_L+o(1))<0 .
\]
This implies $l_L\cdot w>0$ on the tail. On side $L$
we then have $H(u)=l_L\cdot w+K_L z/c_L>0$, so (1)
gives $d\ge\kappa P/2$ eventually, a contradiction.

For the null-basin conclusion no condition on $\Lambda_L$
is needed. Put
\[
 Z=\frac{\eta c_i z}{\|X\|^2}\ge0,\qquad F=d-Z,\qquad
 \theta=\frac{\kappa}{\kappa^2+\eta^2 b},\qquad
 W=P-\theta F .
\]
Since $F=(\kappa+o(1))P+\eta Y$,
use (1) and (5) to obtain
\[
\begin{split}
 F_+-F&=(\kappa^2+\eta^2 b)d+\kappa\lambda_i P+o(P),\\
 W_+-W&=(1-\theta\kappa)\lambda_i P+o(P).                   \tag{8}
\end{split}
\]
In particular $1-\theta\kappa>0$. This eliminates the
inner product at a crossing exactly at first order.
The upper bound on $x$ and $Z\ge0$ give $W\ge P/2$
eventually. We do not assume an upper bound for $W/P$
on smooth runs. At **every exit from $U$**, however,
(3) gives $Z=O(P)$, so $W\le C P$ there.

Consequently $\liminf\log(W_+/W)\ge0$, and on late
exits from $U$ the log ratio is bounded below by a fixed
positive number. The upper density of such exits is zero.
Indeed if some arbitrarily long prefixes of the paired
tail had exit frequency at least $\alpha>0$, start late
enough that every log ratio is at least minus $\alpha/4$
times the exit lower bound. Omitting this fixed initial
part cannot remove half the frequency along those prefixes.
Their cumulative log increases would diverge, contradicting
$W\to0$. The two directional exit counts differ by at most
one, hence **all side changes together have zero upper
density**.

At $(0,u_*)$ the derivative of the analytic extension
for each mask $M_i$ is
\[
 J_i=\begin{pmatrix}-q&\eta k_i^\top\\ \eta k_i&I\end{pmatrix},
             \qquad |\det J_i|=1-\kappa+\eta^2 K_i\ge1+\kappa .
\]
Both extensions fix this point. By the inverse function
theorem and continuity of determinants, in a sufficiently
small bounded open ball each is injective with absolute
Jacobian at least some $\beta>1$. For a fixed word of
$n$ pairs the set staying in the ball through those pairs
maps injectively into the ball with volume expansion at
least $\beta^{2n}$. Its volume is at most the ball volume
times $\beta^{-2n}$. The number of binary words of length
$n$ with at most $\delta n$ changes is at most
\[
             2\sum_{r\le\delta n}\binom{n-1}{r}
                 \le 2\exp(n[-\delta\log\delta
                               -(1-\delta)\log(1-\delta)])
\]
for $0<\delta<1/2$, by choosing the first side and
the change locations. Choose $\delta$ so the exponential
base is below $\beta^2$. The union bound tends to zero.
Each trajectory with zero upper change density belongs
to these unions for all sufficiently large $n$ once
the tail is in the ball. Thus the trapped set in question
is null. Cover the possible endpoints by countably many
such balls, fixing the two masks and orientation on each
application. There are finitely many mask choices and
countably many tail starts. Use
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
at those starts. This proves the stated nullity without
any assumption of a density for the limiting curvature.

## 5. Finite checks

Run `python -B verify_o8_opposite_projections.py`.
The rational linearized pair tests cover 10,000 updates
including 2,400 crossings, of which 1,704 have negative
gradient inner product and 716 have negative averaged
product. The replay also counts changes on 32,766 binary
words and checks 42 entropy bounds. The finite tests
verify algebra and word counts. They do not establish
the limiting or measure-theoretic conclusions by simulation.
