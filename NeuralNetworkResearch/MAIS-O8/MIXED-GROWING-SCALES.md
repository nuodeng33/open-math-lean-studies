# O8 — mixed pairs above bounded activation scales

Use the mixed-pair hypotheses and notation of
[the linear trajectory proof](MIXED-LINEAR-TRAJECTORY.md),
except for the unscaled Gram bound and the lower height
condition. Let $Q=\eta C$ and $\theta=\|Q\|$.

**Theorem.** For large enough fixed $K$ and sufficiently
small fixed $\delta>0$, at all sufficiently small fixed steps,
the convergent mixed pair with both negative readouts and
both recurring ties has a null basin in
\[
                         K\eta\le\theta\le\delta\sqrt\eta .    \tag{1}
\]
Either height can be arbitrarily small. This concerns
absolutely continuous initial laws, any fixed finite width,
exactly two survivors, length five and
$0<\varepsilon<110/239$.

Consequently the [four-step exclusion](MIXED-FOUR-STEP-CORRECTION.md)
now applies together with (1) throughout the curvature range
of [the growing initial cap](POLYNOMIAL-CAP-DRIFT.md#5-width-two-and-growing-initial-caps).
Up to a null set, a convergent mixed exception on that cap
must have **bounded** unscaled Gram, $h_2=O(\eta)$ and
$A_1/A_2=O(\eta)$ at a set of times of positive lower
density. This does not remove that exception.

## 1. Selection of the fast direction

Put $H^2=h_1^2+h_2^2$, $S=h_1 A_1+h_2 A_2$ and
$P_j=A_j S$ as before. In this note constants in estimates
can be taken independent of large $K$ and small $\delta$.
Tail starts can depend on the actual endpoint and step.
The [two rays](MIXED-WEAK-RETURN.md#1-realizing-the-coefficients)
give $Q_{jk}\asymp\eta h_j h_k$ entrywise. In particular
$\theta\asymp\eta H^2$ and all entries are positive.

Let $B=\operatorname{diag}(b_1,b_2)$. Use $G$ as in the
linear trajectory proof and put $G_s=\eta G$.
We show
\[
 A_j\asymp h_j S/H^2,\quad
 \|X^{(j)}\|\le C' A_j,\quad |Z_j|\le C'\eta A_j,\quad
 A'_j/A_j=1-d+O(\eta^2),\qquad
 d=-\lambda_{\min}(G_s)\in[\theta,\theta+C'\eta^2/\theta].
                                                                  \tag{2}
\]
Here $X^{(j)}$ denotes row $j$ of the displacement.

Indeed $D_j\asymp\eta\sum_{l\ge i}A_{j,l}$ and all hidden
displacements in the row are bounded by $C'D_j$, by summing
the hidden increments to the endpoint. At late times
\[
       k(\eta D_j+\eta h_j S)\le A_j-A'_j
                    \le C'(\eta D_j+\eta h_j S).
\]
The transverse term has size $\eta b_j D_j$, the tie
contributes a nonnegative drop at most $C'\eta D_j$,
and the logistic part uses the current integrated Gram
whose entries are within fixed factors of the endpoint
entries. This last assertion follows by continuity on
the actual trajectory at the fixed positive endpoint.
Thus $S_{i+l}\le (1-k\theta)^l S_i$. Summing with weights
$h_j$ in the bound on $D_j$ gives
$\sum h_jD_j\le C'\eta S/\theta$ and hence also
$S_{i+1}/S_i\ge1-C'\theta$.

The lower bound on $A_j$ in (2) follows by summing the
drops over order $1/\theta$ steps. For the upper bound
let $U$ be the supremum of $A_j/S$ on the tail, finite
at fixed height. Summing the upper bound gives
\[
 U\le C'\eta h_j/\theta+C'(\eta/\theta)^2 U .
\]
Absorb at large $K$. We now have
$D_j\le C'\eta A_j/\theta$ and $A'_j/A_j=1+O(\theta)$.
The recurring normal in units $\eta\tau_j A_j$ is
eventually bounded by two, since crossings put it within
$\alpha_j-1-O(\theta),\alpha_j+O(\theta)$ as lower and
upper bounds respectively, and noncrossing motion there
reduces its magnitude by a fixed amount. Hence
\[
      A'_j=((I-Q)A)_j-\eta b_j D_j+O(\eta^2 A_j)
\]
by taking the time error sufficiently small at fixed
heights and step.

For clarity apply the [common ratio calculation](SEPARATED-PAIR-SCALES.md#3-the-common-ratio-to-error-of-order-step-squared)
with the **larger** eigenvalue. The unique positive solution
of $d=\lambda_{\max}(Q+\eta^2 B^2/d)$ lies in the displayed
interval of (2) by monotonicity and equals
$-\lambda_{\min}(G_s)$ by elimination. Let $E$ be the
maximum upper limit of the two absolute errors from
$1-d$ in the individual ratios. Both ratios are at most
$1-k\theta$ by the drop and comparability estimates.
Summing future products gives
$\limsup|D_j/A_j-\eta b_j/d|\le C'\eta E/\theta^2$,
using $l(1-k\theta)^{l-1}$ as the telescoping factor.
The ratios thus agree with those from
$I-Q-\eta^2 B^2/d$ up to limiting errors at most
$C'(\eta^2+\eta^2 E/\theta^2)$.

As $A_2/A_1$ increases, the second unperturbed ratio
increases and the first decreases. They coincide at
$1-d$ on the positive eigenvector. If their difference
in either direction exceeds four times a positive strict
upper bound for the late errors then the actual coordinate
ratio moves yet farther in that direction by a factor
bounded away from one, contradicting its bounds at this
endpoint. Thus $E\le C'(\eta^2+\eta^2 E/\theta^2)$.
This proves (2) after absorption. No separation between
the two eigenvalues is required for this comparison.

## 2. Signs and the signed correction

For $x_j=Z_j/(\eta\tau_j A_j)$,
$x'_j=(x_j+c_j)/(1-d)+O(\eta^2)$ by late reset, where
$c_j=\alpha_j-\mathbf1_{\{Z_j>0\}}$. The symmetric
signs eventually occur in opposite pairs by the
[first pairing](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks).
For the second word use the larger-scale alternative (4)
and [strict return count](DOUBLE-ODD-RETURN.md#2-a-strict-word-estimate-at-actual-step-lengths)
with $p=d$. Its local error is at most $C'd^2/K^2$.
Taking $K$ large gives the required slack in the
three-step drift. After countable localization, the word
rate per physical step is bounded by a rational
\[
                        \lambda<2d-d/(4\log(1/d)).              \tag{3}
\]
This version does not use a third-order error estimate.

Consider again the exact linear trajectory $L=X+v$ with
the actual mask products and the future error series of
[the bounded-scale proof](MIXED-LINEAR-TRAJECTORY.md#3-matching-the-actual-trajectory-to-a-linear-one).
We give the new uniform bounds. Write $\zeta=h_1h_2/H^2$.
Using the conjugating matrices $I-\eta\sum_j x_j J_j$
as there, each conjugated factor is
$I+G_s+O(\eta\theta)$ with off-diagonal row blocks
$O(\zeta\theta)$. Indeed the error $x'_j-x_j-c_j$ is
$O(\theta)$ and the conjugating corrections have size
$O(\eta)$. All terms crossing between rows use an entry
of $Q_{12}$. Hence inverse products of $n$ consecutive
factors have norm at most $C'e^{\beta n}$ and cross
blocks at most $C'\zeta n\theta e^{\beta n}$, with
$\beta=d+O(\theta^2)$, by the same telescoping argument.

By (2), $P_j\asymp h_j\|A\|^2$ and $\zeta P_{3-j}\le C'P_j$.
The nonlinear error in row $j$ is bounded by $C'\eta P_j$
with the first-normal component at most $-k\eta P_1$.
In using the logistic calculation (6) there, the scalar
coefficient after subtracting its constant and linear
parts is $O(|f|^3)$ for logit $f$, since its second
derivative at zero vanishes. On the late tail
$|f|^3\le C'H^3\|A\|^3\le C'\|A\|^2$ after requiring
$H^3\|A\|\le1$. This avoids any unbounded height factor
in the remainder. All other terms follow from (2),
$|\Delta u_j|\le C'\eta A_j$ and the common strict input.
The ratio bound in (2) gives decay of $P_j$ with exponent
$2d-O(\theta^2)>\beta$. Thus the series converges with
\[
               \|v^{(j)}\|\le C'(\eta/\theta)P_j,\qquad
                  |\Delta v_{A_1}|\le C'\eta P_1 .
\]
The second bound follows directly from the linear update
and $\zeta P_2\le C'P_1$. On aligned pair starts cancellation
in the signed sum as in that proof now gives
\[
             -C'(\eta/\theta)P_1\le v_{Z_1}
                                    \le-k(\eta/\theta)P_1 .    \tag{4}
\]
Indeed the logistic sum has this magnitude by summing
(2) and the other sum costs $O(\eta^2 P_1/\theta)$.

## 3. A comparison with a small expanding rate

We show that almost surely a positive upper density of
aligned pair starts obeys
\[
                          |Z_1|\le M\theta P_1                 \tag{5}
\]
for sufficiently large fixed $M$. Localize in a ball
about a reference endpoint preserving strict gates, taking
the ball small enough that $\theta$ is within a factor
two of its reference value. In estimates on two paths
use the reference value, absorbing fixed factors in the
constants. In (5) use the individual endpoint value.
The variables and slice are exactly those of the
[quadratic approach comparison](MIXED-QUADRATIC-APPROACH.md#3-comparing-different-first-words).
On the slice vary the two initial $D$ coordinates and
fix all the others, including signed $Z_1$. Use the
same second word and encode just the signs at (5),
with a blank elsewhere.

Write $Y=(A,D,Z_2,T)$, $r=|Z_1|$ and $\Delta$ for the
difference between the two paths. At pair index $l$ let
$S_l=\|\Delta Y_l\|+|\Delta r_l|$, let $I_l$ indicate
different incoming first signs and let $H_l$ be the
larger of the two values $P_1$ there. Use
$V_l=(I-\eta x_{2,2l}J_2)\Delta Y_l$ from one trajectory.
Then with reference $G_s$ restricted to $Y$,
\[
 \begin{split}
    V_{l+1}&=(I+G_s)^2 V_l+F_l ,\\
    \|F_l\|,\quad |\Delta r_{l+1}|-|\Delta r_l|
           &\le C'\eta\theta S_l+C'\eta I_l H_l.              \tag{6}
 \end{split}
\]
Until the first disagreement the last estimate applies
also to the change in absolute signed difference.

In fact keep the entire square $(I+G_s)^2$ in the
reference pair product. The two opposite first signs
cancel the first linear coupling. After the $x_2$ change
the second coupling cancels up to $O(\eta\theta)$ since
$x'_2-x_2-c_2=O(\theta)$. Every remaining product outside
the square contains one factor of size $O(\eta)$ and
one of size $O(\theta)$ or smaller. Shrink the reference
ball so each fixed extension has derivative variation
at most $\eta\theta$. At identical input for different
orientations use the [reflected step comparison](MIXED-LINEAR-TRAJECTORY.md#4-measuring-contacts-with-the-first-rows-own-scale).
The estimates are uniform here. In particular
$h_j A_1\le C'S$ by (2), the logit difference is
$O(A_1|Z_1|)$, each logit is $O(S)$, and the reflected
constant half-gradients agree. Thus the difference in a
single oriented step is $O(\eta P_1)$, as is its transport
through the other step by bounded derivative. This proves (6).

Let $\Pi$ project onto the two positive eigenvectors of
$G_s$ in the four coordinates $A,D$. The eigenvalue count
follows by invertibility there and deforming $Q$ to zero.
Each positive eigenvalue $\mu$ is at least $k\eta^2/\theta$,
since eliminating $D$ gives
$\mu^2+\theta\mu\ge\eta^2\min b_j^2$. On the positive
space $\|D\|\ge\|A\|$. Along the auxiliary flow
$\dot y=G_s y$, the derivative of $\|D\|^2-\|A\|^2$
is $2 A^\top Q A\ge0$, and these solutions vanish at
minus infinity. Thus projection onto $D$ there has
least singular value at least $1/\sqrt2$. The adjoint
gives the same bound for $\Pi$ on the initial $D$-plane.
On the complementary space the square in (6) has norm
at most one. Its least expansion on $\Pi$ is at least
$1+2\gamma$, with $\gamma=k'\eta^2/\theta$ for a sufficiently
small fixed $k'>0$.

Set $q=1+\gamma$, $U=\max_{0\le l\le N}q^{-l}S_l$.
At a first differing sign $j<N$, both encodings are blank.
Summing the signed comparison to $j$ gives
\[
       (M\theta/2) H_j\le C'\eta\theta q^j U/\gamma .
\]
For $l\ge j$ use the rapid decay $H_l\le C'e^{-k\theta(l-j)}H_j$
from (2). In particular
\[
      \sum_{l<N} q^{-l}\eta I_l H_l
           \le C'(\eta/\theta)q^{-j} H_j
           \le C'\eta^2 U/(M\gamma\theta)\le C'U/M .            \tag{7}
\]
The sum vanishes on agreement. It matters here that the
actual readouts decay at rate comparable to $\theta$ even
if the smallest positive expansion is much weaker.

Solve (6) backwards on $\Pi$, forwards on its complement,
and sum the $r$ bound forwards, just as in
[the bounded comparison](MIXED-QUADRATIC-APPROACH.md#4-encoding-only-unusually-close-approaches).
The initial $r$ difference vanishes and $S_0\le\sqrt2\|\Pi V_0\|$.
After weighting, the geometric gains for the terms in
$\eta\theta S_l$ are at most $C'/\gamma$ from the ratios
$q/(1+2\gamma)$ and $1/q$. For the other terms use (7)
directly, since the weighted kernels are bounded. Hence
\[
 U\le C'q^{-N}\|\Pi V_N\|+C'(\theta^2/\eta+1/M)U .
\]
Choose $M$ large, then $\delta$ small. This gives the
initial diameter bound $C'q^{-N}\rho^{2N}$ for a common
rational upper ratio $\rho=1-d+O(\eta^2)$, because the
projection on the right ignores $T$ and all other terminal
coordinates decay at the stated rate.

By (3), $2\log\rho+\lambda<-k\theta/\log(1/\theta)$.
As in the [area count](MIXED-QUADRATIC-APPROACH.md#5-area-count),
for each localization choose a rational $h>0$ with
$h\log(2e/h)<-(2\log\rho+\lambda)$.
Encodings with at most $hN$ marks cost at most
$(N+1)\exp(Nh\log(2e/h))$. The initial areas over
the second words and these encodings are summable.
The same countable choices, slice integration and
finite-time absolute continuity prove the assertion (5).

## 4. Contradiction

At the marks, $M\theta P_1\le M\delta^2(\eta/\theta)P_1$.
Decrease $\delta$ further so (4) implies that the first
normal of $L$ has absolute value between fixed positive
multiples of $(\eta/\theta)P_1$. The
[density lemma](MIXED-LINEAR-TRAJECTORY.md#1-a-density-lemma-for-products-of-matrices)
applies on the individual trajectory since $\eta/\theta$
is constant there and the product rate is strictly below
the squared decay rate. This contradicts positive upper
density outside the null set. This proves (1).

On the growing cap of the cited result, the converging
branch has $\theta=O(\eta^{18/19})$. At sufficiently
small step this is below $\delta\sqrt\eta$. Apply (1)
above $K\eta$ and take the fixed unscaled cap $K$ for
the four-step theorem in the remaining region. This is
a single step choice for the entire growing cap.
No two-sided termination claim for all length-five
initializations follows.

## 5. Verification

Independent AI review checked the uniform height bounds,
inverse estimates, activation comparison, orthogonal
projection, word rate and cap implication.
Run `python -B verify_o8_mixed_growing_scales.py`.
The replay checks the cancellation outside the reference
square symbolically, 60 numerical spectral cases and
eight word and area comparisons. These finite checks do
not certify the unknown constants by simulation.
