# O8 — nonnegative training margins, including arbitrary uncovered inputs

Use the positive-diversity problem at $L\ge4$, a sufficiently
small fixed positive step, and a Gaussian initialization
of any positive scale. Put $X_*=(1,\lceil L/2\rceil,0)$.
A training input can be off on every row, with exactly
zero margin. We allow such inputs throughout training,
with no assumption about changes of this set.

**Theorem.** Almost surely at width at most three, on the
event that $F_i=y_i f(x_i)\ge0$ for every training input
at every sufficiently late step, precisely one of the
following holds.

* All training gates become inactive in finite time.
  The probe freezes at its value then, including possible zero.
* There are unbounded rows of both eventual signs,
  $\|\Theta_k\|^2=\Theta(\log k)$ and
  $f_k(X_*)=-\Theta(\log k)$.

The same conclusion holds at any finite width on the
additional event that at most two permanently live rows
never enter the [sign cone](SQUARED-RESIDUAL-ESCAPE.md#1-rows-that-never-lock).
The choice of step bound may depend on the data and width.
There is no conditioning on attaining a uniform positive
margin or on loss decay.

Consequently, at widths at most three, if $E$ is eventual
nonnegativity and $D_+$ is finite training death with
positive frozen probe, then
\[
       q_\varepsilon(k)=\Pr(D_+)+
          \Pr(E^c,\ f_k(X_*)>0)+o(1).                        \tag{1}
\]
Every trajectory in $E^c$ has strictly negative training
margins infinitely often. This reduction is for the ordinary
probability at time $k$.

## 1. Ignoring completely inactive inputs at each step

By [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
we may exclude zeros of individual readouts and of logits
at any input with at least one active gate, simultaneously
at all finite times. For the latter assertion, on each
open mask the evaluated logit with an active row is a
nonzero polynomial. Completely inactive inputs still have
zero logit on a whole region.

Restrict to $E$ after a reset, excluding complete training
death. In all update formulas replace $w_i=\eta\beta_i$
by zero **only** at inputs with no active gate. This
leaves the actual parameter sequence unchanged. At every
use the signed margin is now strictly positive, and at
all other vertices it is nonnegative. Call the original
unmodified weights $w_i$ when estimating the logistic
function even at an unused input.

With these conventions §§1–3 of
[the width-three margin estimate](WIDTH-THREE-MARGIN-SPLIT.md)
and §1 of [the strict probe result](STRICT-ACCURACY-PROBE.md)
still give, with $U$ the locked live rows,
\[
 \begin{split}
 x_k=\|\Theta_k\|^2&=\Theta(\log k),\quad
 x_{{\rm rest},k}=O(\sqrt{\log k}),\\
                \sum_{l\le k}^{\rm tail} e_l&=O(1+\log\log k).
 \end{split}                                                 \tag{2}
\]
Here the rest is outside $U$, and $e$ is the total mass
touching $U$. To verify applicability, in the narrow-band
argument the anchor inequalities use only nonnegativity
at other times. Strict positivity is used at actual
ordinary uses. In the three-row band argument a pair's
ordinary input is still positive at use, and its margin
at earlier vertices is bounded below using the nonnegative
full margin. If only one live row remains the one-row
version of the two-row bound applies. The radial inequalities
and cone estimates are unchanged. The lower norm bound
only needs one input active on a locked live row at
each step. No lower bound on the minimum over all
training logits was used in these sections.

Let $V$ be the unbounded members of $U$, necessarily
nonempty by (2). Rows in $U\setminus V$ are bounded.
If $V$ has both signs, §2 of the strict probe result
applies directly. At $(L,1)$ permanent activity makes
the margin strict, and at $(h,1)$ nonnegativity suffices
for the final comparison, where $h=\lceil L/2\rceil$.
It remains to exclude one common sign in $V$.

## 2. A separation of weights and a persistent opposite input

Orient $V$ positive as in
[the finite-suffix proof](SUBLINEAR-OFFSET-COVER.md),
and use $P$ and $N$ for the positive and negative input
classes. By (2) some row of $V$ has $t\ge c_0\sqrt{\log k}$
at every sufficiently late $k$. Its identity may vary.
Sections 1–4 of that proof apply with $V$ as the group.
They need only $F_i\ge0$ in their wrong-height estimate
and a complement of squared norm $O(\sqrt{\log k})$,
which includes the bounded locked rows. In particular
all positive inputs are active on $V$ on a tail and
\[
        F_i\ge c\log k\quad(i\in P), \qquad
        0\le F_i\le C\sqrt{\log k}\quad(i\in N).
\]
Do **not** assume the corner used in §5 there is active.
Define
\[
             p_k=\sum_{i\in P} w_{ik},\qquad
             q_k^-=\min_{i\in N} w_{ik}.
\]
Choose $0<d<1/4$ small enough so eventually
\[
              p_k\le k^{-8d},\qquad q_k^-\ge k^{-d},
              \qquad \max_{i,j}|u_j\cdot x_i|\le k^d .       \tag{3}
\]
Also $\sum_{l\le k}^{\rm tail}p_l=O(1+\log\log k)$ by
(2). All these are trajectory bounds at fixed positive step.

Write $\alpha_j=-a_j$, $z_{ji}=u_j\cdot x_i$ and
$[z]_+=\max(0,z)$. For any row active on $i\in N$,
\[
 \begin{split}
 \Delta\alpha_j&\ge k^{-d}z_{ji}-k^{-7d},\\
 \Delta z_{ji}&=\alpha_j(M_{ji}-P_{ji}),\\
 M_{ji}&=\sum_{l\in N:\ z_{jl}>0}w_l x_l\cdot x_i
                   \ge q_k^-,\qquad
 P_{ji}=\sum_{l\in P:\ z_{jl}>0}w_l x_l\cdot x_i\le B^2p_k .
 \end{split}                                                 \tag{4}
\]
In particular if $\alpha_j>0$ this gate increases by
at least $\alpha_j q_k^-/2$. If any negative input is
active, strict correctness there requires some such
row with $\alpha_j>0$. Thus **once active sufficiently
late, that input stays active forever**, even if its
supporting row changes.

At least one negative input must be active arbitrarily
late. Otherwise any row of $V$ would eventually update
only from positive inputs. All its gates would then
increase by at least $\Delta t/L$, impossible as
$t\to\infty$. Fix a negative input $i$ active forever
on a new tail.

## 3. All supporting gates outside the locked set must be tiny

First consider **any** row with $\alpha_j>0$ active
at any negative input $l$. For all sufficiently late
such steps,
\[
                       z_{jl}<k^{-3d},\qquad
                       \alpha_j<k^{-d}.                     \tag{5}
\]
If the first bound failed, (4) would strictly increase
both $\alpha_j$ and $z_{jl}$, preserving the violation
since the threshold decreases. The gate would grow by
at least a fixed positive constant times $k^{-d}$ at
each subsequent step. This contradicts (2). If the
second bound failed, then $\alpha'_j>0$ and the new
gate would be at least $k^{-2d}/2>(k+1)^{-3d}$, already
excluded. The argument is uniform over the finite rows
and inputs.

No locked row with $\alpha_j>0$ can therefore touch
a negative input at late times, since its magnitude
is bounded below in its cone. Let $R$ be the live
rows that never lock. At each active negative input
the positive contributions to its signed margin must
come from $R$, of size at most two. By (5) their sum
is at most $2k^{-4d}$. Every row with $\alpha_j<0$
active on this input thus satisfies
\[
                         |\alpha_j|z_{jl}\le2k^{-4d} .
\]
If $z_{jl}\ge k^{-d}$ this would give
$|\alpha_j|\le2k^{-3d}$ and (4) implies $\alpha'_j>0$.
But the new gate would still exceed $(k+1)^{-3d}$
since $|\Delta z_{jl}|\le B^2\eta|\alpha_j|$.
This violates (5) at the next step. In particular
\[
              S_k=\sum_{j\in R}[z_{ji}]_+^2
                    \le 2k^{-2d},\qquad S_k>0 .              \tag{6}
\]

## 4. The squared heights cannot vanish

For any $j\in R$ with $z_{ji}>0$ and $\alpha_j>0$,
the increment of its squared height is exactly
\[
       2 z_{ji}\alpha_j(M_{ji}-P_{ji})
                     +\alpha_j^2(M_{ji}-P_{ji})^2 .
\]
If all rows active at $i$ in $R$ have this sign, $S$
cannot decrease. Otherwise exactly one has this sign,
call it $j$, and the other, $b$, has $\alpha_b<0$
and $z_{bi}>0$. At **every** negative input active
on $b$, row $j$ must be active, since no locked row
can supply the necessary positive signed output and
$|R|\le2$. Thus
\[
       M_{ji}\ge M_{bi},\qquad
       \alpha_j z_{ji}\ge|\alpha_b|z_{bi} .
\]
The latter inequality is strict by the margin at $i$.
Convexity of the squared positive part bounds the
increment on $b$ below by $2 z_{bi}\alpha_b M_{bi}$
even at a deactivation. Hence the two terms containing
$M$ in the linear parts together are nonnegative.
Retaining the square from $j$ gives
\[
 \begin{aligned}
 S_{k+1}-S_k
   &\ge -2B^2p_k z_{ji}\alpha_j+\alpha_j^2(q_k^-)^2/4\\
   &\ge -4B^4\frac{p_k^2}{(q_k^-)^2}S_k .                   \tag{7}
 \end{aligned}
\]
The same lower bound holds in the single-sign case.
The coefficients are summable, since
$p_k^2/(q_k^-)^2\le k^{-6d}p_k$ by (3) and the
partial sums of $p$ grow at most logarithmically by (2).
For example sum over dyadic intervals. On a late tail
the factors on the right of
$S_{k+1}\ge(1-4B^4p_k^2/(q_k^-)^2)S_k$ are positive
with positive infinite product. This contradicts (6).

Thus $V$ has both signs. The probe conclusion follows
as in §1. In case of complete death all updates vanish
and every margin is zero. Dominated convergence on $E$
now gives (1). This leaves the contribution of recurrent
strict errors open.
