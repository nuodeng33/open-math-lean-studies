# O8 — ordinary selection limit at length four and width one

This is a research proof for a subcase of
[the original selection problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md).
It uses the absolute input encoding and the simultaneous full-batch
iteration with zero derivative at a zero gate. It extends the earlier
length-four result to every positive diversity, without exceptions.

## Statement

Fix $L=4$, $m=1$, $0<\varepsilon\le1$. There exists
$\eta_0(\varepsilon)>0$ such that for every fixed
$0<\eta<\eta_0(\varepsilon)$ and every $\sigma>0$, the strict
positive-probe indicator is almost surely eventually constant.
Write $X=(1,2,0)$, let $\tau$ be the first time the training mask
is empty, with $\tau=\infty$ if this never happens, and put
$f_k(x)=a_k[u_k\cdot x]_+$. Then
\[
 \boxed{\lim_{k\to\infty}\Pr(f_k(X)>0)
     =\sum_{j=0}^{\infty}\Pr(\tau=j,\ a_j>0,\ u_j\cdot X>0).}       \tag{1}
\]
In fact the pathwise limit vanishes on every surviving trajectory
outside a null set. The pathwise conclusion holds for any absolutely
continuous law on the four coordinates. No limit as $\eta$ decreases,
no fixed training mask, and no convergence to zero training loss are
assumed. The separately proved [zero-diversity law](ZERO-DIVERSITY-FINITE-DECISION.md)
has a different recruitment term.

Each summand is a finite-horizon integral. For example let
$D_j\subset\mathbb R^4$ be defined by running the recursion from
$(a_0,u_0)=\sigma z$, requiring a positive training preactivation
at each time before $j$, all training preactivations negative at
$j$, and $a_j>0$, $u_j\cdot X>0$. Finite-time ties have measure zero.
The term is $(2\pi)^{-2}\int_{D_j}e^{-\|z\|^2/2}\,dz$.
The sum is monotone and bounded by one. At computable parameters
each finite term can be enclosed by interval subdivision, since
off the null finite-time ties every decision holds on an open
neighborhood. Truncate the Gaussian box with a certified tail bound
and refine the finite horizon calculation until undecided mass is
sufficiently small. This gives arbitrarily accurate finite partial
sums and lower approximations to (1). There is no proof here of
an effective upper bound for the omitted infinite tail.

## Proof

A train-dead unit freezes, settling the event $\tau<\infty$. Off the
finite-time null sets, either the readout sign eventually stabilizes
or it reverses infinitely often. On the former event, the
[all-diversity length-four verdict](ALL-DIVERSITY-ORIGIN-MASKS.md)
already gives the result. On the latter, the
[reversal endpoints](REVERSAL-ENDPOINTS.md) and
[alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md)
give convergence to $(0,u_*)$, eventual strict sign alternation and
\[
 H(u_*)=\tfrac12\sum_i\omega_i y_i[u_*\cdot x_i]_+=0,
 \qquad
 Q_\infty=\tfrac\eta4\sum_i\omega_i[u_*\cdot x_i]_+^2>1.
\]
In particular the limit has a nonempty strict active set. If
$u_*\cdot X<0$, the probe is permanently inactive on a tail.
The task is therefore to exclude **only** infinite reversals with
$u_*\cdot X\ge0$, including equality. There must be a training tie
since convergence with an eventual fixed nonempty mask has a null
basin by [the fixed-mask argument](ZERO-DIVERSITY-FINITE-DECISION.md).

### Single training tie

There are 309 nonempty single-tie sectors. The gradient vectors
of the two adjacent masks are independent at every positive
diversity by [the sector test](PERIOD-TWO-EXCLUSION.md#4-null-basin-for-two-alternating-masks).
In the range $2-Q_\infty\ge4\eta B$, $B=9$, apply §§1, 2, 4 of
that proof. They did not use any diversity exclusions for a single
tie. Otherwise use the [near-critical pair argument](LENGTH-FOUR-NEAR-CRITICAL.md)
§§1–2 for same-sign strict slopes. If the slopes have weakly
opposite signs, apply the algebraic balance and slope tests in
[the ray enumeration](BOUNDED-OFFSETS-AND-DIAGONAL.md). Here a
slope is oriented by the label of the tie. We use those tests as
algebraic conditions, independently of the readout history.

Among the 15 affine interval pieces, 14 have strictly negative
limiting probe gate even at both endpoints. The remaining piece
is the ray $(33,-3,-11)$ with a tie at $(0,3)$. Its two slopes
are strictly opposite for every positive diversity. The projections,
norm ordering and strict active set in §3 of the near-critical
argument apply without any further restriction on diversity. This
settles the single-tie alternatives.

### Isolated multiple ties

Two distinct training ties determine the hidden ray up to its
orientation. Test the signed primitive cross products for nonempty
strict set, balance and nonnegative probe. Outside the persistent
ray below, the complete list of eligible rays is
given by the following finite calculation.

| Diversity | Primitive ray | Proof |
|---|---|---|
| $4/27$ | $(6,1,-2)$ | Positive ties |
| $2/11$ | $(2,1,-1)$ | Positive ties |
| $6/29$ | $(2,3,-2)$ | Positive ties |
| $8/35$ | $(0,2,-1)$ | Positive ties |
| $16/45$ | $(1,2,-1)$ | Positive ties |
| $4/11$ | $(-2,1,0)$ | Mixed triple tie |
| $12/29$ | $(3,1,-1)$ | Positive ties |
| $24/53$ | $(2,2,-1)$ | Positive ties |
| $9/19$ | $(1,3,-1)$ | Positive ties |
| $6/11$ | $(-1,1,0)$ | Positive ties |
| $12/17$ | $(0,1,0)$ | Positive ties |
| $24/29$ | $(-4,2,1)$ | Positive ties |

All eleven positive-label cases satisfy (1) of
[the multiple-tie barrier](POSITIVE-MULTIPLE-TIES.md). This includes
the extra three diversities above $28/55$ and in particular the
zero probe at $24/29$. The proof of the barrier depends only on
the stated geometric tests. The remaining row is handled by
[the mixed triple-tie proof](MIXED-FOUR-ELEVENTHS.md).

### Persistent multiple tie

At every diversity the remaining ray is $(16,-1,-4)$, with a
positive-label tie at $P=(1,0,4)$ and a negative-label tie at
$Z=(1,4,3)$. Set $\alpha=(4-3\varepsilon)/\varepsilon\ge1$.
Use [the persistent-ray analysis](SINGLE-TIE-AND-PERSISTENT-RAY.md)
§§5.1–5.2. It shows that the status of $P$ stabilizes at positive
readout starts. If it is off at those starts, its basin is null.
When that proof invokes the same-sign single-gate result one can
equivalently use §§1–2 of the near-critical proof for
$2-Q_\infty<4\eta B$ and §2 of the middle-range proof otherwise.
These arguments allow a second, fixed-status tie, since its gradient
is simply included in both masks and its limiting gate is zero.
The gradients needed there are independent by (16) of the
persistent-ray analysis. In the on case the positive step increases
$P$ strictly, so it is permanently on.

With $P$ on, the two slopes of $Z$ after reversing the readout and
labels are proportional to $26-13\alpha,52-13\alpha$. The gradients
are independent because their difference is proportional to $Z$
while the coefficient of $P$ is nonzero.

* For $\alpha<2$ or $\alpha>4$ apply the same strict-slope
  arguments just cited.
* At $\alpha=2,4$ use [the zero-slope calculation](ZERO-SLOPE-DOUBLE-RAY.md).
* For $2<\alpha<4$ the two slopes are strictly opposite. Their
  gradient inner product in common units is
  $17\alpha^2+45\alpha+220>0$. For
  $\min_i\eta^2\|k_i\|^2\ne2(2-Q_\infty)$ use
  [the opposite-slope proof, §4](SINGLE-TIE-AND-PERSISTENT-RAY.md#4-opposite-gate-slopes).
  At equality use [the neutral argument](NEUTRAL-OPPOSITE-SLOPES.md),
  including its second-order analysis at $\alpha=3$.

This exhausts every ray that could give a positive probe arbitrarily
late on the infinitely reversing event. All small-step requirements
in the cited proofs may be met simultaneously: for fixed diversity
there are finitely many masks and rays under consideration, all
additional strict slope gaps used are positive, and conditions
involving a particular trajectory's limiting curvature only affect
the tail start or the case division. The small-step estimates in
§5.1 of the persistent-ray analysis choose a cutoff depending on
$\alpha$, then a step bound for this fixed cutoff. Taking the minimum
of the finitely many sufficient bounds therefore gives the asserted
quantifier order. A [separate step calculation](LENGTH-FOUR-UNIFORM-STEP.md)
gives a common sufficient bound on any closed range bounded away
from zero. Dominated convergence proves (1).

## Reproduction and scope

Run `python -B verify_o8_length_four.py` with SymPy from this
directory. The exact replay checks the 15 affine pieces, all
oriented multiple-tie rays, 176 mask/input comparisons for the
eleven positive-label rays, the mixed triple-tie data and transition
bounds, and the zero-slope and neutral identities. Separate
independent AI proof checks covered the dynamics and the combined
case analysis. These checks do not give a Lean verification.

The pathwise conclusion is about the probe indicator. Infinite
readout reversals with a strictly negative limiting probe gate
do not need to be ruled out, and their probability is not determined
by this argument. The initial Gaussian scale is arbitrary. Other
lengths, several indefinitely interacting units, and arbitrary
positive steps remain outside this result.
