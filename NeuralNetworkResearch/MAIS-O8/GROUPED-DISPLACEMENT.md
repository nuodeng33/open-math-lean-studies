# O8 — charging readout displacement over long cancellation intervals

Use the simultaneous logistic iteration on two surviving
rows, both readouts reversing infinitely often and neither
ever zero, as in [the hinge bound](HINGE-COST-AT-THE-AXIS.md).
Time is reset after the last training death. Use the same
positive-diversity data and notation
\[
 \begin{gathered}
 A=\|a\|,\quad N^2=A^2+\sum_i\|u_i\|^2,\quad I=N^2-2A^2,
 \quad S=\|\Delta a\|^2+\sum_i\|\Delta u_i\|^2,\quad
                   g=\Delta a/\eta,\\
 z_{hi}=[u_h\cdot x_i]_+,\quad m_i=y_i\sum_h a_h z_{hi},
 \quad \beta_i=\omega_i/(1+\exp m_i),\quad
               \mathcal E=\sum_i\omega_i[-m_i]_+,\\
 R_h=\sum_{z_{hi}>0}\beta_i,\quad
 R=\sum_{i:\exists h,\ z_{hi}>0}\beta_i,\quad
 V=\sum_h a_h^2 R_h/(A^2R).
 \end{gathered}
\]
Write $j$ for the index with larger $|a_j|$ (breaking
ties by index), $l$ for the other. The row maxima $Z_h$
and wrong-label maxima $W_h$ and $\gamma$ have the same
meaning as in the hinge bound. Put $Z_-=\min(Z_1,Z_2)$
and use exactly its event
\[
 \mathcal X=\{A\ge M_0,\ Z_->KA,\ W_j>\gamma |a_j|,\,
     \max(W_1,W_2)>T A,\ V<\rho,\ 0<\mathcal E\le\xi A^2\}.
\]
Here $K,T\ge1$, $0<\rho<\omega_*/4$, $\xi>0$ are fixed
and $\omega_*=\min_i\omega_i$. Use
$z^-=\max(\{z_{li}:m_i<0\}\cup\{0\})$.

## 1. A choice of disjoint intervals

**Theorem.** There are fixed $M_0,C,D_g,\delta>0$ and a
positive step bound, depending on the data and cutoffs,
such that at any sufficiently small fixed step the following
holds. On a finite horizon choose **any** pairwise disjoint
nonempty intervals of steps $J=[a,b)$ whose pre-steps
satisfy $\mathcal X$. Impose the mild comparability condition
\[
     B_J=\max_{a\le k\le b} A_k
                        \le 2\min_{a\le k\le b} A_k .
\]
Include the terminal state $b$ in this test and in the
diameter $\Delta_J=\max_{a\le i,k\le b}\|a_i-a_k\|$.
The vector $a_i$ here is the readout vector at time $i$.
Charge each such interval
\[
      C_J=B_J\Delta_J+
               \sum_{k\in J}\eta\big(A_k^2R_{j,k}
                           + A_k|a_{l,k}|R_{l,k}\big) .        \tag{1}
\]
The indices $j,l$ in the sum are the ones at time $k$.
Let $\mathcal U$ be the union of the chosen step intervals.
For all choices,
\[
 \begin{split}
  \max_{k\le n}N_k^2+\sum_{k<n} S_k
      &\le C_{\rm init}
           +C\eta\left(\sum_J C_J+
                 \sum_{\substack{k<n\\k\notin\mathcal U}}
                            \eta\mathcal E_k\mathbf1_{\mathcal Y_k}\right),
                                                               \tag{2}\\
 \mathcal Y&=\mathcal X\cap
    \{z^->\delta A,\ \|g_k\|^2+\|g_{k+1}\|^2<D_g\mathcal E_k\}.
 \end{split}
\]
The initial constant is independent of the horizon and
choice of intervals. A finite uniform bound for the infimum
of the cost on the right over these choices gives convergence
to a finite balanced zero-readout endpoint, by the same
separator and square-summability argument as before.

In particular (1) does not charge cumulative negative
work on the interval. Its readout term uses the diameter
of the trajectory there, regardless of the number of
internal oscillations. The entire
[long balance construction](LONG-BALANCE-INTERVALS.md)
has $C_J=o(B_J^2)$ on its indicated interval, although
$\sum_{k\in J}\eta\mathcal E_k/B_J^2$ there grows without bound.
Indeed for its scale $M$ we have $B_J\sim M$,
$\Delta_J=o(M)$, $R_j=O(e^{-r})$ and $|a_l|/M=O(e^{-2r})$.
The second term of (1) divided by $M^2$ is therefore
$O(r^{-1/10}/M^2)$ for its specified length. This last
comparison concerns the cost on those finite trajectories.
There is no assumption that they meet the infinite-reversal
hypotheses of (2).

We first omit the gradient and $z^-$ tests from $\mathcal Y$.
Sections 2–4 establish the local clock comparison. Section 5
explains why an interval diameter can be used in a proof
involving many different subintervals. Section 6 restores
the other tests.

## 2. Deleted steps and the high clock

Work on a fixed band $cM\le A\le DM$, with $0<c<1<D$,
including both endpoints. Normalize by $M$, writing
$r=a/M$, $w_h=(u_h-u_{h,0})/M$, $b_{hi}=z_{hi}/M$ and
$E=\mathcal E/M^2$. Use a portion with no Z or W marks
and no shallow state, as defined by the
[hinge proof, §1](HINGE-COST-AT-THE-AXIS.md#1-where-the-replacement-is-needed).
A special pre-step has $V<\rho$ and $0<E\le\xi\|r\|^2$.
Its dominant row has all active margins strictly positive,
so the signs are opposite and all mistakes are exclusive
to the smaller row. Every special pre-step belongs to
$\mathcal X^0$, which omits only the low cutoff in
$\mathcal X$.

Keep **the same clock on every step** as in that proof.
At $E=0$ separate all exclusive inputs. At a special
step separate all weak-row exclusive inputs. Otherwise
separate none. Write $D_h$ for the separate sets,
$\mathcal T$ for the other inputs of the active union
and
\[
       p=\sum_{i\in\mathcal T}\beta_i+
                         \sum_h |r_h|\sum_{i\in D_h}\beta_i .
\]
Time increments are $\eta p$. The clock controls hidden
motion and the squared increments as in
[the earlier comparison](EXCLUSIVE-INPUT-CLOCK.md#1-a-modified-time-parameter):
$\|\Delta w\|\le C_{c,D}\eta p$ and
$\sum_h\|\Delta u_h\|^2\le C_{c,D}\eta^2 M^2 p$.
At special steps in particular
\[
          p\le C_{c,D}(A^2R_j+A|a_l|R_l)/M^2 .               \tag{3}
\]

Call the intersections of the chosen intervals with this
portion deleted blocks. They are special steps. Their
updates are unchanged. A block ending before its original
endpoint uses the actual shortened endpoints in all sums.
For a test interval use the normalized budget
\[
 \mathcal B=\sum\|\Delta r\|^2+
        \sum_{\rm special,\ not\ deleted}\eta E
       +\sum_{\rm deleted}\eta p+
         \sum_{\rm deleted\ blocks}\operatorname{diam} r .     \tag{4}
\]
Each diameter includes both endpoints including after
the last step of that block. In particular (4) controls
the same budget on every subinterval, using intersections.

First take sequences with $\eta\to0$, $M\to\infty$,
clock duration at most two, $E_{\rm start}\to0$,
$\mathcal B\to0$. Choose $e_*\downarrow0$ slowly enough
that $E_{\rm start}\le e_*$, $\mathcal B\le e_*^2$ and
$1/(eM^2)\le e_*/2$, with $e$ in this expression Euler's
number. We prove the following properties:
\[
 \begin{gathered}
       \sum_{\text{not deleted}}\eta E=o(1),\\
       \|r_t\|^2-\|r_s\|^2\ge-o(1)
                     \quad\text{uniformly for all }s\le t.    \tag{5}
 \end{gathered}
\]
Every state has a preceding or coincident pre-step with
$E\le e_*$ at clock distance $o(1)$ and readout distance
$o(1)$, allowing the initial state. Finally for total
clock duration at least one the squared-radius gain has
strictly positive lower limit.

## 3. Small-hinge anchors without a hinge sum on deleted blocks

Mark the pre-steps with $E\le e_*$ as anchors, including
the initial state. Consider maximal runs of pre-steps
with $E>e_*$. Ignore for the moment any run made entirely
of deleted steps. Take the others and prepend to each
its immediately preceding anchor, which exists. These
enlarged intervals are disjoint.

Their total ordinary duration (counting steps times
$\eta$) is bounded. Nonspecial steps within the runs
have $p=R\ge\omega_*/2$, and undeleted special steps
in them have total ordinary duration at most
$\mathcal B/e_*$. For an intersection $[a,b)$ of a
deleted block and one of these runs, use the
[squared-radius telescope](RESIDUAL-CLOCK-FIRST-PASSAGE.md#1-a-two-time-inequality)
\[
       \Delta\|r\|^2\le -2\eta E+
                         2\eta/(eM^2)+\|\Delta r\|^2 .
\]
It gives
\[
            e_* \eta(b-a)\le
              2D\,\operatorname{diam}_{[a,b]}r
                                      +\sum_{[a,b)}\|\Delta r\|^2 .
\]
Any fixed deleted block meets at most **two** runs that
include an undeleted step: one through each end, possibly
the same run. Every other run it meets is entirely deleted.
Thus the sum of these ordinary durations on deleted steps
is $O_D(\mathcal B/e_*)=o(1)$. Prepending one anchor per
run at most doubles the total duration.

The maximum duration of such an enlarged interval tends
to zero by the
[ordinary-window argument](HEIGHT-WEIGHTED-CLOCK.md#2-small-hinge-times-and-total-negative-work).
Indeed on any subsequence of positive limiting duration,
ordinary compactness gives zero limiting hidden velocity
and zero integrated hinge. All special pre-steps in the
run have negligible total ordinary duration as just
proved. Any other pre-step there with $V<\rho$ has
$E>\xi c^2$ and hence negligible duration as well.
The separator projection multiplied rowwise by $r_h$
then gives the same contradiction as in that proof.
The prepended step costs only $O(\eta)$ in duration.

On each enlarged interval the ordinary
[two-time comparison (6)](RESIDUAL-CLOCK-FIRST-PASSAGE.md#1-a-two-time-inequality)
bounds the hinge integral by
$d(e_*+1/(e M^2))+C d^2+\sum\|\Delta r\|^2/2$,
with $d$ its ordinary duration. Summing gives $o(1)$.
Outside these intervals, the undeleted special steps
cost at most $\mathcal B$ in hinge, and other undeleted
positive-hinge steps have total ordinary duration bounded
by the clock, with hinge at most $e_*$. This proves the
first line of (5).

Anchor distances on the enlarged intervals are $o(1)$
both in clock and in readout by the same two-time
comparison. An ignored run, wholly deleted, has clock
length at most $\mathcal B$ and readout oscillation at
most the sum of the diameters in (4), even when it
crosses consecutive deleted blocks. Allow also the
preceding single anchor step, of vanishing mesh and
readout jump. This proves the stated anchor property
and the same bounds between consecutive anchors, including
at the terminal state.

For the second line of (5) use the exact lower bound
$\Delta\|r\|^2\ge -2\eta E$ on undeleted steps. On
each deleted block or its intersection with the tested
subinterval, the total radial loss is at most $2D$
times its diameter. This proves the uniform lower bound.

## 4. Strict gain

Suppose the clock duration lies in $[1,2]$ and the
total normalized squared-radius change tends to zero.
By (5) the radius tends uniformly to a positive constant
after subselection. The
[reduction to an axis](HINGE-COST-AT-THE-AXIS.md#2-reducing-a-constant-radius-limit-to-one-axis)
still holds. In detail, a state with both magnitudes at
least some $b>0$ would have an interval on one side with
both magnitudes at least $b/3$ and fixed positive original
residual duration. To see this, go toward the farther
endpoint until either first reaches $b/2$ in decreasing
magnitude or the endpoint is reached. On that portion
$p\ge\min(1,b/3)R$ and $V\ge b^2/(9D^2)$ by the small
jumps. A drop in vanishing clock duration is impossible.
Move the earlier endpoint to its preceding anchor.
On the added interval the normalized readout stays
$o(1)$ from the earlier endpoint by §3, so the same
clock comparison with a smaller fixed constant holds
there too. This point matters for a long deleted run
in ordinary time. The original residual duration of
the extra interval is therefore $o(1)$.
The [active-union comparison (7)](RESIDUAL-CLOCK-FIRST-PASSAGE.md#1-a-two-time-inequality)
and constant norm exclude the drop, in either direction.

On an interior portion of fixed positive original
residual duration at most one, again move its start
to the preceding anchor. The original residual proof
then contradicts constant norm exactly as in the cited
axis reduction. Indeed it uses only a small initial
hinge, vanishing squared readout increments and a fixed
positive lower bound on $V$. Hence $\sup\min_h |r_h|\to0$,
and small jumps give a fixed dominant axis with $r_j$
converging uniformly to a nonzero constant and $r_l\to0$
uniformly. At every anchor the signs are opposite by
the nonshallow dominant wrong gate and small hinge.
The two opposite quadrants are separated at positive
radius. Thus all anchors have the same orientation, and
likewise all separate-input steps which themselves
have opposite signs.

The only change now needed to
[the smaller comparator](HINGE-COST-AT-THE-AXIS.md#3-a-smaller-comparison-coefficient)
is to sum each deleted block as a single readout
displacement. For clarity, take a continuum clock
time $s$ before the end, and nearby discrete anchors
$b$ converging to it. Use limits of translated gate
changes and the same local vector $d$ as in (4)
of that proof, with $d_j=r_{j,b}$. Its weak magnitude
is the smallest nonnegative magnitude in the prescribed
orientation needed for the constraints
\[
      |d_l|b_{li,b}\ge |r_{j,b}|b_{ji,b}-e_*/\omega_*
\]
at inputs of the wrong strong label with strictly
positive limiting strong height at $s$, including
infinite heights. The weak heights at those inputs
diverge, and $|d_l|\le |r_{l,b}|$. As there,
$y_i d\cdot b_{i,b}\ge-o(1)$ on all inputs, and
$|d_l|\le 8|r_{l,k}|$ at special pre-steps $k$ in
a sufficiently short fixed right neighborhood. The
latter follows by comparing strong and weak heights
to their values at the anchor and using strict positivity
of the strong-row margins on these pre-steps.

Test $d\cdot(r_t-r_b)$ on this neighborhood. On
undeleted steps retained terms give their increments
in gate heights paired with $d$, minus $o(1)$ by
the bounded integrated retained mass. Correct separate
terms are nonnegative. Wrong separate terms cost at
most eight times the first sum of (5). On all deleted
intersections the entire adverse contribution is
bounded by
\[
            \|d\|\sum_{\rm deleted\ blocks}\operatorname{diam}r=o(1)
\]
by telescoping each intersection. This proves the same
limiting inequality (6) of the axis proof, using just
undeleted retained terms. The omitted clock mass is
$o(1)$, so the weak limits of the bounded step densities
in clock time are unchanged.

Finally the integrated **positive** work
$\sum\eta\sum_i\beta_i[m_i/M^2]_+$ on undeleted steps
is $o(1)$ by the squared-radius telescope, constant
limiting radius, (5) and the diameter bound on the
signed radial changes of deleted blocks. Thus the
separate-input densities are supported on translated
gate ties as in
[the tangent argument](HEIGHT-WEIGHTED-CLOCK.md#4-strict-gain-on-the-modified-clock).
Indeed outside those ties any strict positive limiting
height on a separate input costs its clock mass times
a strictly positive amount in positive or negative work
on undeleted steps. The tangent identity and the local
comparison imply zero limiting hidden velocities. The
fixed-orientation separator still gives strictly positive
integrated gain. On special steps and at zero hinge this
is the same direct lower bound as in the hinge proof.
The other steps with $V<\rho$ and positive hinge
have $E>\xi c^2$ and vanish in duration by (5).
This contradiction proves strict gain.

## 5. Charging the two ends of each deleted block

Use the [restart argument](HEIGHT-WEIGHTED-CLOCK.md#5-restarting-and-summing-the-estimate)
with (4) on every tested piece. For sufficiently small
fixed $e_*$ the assumptions
$E_{\rm start}\le e_*,\mathcal B\le e_*^2$ and
$1/(eM^2)\le e_*/2$ give uniform strict gain for
durations from one to two and anchors of threshold
$e_*$ in every clock interval of length $1/3$. Indeed
the contrary gives a sequence as in §§2–4. On an
arbitrary no-mark, nonshallow portion with sufficiently
small (4) for the **entire** portion, the duration
before the first small hinge is bounded by the readout
telescope, and restarting between one and $3/2$ whenever
two units remain bounds total duration. Although a
deleted block can be cut repeatedly, the budget (4)
of **each** piece is at most that of the portion.
The coarse duration bound thus needs no bound for a
sum of diameters over all restart pieces. For the late
no-loss statement there are only boundedly many pieces
and a vanishing budget, so the same observation applies.
A late start obtains its first small-hinge state via
the ordinary preceding-window argument as in the
cited proof, independently of the deleted blocks.

For the full horizon put a point charge at the **first
and last pre-steps** of each chosen $J$, totaling
$B_J\Delta_J$ (one half on each, allowing coincidence).
On its steps also put the running cost in (1).
Off the intervals put $\eta\mathcal E$ on
$\mathcal X^0$. Denote these point and running charges
together by $P^0$, and let $P$ use the cutoff $M_0$ in
the off-interval terms. Thus $P$ sums to the total
charge in (2) before the additional tests. All chosen
interval steps have $A\ge M_0$.

If a band of states $cM\le A\le DM$ has its step set
**not** wholly inside a single chosen interval, every
nonempty intersection of its steps with such an interval
contains one of the two charged pre-steps of that interval.
Consequently on every no-mark, nonshallow portion within
the band we have
\[
               \mathcal B\le C_{c,D}\sum_{\rm band}
                                    (\|\Delta a\|^2+P^0)/M^2 . \tag{7}
\]
This uses (3) and $B_J\ge cM$ on any intersection.
The diameter need not be paid again at the ends of
the individual portions. If instead the band lies
wholly within one chosen interval, the band cost
(14) of [the two-height proof](TWO-WRONG-HEIGHTS.md#3-a-band-estimate-with-the-new-budget)
follows directly when the right side of (7) is bounded:
$\sum_h\|\Delta u_h\|^2\le C_{c,D}\eta^2 M^2 p$ on
every step and the running cost pays $\eta p$ in
normalized units. Use the exact imbalance identity.
This case needs no radial conclusion.

Thus use $\|\Delta a\|^2+P^0$ as the budget in the
two-height proof. For its band lemma only the clock
on the prefix before the first mark or shallow state
changes. Apply (7) to that prefix using the budget of
the full band. A significant internal excursion together
with its entrance and exit **cannot** lie inside one
chosen interval: it reaches at least $20M$ from below
$M$, and the radius ratio inside a chosen interval is
at most two. Thus (7) applies in particular on its
last descent, where the late no-loss conclusion was
used to find an anchor. All further chain arguments
use only this conclusion, the band lemma and the
squared increments. All counting arguments require
nonnegative step charges and an upper bound on the
excess below the cutoff on an entering step. That
excess is at most $\xi\eta M_0^2$ as before. Applying
the same level count, shell summation and absorption
proves (2) before the two extra tests. In the use of
this argument on every prefix, shorten any block
crossing the prefix end and assign its two charges
anew. Comparability persists, and its diameter,
maximum radius and running sum cannot increase.
Thus every resulting prefix budget is bounded by
the original full-horizon budget.

## 6. The height and gradient tests

In the off-interval charge restore the test
$z^->\delta A$ by
[the small-height comparison](EXCLUSIVE-HEIGHT-TEST.md#1-small-heights-cost-little-on-the-modified-clock).
Indeed the missing normalized hinge on special
undeleted steps is at most $(2D\delta/\omega_*)$
times their clock duration. Thus in (7) one may add
$C_{c,D}\delta$ times the duration of the portion.
On each piece of duration at most two choose $\delta$
sufficiently small relative to the common coarse
threshold before restarting. The resulting bounded
total duration restores a vanishing (4) on the entire
portion for the sequential late-start argument with
$\delta\to0$. As in the cited proof take this further
cutoff to zero simultaneously with the relative
budgets in the finite chain contradictions. The
level factor and the chain counting coefficient there
are fixed independently of this cutoff, so a single
positive $\delta$ and suitable step and budget
thresholds can finally be chosen. A band wholly
inside a chosen interval needs no such argument.

Lastly, after (2) with the height test and without
the gradient test is proved, choose $D_g$ exceeding
four times its right-side coefficient. At each failed
test before the last step use at most one quarter of
$S_k+S_{k+1}$ and absorb. At the terminal pre-step the
possible excess is at most $C\xi\eta^2\max_{k\le n}N_k^2$,
also absorbed at small step.

## 7. Finite checks and limitations

Independent AI review checked the endpoint charges,
positive-hinge run intersections, the axis comparison
and the order of the thresholds. The replay checked
2,046 endpoint cases, 37,886 run lists, 16,800
diameter windows, 1,680 clock comparisons and
12,600 hinge windows. Run
`python -B verify_o8_grouped_displacement.py` for
the two-endpoint charges, ordinary-run intersections
and the finite diameter and clock bounds. The tests
do not verify the compactness arguments by computation.
No uniform bound on the optimized sum in (2) is proved.
In particular intervals with rapidly changing readouts
or a large cumulative clock remain possible obstructions.
