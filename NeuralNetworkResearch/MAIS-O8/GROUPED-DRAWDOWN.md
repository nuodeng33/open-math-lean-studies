# O8 — one-sided readout changes over a cancellation interval

Use the hypotheses, notation and choices of intervals $J$
in [the grouped estimate](GROUPED-DISPLACEMENT.md#1-a-choice-of-disjoint-intervals).
Thus all pre-steps in $J$ satisfy $\mathcal X$, the readout
norm throughout the block including the last state lies
between $B_J/2$ and $B_J$, and $j,l$ are the larger and
smaller readout indices at the step in question. Recall
that the two readout signs are opposite at every such
pre-step.

**Theorem.** In (2) of that estimate one may replace
the interval charge by
\[
 \begin{split}
 C_J&=D_J+
       \sum_{k\in J}\eta(A_k^2R_{j,k}+A_k |a_{l,k}|R_{l,k}),\\
 D_J&=\sum_{h=1}^2\max_{a\le x\le y\le b}
                           (a_{h,x}^2-a_{h,y}^2),
                 \qquad J=[a,b).                             \tag{1}
 \end{split}
\]
Here $a_{h,x}$ is row $h$'s readout at state $x$.
In particular the readout term counts only the largest
drawdown of each squared magnitude within a block.
Repeated changes inside its range are free, as is a
pure increase. It is bounded by $4B_J$ times the
readout diameter. As in the grouped estimate all
constants in the global bound and the extra height and
gradient tests are chosen for the new costs.

For every such block one may instead use the endpoint cost
\[
              D_J+B_J\sum_{h=1}^2\|u_{h,b}-u_{h,a}\| .        \tag{2}
\]

## 1. Anchor comparison with one-sided changes

In the local clock budget
[(4) of the grouped proof](GROUPED-DISPLACEMENT.md#2-deleted-steps-and-the-high-clock)
use $D_J/M^2$ on each shortened deleted block in place
of the diameter of $r=a/M$. Write $D_r(J)=D_J/M^2$.
The new quantity still dominates its analogue on every
subinterval. In particular on every subinterval of $J$
the drop of $\|r\|^2$ costs at most $D_r(J)$.

Use the same bounded clock pieces and vanishing budget
sequences as in that proof. For a maximal run of
$E>e_*$ including an undeleted step, the ordinary time
of its intersection $[x,y)$ with a deleted block
satisfies
\[
     e_*\,\eta(y-x)\le D_r(J)+
                                \sum_{[x,y)}\|\Delta r\|^2 .
\]
Each block is used at most twice by runs of this kind.
Therefore the [ordinary duration and integral proof](GROUPED-DISPLACEMENT.md#3-small-hinge-anchors-without-a-hinge-sum-on-deleted-blocks)
gives
\[
 \sum_{\rm undeleted}\eta E=o(1),\qquad
       \|r_t\|^2-\|r_s\|^2\ge-o(1)
                   \quad\text{uniformly on every }[s,t].      \tag{3}
\]
Indeed use the one-sided squared-radius bound on each
deleted intersection for the latter assertion. Every
state has a preceding anchor close in clock time. These
claims need no two-sided control on the readout changes.

To prove strict gain suppose the normalized squared
radius tends uniformly to a positive constant, as in
[the strict-gain argument](GROUPED-DISPLACEMENT.md#4-strict-gain).
This is the only case where closeness in the readouts
to a preceding anchor is needed. A run entirely deleted
has clock length $o(1)$. On each of its subintervals
both individual squared magnitudes can fall by at most
the sum of the normalized drawdowns, which is $o(1)$,
including across consecutive deleted blocks. Since
their sum is asymptotically constant, both can rise
by only $o(1)$ as well. Thus the individual absolute
magnitudes have vanishing oscillation, by taking square
roots. Each signed coordinate then has vanishing
oscillation since the largest single jump tends to zero:
a change of sign passes arbitrarily near zero. Allow
one preceding anchor step. On all remaining anchor gaps
the original ordinary-time estimate already gives
vanishing oscillation. This proves the required
readout comparison at the anchors. In particular it
applies to a preceding anchor used in reducing the
constant-radius limit to one axis.

## 2. Paying the deleted part of the axis comparison

Apply the [axis argument](HINGE-COST-AT-THE-AXIS.md#2-reducing-a-constant-radius-limit-to-one-axis)
as in §4 of the grouped proof. Let $d$ be the local
comparison vector of
[(4) of that argument](HINGE-COST-AT-THE-AXIS.md#3-a-smaller-comparison-coefficient).
Use the fixed short clock neighborhood of the anchor.
At every special pre-step $k$ therein, including the
deleted ones,
\[
   d_h r_{h,k}\ge0,\qquad |d_h|\le8|r_{h,k}|,\quad h=1,2 .
\]
This bound is (5) there for the weak row and uniform
convergence to a nonzero constant for the strong row.
The signs at special steps agree with the anchor since
they are opposite on each pair and the strong sign is
fixed.

Consider the intersection $[x,y)$ of a deleted block
with the comparison window. The scalar product
$d\cdot(r_y-r_x)$ is bounded below by
\[
            -8 D_r([x,y))-16\|\Delta r_{y-1}\|^2 .           \tag{4}
\]
Indeed if the endpoint sign in a row is the same as
at $x$, a decrease costs at most
$8 |r_{h,x}|(|r_{h,x}|-|r_{h,y}|)$, bounded by eight
times the corresponding drawdown. In the other case
the last pre-step has the original sign because all
the pre-steps are special. Both $|r_{h,y-1}|$ and
$|r_{h,y}|$ are at most $|\Delta r_{h,y-1}|$. Bound
the adverse change through $y-1$ by its drawdown.
The final step by itself costs at most
$8|\Delta r_{h,y-1}|^2$ by the comparison at $y-1$.
This proves (4) with slack. Each exit step is used
only once. Hence the total adverse contribution tends
to zero even with arbitrarily many blocks.

For the support of the separate-input densities the
integrated positive work on undeleted steps must vanish.
This uses only a **lower** bound on net radial changes
of the deleted blocks. Indeed the undeleted steps'
total signed change in squared radius is at most
the full change plus the sum of the deleted drawdowns,
which is $o(1)$. Now apply the exact square telescope
and the first assertion of (3). This gives vanishing
positive work as required. The tangent and separator
contradiction proving strict gain is unchanged.

All restart arguments continue to use clock closeness
to the preceding anchors. Before invoking the constant
radius argument they require only integral control and
the lower radial bound in (3). In particular the
late-start use of ordinary-time compactness involves
no new assumption on deleted subintervals. Charge $D_J$
in equal halves to the first and last pre-steps of $J$,
using the same pre-step twice at length one.
[The endpoint accounting](GROUPED-DISPLACEMENT.md#5-charging-the-two-ends-of-each-deleted-block)
therefore applies with the new cost. The low-cutoff,
exclusive-height and two-gradient arguments also apply
unchanged. This proves (1).

## 3. Paying the clock by the signed separator

Take the step small enough that $\eta\xi<1$. On every
pre-step in $J$ we have
\[
 a\cdot a'=A^2+\eta\sum_i\beta_i m_i\ge A^2-\eta\mathcal E
                                          \ge (1-\eta\xi)A^2>0.
\]
All pre-steps have opposite readout signs. A transition
between the two possible opposite-sign quadrants would
violate the strict scalar product bound. Thus there is
a single sign vector $\sigma$ on all pre-steps of $J$.
The sign at the terminal state $b$ is immaterial.

Write $v=(0,-1,1)$ and take $[x,y)\subseteq J$. Since
$1\le y_i v\cdot x_i\le L$,
\[
       \sum_{x\le k<y}\eta |a_{h,k}| R_{h,k}
                   \le \sigma_h v\cdot(u_{h,y}-u_{h,x}).
\]
Both rows are important, including when the smaller
readout is extremely small. Consequently the running
term of (1) on this interval costs at most
$\sqrt 2 B_J\sum_h\sigma_h v\cdot(u_{h,y}-u_{h,x})$,
since $A\le\sqrt2 |a_j|$. This proves (2) with
adjusted constants. In particular one may use the
diameter of each hidden trajectory in place of the
corresponding endpoint distance. The proof applies the
point and running charge argument first and bounds that
running sum **after** the global estimate. Thus the use
of net hidden motion does not leave uncovered the cost
on subintervals that avoid a block's two endpoints.

The result gives no uniform bound on how far the hidden
rows move within an arbitrary cancellation interval.
For example a large one-directional change could still
cost a large amount even if both readouts remain almost
constant. Run `python -B verify_o8_grouped_drawdown.py`
for finite checks of the new inequalities. The replay
passed 17,052 drawdown tests, 8,232 adverse exits,
11,880 block comparisons, 1,024 quadrant tests and
2,400 separator comparisons. The limiting
clock and convergence implications are analytic.
