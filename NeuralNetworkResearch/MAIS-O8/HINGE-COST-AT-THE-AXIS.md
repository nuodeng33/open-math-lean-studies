# O8 — a high cost measured by the actual negative margins

Use the [two-survivor setting](TWO-WRONG-HEIGHTS.md)
at positive diversity for $L\ge4$, with two infinitely
reversing readouts, neither zero at finite times. Use
$A=\|a\|$, $N$ the joint parameter norm, $S$ the sum
of the squared readout and hidden increments, $Z_i,W_i$
the maximum gate and wrong gate on row $i$, $Z_-=\min Z_i$,
$R$ the residual on the active union and
$V=\sum a_i^2 R_i/(A^2R)$. The larger readout in
absolute value has index $j$ (ties by index) and the
other has index $l$. Write
\[
        \mathcal E=\sum_i\omega_i[-m_i]_+,\qquad
        m_i=y_i\sum_h a_h z_{hi},\qquad
        \beta_i=\omega_i/(1+\exp m_i).
\]
Use the grid constant $\gamma$ of the
[shallow-gate estimate](MACROSCOPIC-WRONG-GATE.md#1-a-one-row-finite-estimate).

**Theorem.** Fix $K,T\ge1$, $0<\rho<\omega_*/4$ and
$\xi>0$, where $\omega_*=\min_i\omega_i$. There are
$M_0,C$ and an upper step bound, depending on these
parameters and the data, such that for every sufficiently
small fixed step and every horizon
\[
 \begin{split}
   \max_{k\le n}N_k^2+\sum_{k<n}S_k
       &\le C_{\rm init}+C\eta^2\sum_{k<n}
                                  \mathcal E_k\mathbf1_{\mathcal X_k},\\
 \mathcal X=\{ A\ge M_0,\quad Z_->K A,\quad
       &W_j>\gamma|a_j|,\quad \max(W_1,W_2)>T A,\quad
               V<\rho,\quad 0<\mathcal E\le\xi A^2\}.          \tag{1}
 \end{split}
\]
The constant $C_{\rm init}$ can depend on the trajectory.
In particular finite accumulated negative work on these
states suffices for convergence to a finite balanced
zero-readout endpoint. On every charged state
\[
            \mathcal E=|a_l|\sum_{m_i<0}\omega_i z_{li}.
\]
All these mistakes are exclusive to the smaller row.
This retains its **own** magnitude, however small, instead
of multiplying an exclusive height by the joint radius.
The large-activation and collinearity conclusions of
[the cancellation proof](HIGH-CANCELLATION.md#4-structure-at-every-remaining-charged-state)
still apply. No summability assumption is used to prove (1).

## 1. Where the replacement is needed

Use the [finite bands and returns](TWO-WRONG-HEIGHTS.md#3-a-band-estimate-with-the-new-budget)
of the two-wrong-heights proof. Let $\mathcal X^0$
omit only $A\ge M_0$ in (1). Use budget
\[
             Q=\|\Delta a\|^2+\eta\mathcal E\mathbf1_{\mathcal X^0}.
\]
It suffices to prove the clock estimates on portions
with no Z or W mark and no shallow dominant state.
That is, $Z_->K A$, the two signs are not opposite
with both wrong heights bounded by $TA$, and
$W_j>\gamma|a_j|$. On any state here with $V<\rho$
the active inputs on $j$ have strictly positive margins,
so the signs are opposite by this last wrong-gate bound.
Thus $\max(W_1,W_2)>TA$ automatically there.

In a fixed band $cM\le A\le DM$ including both endpoints,
write $r=a/M$, $b_{hi}=z_{hi}/M$,
$w_h=(u_h-u_{h,0})/M$ and $E=\mathcal E/M^2$. On
the indicated portions modify the
[height-weighted clock](HEIGHT-WEIGHTED-CLOCK.md#1-the-new-clock)
as follows. Treat **every** step with
$V<\rho,\ 0<E\le\xi\|r\|^2$ as special. Separate all
exclusive inputs of $l$ on a special step, all exclusive
inputs at $E=0$, and none otherwise. All other active
inputs are retained. Denote the sets by $D_h$ and
$\mathcal T$. Clock increments are
\[
         \eta p=\eta\left(\sum_{i\in\mathcal T}\beta_i+
                          \sum_h |r_h|\sum_{i\in D_h}\beta_i\right).
\]
They are positive with vanishing mesh as $\eta\to0$.
Hidden velocities are uniformly bounded on this clock.
On a sequence with $\eta\to0$, $M\to\infty$, clock
duration at most two, assume for $e_*\downarrow0$
\[
       E_0\le e_*,\qquad
       \sum\|\Delta r\|^2+\sum_{\rm special}\eta E\le e_*^2 . \tag{2}
\]

The [small-hinge anchor proof](HEIGHT-WEIGHTED-CLOCK.md#2-small-hinge-times-and-total-negative-work)
applies unchanged with $\epsilon=e_*$. To make the
dependence precise, special pre-steps at $E>e_*$
cost at most $e_*$ in total ordinary time by (2).
Nonspecial pre-steps there have $p=R\ge\omega_*/2$.
The only nonspecial ones with $V<\rho$ have
$E>\xi c^2$, negligible on a positive limiting
ordinary run by ordinary-time compactness. Thus
the separator still excludes any such run, and
summing the ordinary two-time inequality through the
preceding anchors gives
\[
                       \sum\eta E=o(1).                        \tag{3}
\]
The case of special steps outside those runs follows
directly from (2). As before the anchors $E\le e_*$
have a common opposite-sign orientation $\sigma$
and are uniformly close in ordinary time to every
state. Normalized readouts differ by $o(1)$ between
a state and its preceding anchor. At every step with
separate inputs the signs agree with $\sigma$ exactly.
The terminal state need not have the mark properties.

By $\sum_i\beta_i m_i\ge-\mathcal E$ and (3) the
normalized squared radius loses at most $o(1)$ on
every subinterval. It remains to prove strict gain
for clock durations between one and two. A direct
use of the earlier two-time bound would introduce
a possibly unbounded ratio of two weak readouts.
We handle this by changing the comparison vector.

## 2. Reducing a constant-radius limit to one axis

Suppose along a subsequence with limiting clock duration
in $[1,2]$ the total squared-radius change tends to zero.
The radius then tends uniformly to a positive constant,
after subselection. Suppose some states have both
$|r_i|\ge\delta>0$. Choose a time direction with at least
half the clock interval available and stop at the first
drop of either magnitude to $\delta/2$ or less, or at
the endpoint. Jumps are $o(1)$. Along this part
$p\ge\min(1,\delta/3)R$ and
$V\ge(\delta/(3D))^2$ for all sufficiently late members.

This part has clock duration bounded away from zero.
If it ended at a drop in vanishing clock duration, its
original residual duration $\sum\eta R$ would also vanish.
Move its earlier endpoint to its preceding anchor,
adding $o(1)$ ordinary duration and changing its readout
by $o(1)$. The [original residual comparison (7)](RESIDUAL-CLOCK-FIRST-PASSAGE.md#1-a-two-time-inequality)
using **all active inputs** now bounds the scalar product
of the earlier normalized vector with its change from
below by $-o(1)$. The asymptotically constant norm forces
the vector change to vanish. This contradicts the drop,
in either direction of time.

Take an interior subinterval of fixed positive original
residual duration, at most one, using the vanishing mesh.
It exists since $p\le\max(1,D)R$. Its start may again
be moved to its preceding anchor. Now
[the original radial proof](RESIDUAL-CLOCK-FIRST-PASSAGE.md#32-radial-growth)
excludes constant radius on this subinterval: in (14)
there use the lower threshold smaller than
$(\delta/(3D))^2$ and allow the added $o(1)$ initial
duration as the exceptional part. Its argument with
(17) gives a Lipschitz limit, the hidden derivative
identity forces zero hidden velocity and the positive
separator projection contradicts it. The same proof
applies to any fixed positive limiting duration, since
the only use of the lower bound one in that contradiction
is to have a nonempty limit interval.

Thus $\sup_k\min_h |r_{h,k}|\to0$. Small jumps and
the lower radius bound prevent a change of dominant
axis or dominant sign. We can take one fixed $j$ with
$r_j$ tending uniformly to a nonzero constant of
sign $\sigma_j$, and $r_l\to0$ uniformly. In particular
these readouts have uniform limits even though no
a priori modulus in the new clock was assumed.

## 3. A smaller comparison coefficient

Extract uniform limits of hidden displacements and
translated gate changes in the new clock, and weak
limits of the densities, as in
[the height-weighted proof](HEIGHT-WEIGHTED-CLOCK.md#4-strict-gain-on-the-modified-clock).
In particular each normalized height $b_{hi}$ either
has a finite continuous limit or tends uniformly to
infinity. Only changes of heights are used as test
functions. Write $B_i$ for the limiting vector of
gate changes relative to the initial heights.

Fix a continuum time $s$ strictly before the end. Take
anchor indices $b$ whose clock times approach $s$.
Form the set $I_s$ of inputs of label $-\sigma_j$
whose normalized **strong** height at $s$ has strictly
positive limit, allowing infinity. At these anchors
\[
        |r_{l,b}| b_{li,b}\ge |r_{j,b}| b_{ji,b}-e_*/\omega_* .
\]
Consequently each $b_{li,b}$ for $i\in I_s$ tends to
infinity. Define
\[
 \alpha_b=\max\left(\{0\}\cup
       \left\{\frac{[|r_{j,b}| b_{ji,b}-e_*/\omega_*]_+}
                         {b_{li,b}}:i\in I_s\right\}\right),
 \qquad d_j=r_{j,b},\quad d_l=\sigma_l\alpha_b .              \tag{4}
\]
Use sufficiently late members so the denominators
are positive. We have $0\le\alpha_b\le |r_{l,b}|$.
The fixed comparison vector $d$ has
$y_i d\cdot b_{i,b}\ge-o(1)$ on all inputs. For
$-\sigma_j$ outside $I_s$ the strong height is $o(1)$
at this anchor. On $\sigma_j$ the smaller weak
coefficient only improves the margin. On $I_s$ use (4).

There is a fixed short clock neighborhood to the right
of $s$ such that at **every special pre-step** $k$
from the anchor through this neighborhood
\[
                            \alpha_b\le C |r_{l,k}| .          \tag{5}
\]
Indeed for $i\in I_s$ the strong height stays at least
half its anchor value, by bounded gate speeds and
finiteness, and the weak height stays at most twice
its anchor value since it diverges. The strong readout
stays at least half its anchor magnitude. Since the
strong gate is active, at a special step its margin
is positive. Thus
$|r_{l,k}|b_{li,k}\ge |r_{j,k}|b_{ji,k}$, proving
(5) with $C=8$. For empty $I_s$ the claim is automatic.
The neighborhood may depend on $s$ and the limit paths.
It is chosen before passing to the limit in a comparison
on that neighborhood.

For any endpoint $t$ in this neighborhood compare
$r_t-r_b$ with $d$ (using the corresponding grid
endpoint). Retained terms are bounded below by their
gate changes paired with $d$, minus $o(1)$ integrated
against bounded total retained mass. Correct separate
terms are nonnegative. The adverse separate terms on
special steps have total magnitude at most
\[
           8\sum_{k,i:\ m_{i,k}<0}\eta\beta_{i,k}
                                      [-m_{i,k}/M^2]=o(1)
\]
by exclusivity, (5) and (3). As $d$ tends to the same
limit as $r_b$, the resulting local comparison is
\[
       0\ge\int_s^t\sum_i\lambda_i(u)y_i\,
                     r(s)\cdot(B_i(u)-B_i(s))\,du             \tag{6}
\]
with $\lambda_i$ the limiting retained densities.
This is the needed replacement for the earlier
unweighted comparison.

## 4. Returning to the original estimates

Equation (3) and the constant-radius telescope give
vanishing integrated positive work too. Thus the
separate densities have support only at translated
ties as in §4 of the height-weighted proof, for either
sign of an exclusive contribution. Its tangent identity
then gives, on dividing the right side of (6) by
$(t-s)^2/2$ and letting $t\downarrow s$, the sum of
squared hidden speeds at almost every $s$. Hence those
speeds are zero. The fixed-orientation separator there
has strictly positive integrated lower bound: at a
special step its gain is at least
$\min(1,c/\sqrt2)\eta p$, at a zero hinge at least
$\min(1,c)\eta p$, and the remaining steps have
$V\ge\rho$ except for the negligible time with
$E>\xi c^2$. This is a contradiction, proving strict
gain.

The [common-threshold restart and late-start proof](HEIGHT-WEIGHTED-CLOCK.md#5-restarting-and-summing-the-estimate)
uses exactly (2)–(3), anchor density and strict gain
to give the finite squared hidden cost and late
no-loss estimate on the specified portions. These
supply the third input in
[the band and return proof](TWO-WRONG-HEIGHTS.md#3-a-band-estimate-with-the-new-budget).
All other parts use only the squared readout increments
and nonnegativity of the new cost. The excess below
the lower cutoff on an entering step is at most
$\xi\eta M_0^2$, absorbed by decreasing the step
threshold. This proves (1).

The remaining question includes whether the negative
work in (1) can accumulate indefinitely when the
smaller readout is held near zero by the other row.
The estimate alone does not control the ordinary
probability limit in the original problem.

## 5. Checks

Independent AI review developed and checked the change
of comparator and the argument excluding an interior
readout interval. Run
`python -B verify_o8_hinge_axis.py`. The [rational replay](verify_o8_hinge_axis.py)
checks 1,600 anchors, including 1,535 strict reductions,
and 6,400 bounds for exclusive negative terms. These
prescribed scalar data check (4)–(5) and its use on
exclusive mistakes. They do not implement the limits
or assert that the prescribed data are trajectories.
