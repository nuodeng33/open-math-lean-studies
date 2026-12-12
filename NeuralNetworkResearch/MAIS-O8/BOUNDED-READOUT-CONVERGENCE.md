# O8 — convergence of two survivors with bounded readouts

Use the simultaneous logistic iteration at $L\ge4$ and
$0<\varepsilon\le1$ with any fixed finite initial width and
an absolutely continuous initialization. Use the notation of
[the mixed switch proof](MIXED-SWITCH-INTERVALS.md). A unit
survives if it never becomes inactive on all training inputs.
On a tail after the last death, only the survivors contribute
to training.

**Theorem.** Fix $H\ge1$. For all sufficiently small fixed
positive steps depending on the data, width and $H$, almost
surely on the event that exactly two units survive and their
joint readout norm is eventually at most $H$, the parameters
converge to a finite balanced endpoint with zero surviving
readouts. There is **no bound on initial, intermediate or
limiting hidden vectors** in the hypotheses. In particular
the size of a rectified training gate is unrestricted.

Section 6 gives the corresponding deterministic finite-interval
energy inequality, including intervals followed by escape.
The step bound is for a prescribed readout cap. This is
not a claim for the union of all caps at one step. The
theorem concerns parameter convergence. If the probe
logit tends to zero, the strict verdict needs a further
argument.

## 1. Beginning a segment at a correct-only switch

Write $A=\|a\|$ and $I=\sum_j\|u_j\|^2-A^2$. Recall
\[
 \begin{split}
 U_{ji}&=u_j\cdot x_i,\qquad z_{ji}=[U_{ji}]_+,\qquad
 m_i=y_i\sum_j a_j z_{ji},\qquad
 \beta_i=\omega_i/(1+\exp(m_i)),\\
 R_j&=\sum_{i:z_{ji}>0}\beta_i,\quad
 g_j=\sum_i y_i\beta_i z_{ji},\quad q=\|g\|^2,\quad
 d_j=a_j^2R_j,\qquad d=\sum_j d_j,\qquad d_2=\sum_j a_j^2R_j^2 .
 \end{split}
\]
In the subscript $d_j$ the letter $j$ denotes one specified
row, while $d_2$ without a row designation always denotes
the last sum. We will name the two rows $j,l$.
As usual $B=2L+1$ bounds the input norms. Put
$Q=\sum q$, $D=\sum d$, $D_2=\sum d_2$ on a segment,
summing over pre-steps, and write
$\mathcal Q=\eta Q,\mathcal D=\eta D,\mathcal D_2=\eta D_2$.

Reset on the specified tail. Discard the null sets of
finite-time zeros and the exceptional set in
[the correct-only row theorem, §4](CORRECT-ONLY-LARGE-ROW.md#4-application-to-two-bounded-readouts).
Thus a surviving row of norm at least $D_0H$ in its
hidden vector always has a wrong activation, with $D_0$
the grid constant of that theorem. We work on these paths
throughout, including when estimating a finite prefix.
The reset can be localized by countably many starting times.

Use the [switch marks S](MIXED-SWITCH-INTERVALS.md#1-statement),
with mixed marks taking priority. Consider a pure S at
time zero of a segment, with row $j$ and partner $l$.
By the correct-only theorem, $s=\operatorname{sgn}(a_{j,0})
=\operatorname{sgn}(a_{l,0})$ and $\|u_{j,0}\|<D_0H$.
With $m=\log(\omega_*/t_s-1)$ arbitrarily large through
the choice of the switch threshold, define
\[
    P=\max_{y_i=s} z_{li,0},\qquad N=\max_{y_i=-s} z_{li,0},
                \qquad |a_{l,0}|P\ge 3m/4 .                  \tag{1}
\]

Fix an arbitrary $\Lambda\ge1$. For a segment starting
at this mark impose only
\[
                     \mathcal Q+\mathcal D\le\Lambda .          \tag{2}
\]
Individual imbalance changes in absolute value on any
prefix are at most $(1+B^2)\eta\Lambda$ by the simultaneous
square identity. We take this quantity at most one.
Consequently
\[
       \|u_j\|\le C_H,\qquad
       \|u_l\|\ge D_0 H,\qquad R_l\ge r_H>0                  \tag{3}
\]
throughout, for large enough $m$, with constants independent
of $\Lambda$. Indeed the first bound follows by adding
$H^2+1$ to the initial hidden square, and the second uses
$\|u_{l,0}\|\ge P/B$. A wrong active gate of $l$ has
margin at most $B C_H H$ because the partner is bounded.
We may use $r_H=\omega_* /(1+\exp(B C_H H))$.

## 2. A large gradient or a persistent dominant label

For any prescribed $G_0>0$, by taking $m$ sufficiently
large depending on $G_0,\Lambda$ and then the step small,
every step of (2) satisfies
\[
               s a_l>0\quad\text{or}\quad\sqrt q\ge G_0 .      \tag{4}
\]
In the first alternative all inputs of label $-s$ have
margin at most $BC_H H$, hence residual at least $r_H$.
We do not assume that the partner stays away from zero.

### Comparable wrong activation

Fix a small constant $\kappa>0$ to be chosen below. If
$N\ge\kappa P$, work while $s a_l\ge |a_{l,0}|/2$ and
the original maximizing wrong gate is at least $N/2$.
The wrong part of $s g_l$ contributes at most $-r_H N/2$.
The correct part is at most $C/|a_{l,0}|$, by the bounded
partner and boundedness of $x/(1+\exp(x-BC_HH))$ for
$x\ge0$. Thus $s g_l\le-r_H N/4$ for large $m$.
On these pre-steps total readout variation is at most
$4\Lambda/(r_H N)$, and their elapsed step length
(sum of $\eta$) is at most $16\Lambda/(r_H N)^2$.
The hidden movement is at most $BH$ times this length.
Since $N |a_{l,0}|\ge3\kappa m/4$, these estimates preclude
either first failure, including the step into it. This
proves (4) here.

### Small wrong activation

We give the details to avoid an assumption of uniformly
large $|a_l|$. Constants denoted by $C$ in this paragraph
can depend on the data, $H,\Lambda$ but not on the large
gap factors chosen next. Put $D_*=\max(1,N)$. For fixed
$R>1$ there is a
\[
               b\in\{D_*,R D_*,\ldots,R^{L^2}D_*\}
\]
such that no initial row-$l$ gate lies strictly between
$b$ and $Rb$. There are at most $L^2$ input gates.
Call those initially at least $Rb$ large and all others
small, keeping the designation fixed. Large gates all
have label $s$. Choose $\kappa$ small and $m$ large after
$R$ to ensure $Rb<P/2$ in this case $N<\kappa P$.

Stop if row $l$ has moved a distance $K b$, or at the
end of the segment. Including the last step, displacement
is at most $(K+1)b$ for small step. For $R$ sufficiently
large depending on $K$, every large gate is at least
$Rb/2$ and the largest is at least $P/2$ throughout.
Every small gate has height at most $(1+B(K+1))b$.
When $sa_l<0$ the positive contribution to $s g_l$
at the latter large maximum is at least $r_H P/2$ and
all negative contributions together cost at most
$(1+B(K+1))b$. Take $R$ large so $s g_l\ge r_H P/4$
on those steps. This already gives (4) up to the stop.

Split the hidden increments on $l$ into small-input
vectors $v_k$ and large-input vectors $e_k$. Write
\[
         U=B\sum_{k}\eta |a_{l,k}|
                         \sum_{i\ {\rm large}}\beta_{i,k}
\]
through the stop. It bounds total variation of the
$e_k$. On every prefix the negative part of the radial
work from large gates is bounded by $C$. Such work occurs
only at reversed sign, has absolute size at most
$2\eta HP$ per step and their elapsed length is at most
$16\Lambda/(r_H P)^2$. The total signed radial work
$\sum u_{l,k}\cdot(v_k+e_k)=\sum\eta a_{l,k}g_{l,k}$
on a prefix is at most $H^2/2$ by the readout square.
In particular
\[
                     \sum u_{l,k}\cdot v_k\le C               \tag{5}
\]
on every prefix, independently of $K,R$.

For a lower bound project onto the span of all small
inputs active on this row by the stop. The initial
functionals there are at most $b$ and at least
$-B(K+1)b$, by the first use of each input. Inverting
one of finitely many bases shows the projected vector
has norm at most $C_K b$ throughout. Expanding the
projected square, using $\sum\|v_k+e_k\|^2\le B^2\eta\Lambda$
and the bound on $e_k$, gives
\[
                 \sum u_{l,k}\cdot v_k\ge-C_K(b^2+bU).
\]
It follows that the sum of **absolute** radial work
from large gates is at most $C_K(b^2+bU)$, by the
total upper bound and the negative-part estimate above.
Each such gate has height at least $Rb/2$, so
$U\le(C_K/R)(b+U)$. Increase $R$ to have $U\le b$.

Apply the [projected displacement lemma](SAME-ROW-RETURNS.md#1-a-projected-estimate-for-perturbed-steps)
with scale $b$, (5), $\sum\|e_k\|\le b$ and
$\sum\|v_k\|^2\le B^2\eta\Lambda$. This bounds the
whole displacement by $C b$ independently of $K,R$.
Choose $K>C+1$ first, then $R$ large as above, then
$\kappa$ small, finally $m$ large including the comparable
case. A stop by displacement is impossible. Thus (4)
holds on the entire segment.

## 3. Charging only the inputs of the opposite label

Fix $0<\epsilon<1$, to be taken sufficiently small
depending on the data. We prove that on (2)
\[
       D\le\epsilon Q+C_a A_n^2/\eta+C_b D_{\rm paid},
       \qquad
       D_{\rm paid}=\sum_k(a_l^2+a_j^2\mathbf1_{\rm deep}).   \tag{6}
\]
All constants in (6) can be fixed before $\Lambda,t_s$.
Here deep means that some input with label $-s$, residual
at least $r_H$ and height at least $\delta |a_j|$ is
present on $j$. The constant $\delta>0$ will be small.
The orientation $s$ is that at the start, including
after any sign changes. Define $w=s a_j$, $g=s g_j$.

The primitive $f(w)=w|w|/2$ has 1-Lipschitz derivative
$|w|$. Since $w_0>0$, telescoping its Taylor inequality
and using $|wg|=|w|g+2|w|[-g]_+$ gives
\[
 V:=\sum |wg|\le A_n^2/(2\eta)+\eta Q/2
                                      +2\sum |w|[-g]_+ .       \tag{7}
\]
This uses the terminal square only. For any small fixed
$\nu>0$ the last sum without the factor two is at most
\[
                   \delta D_j+\nu Q+C_\nu D_{\rm paid},
                 \qquad D_j=\sum d_j .
\]
Indeed on the large-gradient alternative of (4), take
$G_0\ge H/\nu$ to use $H\sqrt q\le\nu q$. On deep steps
use Young's inequality. Otherwise each active input of
label $-s$ has height below $\delta|a_j|$ since its
residual is at least $r_H$ by (4). Thus
$|w|[-g]_+\le\delta d_j$ on these last steps.

For $0<\delta<\Gamma\le1$ let $d^\circ_j$ be the part
of $d_j$ on inputs with $z_{ji}\ge\Gamma |a_j|$. By the
same three alternatives,
\[
      \sum d^\circ_j\le D_{\rm paid}+\nu Q
                                      +(V+\delta D_j)/\Gamma .
\]
Here take $G_0$ also large enough that $H^2\le\nu q$
on the large-gradient steps. On a deep step charge the
**entire** $d_j$. On the rest,
$\Gamma d^\circ_j$ is bounded by the positive-label
contribution $|w|\sum_{y_i=s}\beta_i z_{ji}$, which is
at most $|wg|+\delta d_j$. This avoids charging two
large cancelling terms separately.

For use on just this row the
[small-functional displacement bound](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights)
gives
\[
      D_j\le C\sum d^\circ_j+
                  C\Gamma(A_n^2/\eta+V+\eta Q).               \tag{8}
\]
Indeed start a band at magnitude $M>0$, ending just
after first exit from the same-sign range $[M/2,2M]$
or at the final endpoint. Every small used functional
has magnitude at most $C\Gamma M$ at both ends of its
step since $\eta\le\Gamma$. Use the complementary
increments as errors. The separator projected on the
fixed band sign then gives
\[
       \eta\sum_{\rm band} d_j
             \le C\Gamma M^2+C\eta\sum_{\rm band}d^\circ_j .
\]
On a completed exit with unchanged sign the total
variation of the readout square pays $3M^2/4$ or more.
A sign change costs at least $M^2/4$ in squared increments
on the last step. Thus the completed starting squares
sum to at most $C(\eta V+\eta^2 Q)$. A last incomplete
band has $M\le2 A_n$. This proves (8).

One may fix $\Gamma=1/2$, then take $\delta$ small to
absorb all terms in $\delta D_j$ into the left-hand side,
then $\nu,\eta$ small for the prescribed $\epsilon$.
Adding $\sum a_l^2 R_l\le D_{\rm paid}$ proves (6).
The constant $C_a$ and the step-independent coefficients
need no dependence on the duration or $\Lambda$.

## 4. Paying (6) with the common potential

Take the common bounded envelope and the potential
$\mathcal U=I-J\eta P_{\rm env}$ from
[the interval accounting](MIXED-SWITCH-INTERVALS.md#41-three-interval-estimates).
For every step, with $W_{j,k}$ the signed hidden gain there,
\[
 \frac{\mathcal U-\mathcal U'}{\eta^2}
   \ge 3q/4-C_2 d_2 + (J/\eta)\sum_j W_{j,k}.                  \tag{9}
\]
Here $C_2$ depends only on the data. The potential differs
from $I$ by a bounded multiple of $\eta$ on the whole
readout cap. The repeated index in (9) runs over both rows.

For any fixed small $\xi>0$ on (2) we have
\[
     \sum_{k,j} W_{j,k}/\eta
            \ge c_1 D_{\rm paid}-\xi(Q+D)-C_\xi H^2 .          \tag{10}
\]
The coefficient $c_1>0$ is independent of $\xi,\Lambda,t_s$.
We detail the transfer from the
[separate row partitions](CANCELED-WRONG-GATES.md#3-recovering-the-hidden-gain-without-an-activation-cap).
Take their quiet threshold $t<r_H/4$ small depending on
$\xi$, then their fixed block length $T=\lceil C t^{-7}\rceil$.
End pieces of length below $T$ cost $O(T H^2)$.
Discard blocks with large joint $Q$ and with excessive
readout variation as in that proof, at combined cost
at most $\xi Q$ for sufficiently small step, including
the proposed gains on such blocks. On the retained
blocks all residuals vary by less than $\min(r_H/2,\epsilon_0 t^2)$,
with the small freezing tolerance $\epsilon_0$ of that proof, by
the two-time comparison there, and gate changes for
a given row over the block are bounded by $2B^2\eta T M$
with $M$ the row's largest pre-step magnitude. Readout
magnitudes of the row stay above $M/2$ and the signs
stay fixed within the block. Thus a deep step of $j$
gives $R_j\ge r_H/2$ on the whole block by taking
$2B^2\eta T<\delta/2$. Row $l$ has $R_l\ge r_H$
throughout by (3). The argument for a deep step needs
no relation between the activation's label and the
**current** readout sign.

Consequently a retained short block between quiet
vertices has no paid pre-step for its row, and its
loss is at most $Ct$ times that row's sum of $d_j$
by the frozen endpoint comparison. On a retained long
block the frozen rank-three bound gives nonnegative
gain, and when the residual stays above $r_H/2$ it
gives at least $c r_H^2 T M^2$ after the freezing
errors. This last coefficient is independent of $t$
by choosing the block constant large enough. All
paid pre-steps on retained blocks are therefore covered.
These are precisely the short and long estimates before
the additional cancellation charges in the cited proof.
This proves (10).

Choose $\epsilon$ in (6) so $(C_2+2)\epsilon\le1/16$.
Take $J$ so $Jc_1\ge (C_2+2)C_b$, then $\xi$ so
$J\xi\le1/16$. Increase $J$ as needed for the other
intervals **before** fixing $\xi$. By (6), (9), (10)
and $d_2\le d$ this yields, writing
$E_{l,r}=\mathcal U_l-\mathcal U_r$ for time endpoints,
\[
      E_{0,n}/\eta
        \ge \mathcal Q/2+\mathcal D
                        -C_3 A_n^2-C_* \eta H^2 .              \tag{11}
\]
The distinction is that $C_3=(C_2+2)C_a$ is fixed before
$\Lambda,t_s,J$, whereas $C_*$ may depend on all of them.

## 5. Summing over all switches

On an interval starting at a pure S apply (11) until
the horizon or just before the first step that would
violate (2). In the latter case include the rejected
step separately using
\[
        E_{i,i+1}/\eta\ge 3\eta q_i/4-C_* \eta H^2
\]
from (9) and the absolute one-step gain bound. Its
$\eta d_i$ is at most $\eta H^2$. Thus on the entire
piece $[s,r)$, even when the preliminary part is empty,
\[
     E_{s,r}/\eta\ge
          (\mathcal Q+\mathcal D)/2-C_3 H^2-C_*'\eta H^2 .
\]
Take $\Lambda>4(C_3+2)H^2$ and finally the step so small
that $C_*'\eta\le1$. Every such piece exceeding the
budget satisfies
\[
           E_{s,r}/\eta\ge
                       (\mathcal Q+\mathcal D)/4+H^2 .        \tag{12}
\]
A piece using just the horizon allowance loses at most
a fixed additional constant. In particular cuts at many
tiny readouts carry no cumulative fixed endpoint loss.

For any piece starting at a mixed S use
[the mixed interval construction](MIXED-SWITCH-INTERVALS.md#42-starting-at-a-mixed-s).
It gives a piece ending later with
\[
 E_{s,r}/\eta\ge c_3(\mathcal Q+\mathcal D)+K_3(A_s^2+A_r^2)
\]
except for a fixed allowance at the final horizon.
On gaps without S use directly
[the no-switch estimate](MIXED-SWITCH-INTERVALS.md#2-why-an-inactive-to-active-switch-suffices)
and (9) with $J$ large. This gives
\[
 E_{l,r}/\eta\ge c_4(\mathcal Q+\mathcal D_2)
                                      -C_*''\eta(A_l^2+A_r^2).
\]
Use the marks on the full trajectory for these cuts.
Absence of S then implies absence for the internal
switches on any restricted gap.

For precision about the common parameters, first fix
$H$, the grid constants, and $D_0,C_H,r_H$. Fix the
coefficients and thresholds of (6) and the desired $G_0$.
The budget above and the budget and error choices of
the mixed construction can be fixed separately, all before
$t_s$. Choose the mixed proof's $\gamma,t_c$ as required
there. The pure proof only uses the large margin on the
correct-only row. Choose $t_s$ small enough for both
constructions, including all the lower bounds on $m$
in §§1–2. Choose the switch-test horizon from the
no-switch proof. Use one $J$ large enough for all three
bounds, then the small errors of the auxiliary partitions,
the common large envelope parameter and a sufficiently
small step. The pure auxiliary partition in (10) need
not have the switch-test horizon. Neither $C_3$ nor
the required budget in (12) changes when the remaining
constants are set.

On any finite prefix scan forward to the next S, use
the corresponding entire piece and resume at its end.
A piece can contain arbitrarily many later marks. Use
the no-switch bound on the gaps. At a mixed piece the
squared endpoint gains pay neighboring gap errors. At
a pure piece the extra $H^2$ in (12) suffices, taking
the step small so $2C_*''\eta<1$. The two outer endpoints
and the possible final horizon allowance cost a bounded
constant in sum. Telescoping the same potential gives
\[
             I_n+c\eta^2\sum_{k<n}(q_k+d_{2,k})
                              \le I_0+C\eta .                  \tag{13}
\]
There is no remaining charge depending on switch count
or cancellation count.

Since $I\ge-H^2$, (13) bounds the hidden norms on this
trajectory and gives $\sum(q+d_2)<\infty$. Each survivor
now has a trajectory-dependent positive lower bound on
$R_j$, so both readouts are square summable. Apply the
[cluster-point argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
for convergence to a balanced zero-readout endpoint.
This proves the theorem.

## 6. A deterministic estimate on finite intervals

In fact (13) holds on **any finite interval** satisfying
$A\le H$ including both endpoints and with no finite-time
readout zeros, at a sufficiently small step depending only
on the cap and data. Take two training rows and no other
active units. No tail property is required and the readouts
may exceed $H$ later. The following changes avoid using
the almost-sure restriction in §1.

Call a row accounted for from the first state of the
interval where it has hidden norm at least $D_0 H$
and no active wrong input, if such a state occurs.
Also count it from death if it dies earlier. Use the
[deterministic part of the correct-only theorem](CORRECT-ONLY-LARGE-ROW.md)
on the entire remaining interval. For each such row $h$,
\[
 \sum_{\text{accounted steps}}\eta a_h^2 R_h
       \le H\sum_{\text{accounted steps}}\eta |a_h| R_h
       \le C H^2 .                                            \tag{14}
\]
Split at these first states into at most three successive
pieces, taking the step from a split state in the new
piece. On each piece work with S marks of **unaccounted**
rows only. Choose a mixed witness on such a row if there
is one, otherwise a pure one. Use the switch horizon
restricted to the piece.

On a gap without these marks, the no-switch estimate
applies to each unaccounted row. Indeed the
[partition argument](MIXED-SWITCH-INTERVALS.md#2-why-an-inactive-to-active-switch-suffices)
uses absence of S only for the individual row being
partitioned. It can still use the joint $Q$ and $D_2$
in discarding bad windows. Any small multiple of a missing
row's $D_2$ in those errors is allowed by (14).
For clarity, the lookback charge involving $F$ steps
of continuing activity and the charge paired to an earlier
opening both use $a_h^2R_h^2$ of the **same** row. The
large-window discard can use the joint $D_2$ with an
arbitrarily small coefficient by increasing its discard
threshold. On each accounted row the absolute gain bound
$|W_h|\le B^2\eta d_h$ suffices. Thus the gap estimate
has just the additional cost
$C_* \sum_{\rm accounted}\eta d_h$ in $E_{l,r}/\eta$,
including the desired gain on the accounted terms.

The mixed-start construction uses the geometry of the
one chosen mark and the estimates on an arbitrary interval
after it. It is unchanged. At a pure start the unaccounted
row $j$ has norm below $D_0H$, so (1) follows by its
bounded contribution and the high margins even if $l$
has already been accounted for. The first two bounds of
(3) still hold. The third bound $R_l\ge r_H$ is required
only for unaccounted $l$ on pre-steps. In §2 the specific
wrong gates tested always have residual at least $r_H$
by boundedness of $j$, independently of the status of $l$.

If $l$ is accounted for, replace its term $a_l^2$ in
$D_{\rm paid}$ in (6) by $d_l$. This is valid since
only the last addition of $\sum d_l$ used the original
term. Apply (10) on $j$ and bound the other row by
$B^2\sum d_l$ in scaled absolute gain. Equations (11)
and (12) now have an extra subtraction of at most
$C_*\sum_{\rm accounted}\eta d_h$ on that interval
in $E_{l,r}/\eta$. This does not change the budget
threshold: retain this cost separately until the end
of the summation.

There are at most three horizon allowances. All extra
costs total $O_H(1)$ in the scaled inequality by (14)
and disjointness. This proves (13) on finite intervals
with uniform constants. It bounds the sum of the actual
squared increments since
$\sum_h\|\Delta u_h\|^2\le B^2\eta^2 d_2$.
In particular the convergence argument on an infinite
capped tail needs only nonzero finite-time readouts,
which holds almost surely for the initial laws above.

## 7. Consequence for unbounded excursions

Fix $0<\rho<1/4$ and use the constants $M_0$ large,
$H=4M_0$ in the
[high-readout estimate](RESIDUAL-CLOCK-FIRST-PASSAGE.md#33-the-high-readout-estimate-for-arbitrary-duration).
At sufficiently small fixed steps put
\[
 R_k=\sum_{i:\exists j,\ z_{ji,k}>0}\beta_{i,k},\qquad
 Y_k=A_k^2 R_k\,
        \mathbf1_{\{ A_k\ge M_0,\ d_k<\rho A_k^2R_k\}} .
\]
For exactly two infinitely reversing survivors, reset after
the last death. With $N_k^2=I_k+2A_k^2$, every horizon
satisfies
\[
 \max_{k\le n}N_k^2+
 \sum_{k<n}\left(\|\Delta a_k\|^2+\sum_j\|\Delta u_{j,k}\|^2\right)
                \le C_{\rm init}+C\eta^2\sum_{k<n}Y_k .       \tag{15}
\]
Thus there is no remaining contribution below $M_0$.
The quantity $Y$ here also removes the bounded-readout
cancellation term of [the earlier bound](CANCELED-WRONG-GATES.md#6-first-passage-when-both-readouts-reverse-infinitely-often).

Indeed mark runs of pre-step $A\ge M_0$ reaching $H$,
their entering steps and the extra last step if needed
as in [the interval count](RESIDUAL-CLOCK-FIRST-PASSAGE.md#5-charging-the-high-pieces-and-closing-the-bound).
For $p$ marked intervals with union $\mathcal H$ and
$A_*=\max_{k\le n}A_k$, its (26) gives
\[
 M_0^2p+\eta^{-1}\sum_{\mathcal H,j}\|\Delta u_j\|^2
 \le C(1+A_*^2+\sum_{\mathcal H}\|\Delta a\|^2+
                                      \eta\sum_{k<n}Y_k).
\]
Any additional bad-residual cost on entering or last
steps below $M_0$ is at most $C\eta M_0^2(p+1)$ and is
absorbed at small step.

Apply §6 to the at most $p+1$ remaining intervals.
On the marked steps sum the exact imbalance identity.
Keep a fixed positive fraction of the squared increments
on both types of interval, paying at most twice the
marked hidden cost on the right. The last display
bounds this and the $C\eta(p+1)$ from §6. Absorb the
resulting $C\eta\sum\|\Delta a\|^2$ to obtain
\[
 I_n+c'\sum_{k<n}\left(\|\Delta a_k\|^2+
                   \sum_j\|\Delta u_{j,k}\|^2\right)
        \le I_0+C\eta(1+A_*^2)+C\eta^2\sum_{k<n}Y_k.
\]
The [individual excursion estimate](TWO-REVERSERS-LARGE-READOUTS.md#5-iteration-and-proof-of-the-theorem)
bounds $\max_{k\le n}N_k^2$ by a trajectory constant
plus $C\max_{k\le n}(I_k)_+$ since both reverse infinitely
often and each individual imbalance is bounded below.
Apply the last display on every prefix, absorb the
$C\eta A_*^2$ term, then apply it at the horizon.
This proves (15) and implies convergence when $\sum Y$
is finite by the same bounded-residual argument as for
(13). The unrestricted high-readout charge is open.

## 8. Verification scope

Independent AI reviews checked the two cases of (4),
the signed primitive, transfer of deep activations, order
of constants and the use of (13) on finite intervals.
Run `python -B verify_o8_bounded_readout.py`. The exact
replay checks 4,148 primitive bounds, 2,400 opposite-label
inequalities, 1,800 projected square identities and
5,376 budget cuts. The infinite-time statement and the
sufficiently small step are analytic. No explicit numerical
step threshold or end-to-end formal proof is claimed.
