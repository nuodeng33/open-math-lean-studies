# O8 — reducing the bounded-readout returns to a one-label switch row

Use the two surviving rows of
[the same-row return estimate](SAME-ROW-RETURNS.md) with
$L\ge4$, $0<\varepsilon\le1$, $B=2L+1$ and a fixed readout
bound $H\ge1$. There is no upper or lower bound on the hidden
gates. As there write $U_{ji}=u_j\cdot x_i$ for a signed
gate, $z_{ji}=[U_{ji}]_+$,
$m_i=y_i\sum_j a_j z_{ji}$,
$\beta_i=\omega_i/(1+\exp m_i)$ and
\[
 R_j=\sum_{i:z_{ji}>0}\beta_i,\quad
 g_j=\sum_i y_i\beta_i z_{ji},\qquad
 \Delta a_j=\eta g_j,\quad
 \Delta u_j=\eta a_j\sum_{i:z_{ji}>0}y_i\beta_i x_i .
\]
Readouts are nonzero at finite times. Use the notation
\[
 A=\|a\|,\quad q=\|g\|^2,\quad d=\sum_j a_j^2 R_j,\quad
 d_2=\sum_j a_j^2 R_j^2,\qquad I=\sum_j\|u_j\|^2-A^2.
\]
At a given time call an input correct for row $j$ when
$y_i a_j>0$, wrong otherwise. All charges below concern
the actual simultaneous update.

## 1. Statement

Use the cancellation mark C of
[§4 of the same-row proof](SAME-ROW-RETURNS.md#4-two-thresholds-and-a-transition-estimate)
with fixed $K_0\ge1$, thresholds $\gamma,t_c$, and the
following narrower switch mark S. On some row $j$,

* $R_j<t_s$ and at least one correct input is active,
* there is a wrong input $k$ **inactive** at the marked
  time, with
  \[
            -\gamma |a_j|\le U_{jk}\le0,\qquad
            \beta_k\ge c_0 R_j,\qquad c_0=1/(64 B^2 L^2),
  \]
  which turns on in one of the next $2T+1$ steps,
  counting the step at the marked time.

Here $T$ is a sufficiently large fixed integer chosen in §2.
The sign used is the one at the marked time. A row witnessing
S is **mixed** if it also activates some wrong input.
Use a mixed witness if available. Otherwise the switch is
called **pure**. These marks are disjoint from C by
[the grid crossing](CANCELLATION-AND-SWITCHES.md#1-a-crossing-of-two-segments-in-the-training-grid).
Use the chronological list of marked pre-steps with unmarked
times omitted. Count consecutive S,C pairs, with $s$ the
time of the S. Use a single fixed list on a finite horizon,
either including future switches or testing only switches
inside the horizon.

**Theorem.** Fix sufficiently small $\gamma>0$ and $t_c>0$
as detailed below. For sufficiently small $t_s>0$ and then
all sufficiently small fixed positive steps, on any finite
segment with $A\le H$ including its endpoints,
\[
 I_n+c\eta^2\sum_{k<n}(q_k+d_{2,k})\le
       I_0+C\eta\left(1+\sum_{\text{pure S followed by C}} A_s^2\right).
                                                               \tag{1}
\]
In particular **no mixed switch is charged**, even if the
next cancellation is on the other row or the active wrong
gate at the switch is arbitrarily shallow. All constants
are independent of the gate heights and of the initial
readout magnitudes.

With the full list on an infinite bounded-readout tail,
summability of the indicated pure-switch charges implies
convergence to a balanced finite zero-readout endpoint.
Indeed $I\ge-H^2$ gives finite $\sum(q+d_2)$ by (1), and
the same inequality bounds $I$ above. The bounded hidden
vectors give each survivor a strictly positive lower bound
on $R_j$ on this trajectory. Use readout square summability
and [the cluster-point proof](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence).
The theorem leaves open divergence of the pure-switch sum.

The main argument starts at a mixed switch. It controls a
whole interval beginning there, through arbitrarily many
subsequent marks. The inputs initially off in the switch
row can later supply a substantial negative radial term.
A projection on that row accounts for the term with its
actual sign. Its initial size is controlled by how the
span is first occupied.

## 2. Why an inactive-to-active switch suffices

Put
\[
    W_{j,k}=a_{j,k}\sum_i y_i\beta_{i,k}(z_{ji,k+1}-z_{ji,k}).
\]
Use $Q=\sum q,D=\sum d,D_2=\sum d_2$ for the segment.
On a piece $[l,r)$ without the new S marks we claim that
for some $c_1>0$ and every $\xi>0$, at sufficiently small
step,
\[
       \sum_{j,k}W_{j,k}/\eta\ge
         c_1 D_2-\xi Q-C_\xi(A_l^2+A_r^2).                    \tag{2}
\]
Here $c_1$ can be fixed before $\xi$. We include the
deactivation argument since ignoring wrong-gate exits in
a one-step inequality would be incorrect.

Write $N=L^2$. Choose a sufficiently large integer $F$
depending only on $B,N$, then $0<\rho\le c_0t_s$,
then $0<t<\rho/(64 B^2 N)$. Use the separate row partitions
of [the hidden gain proof](CANCELLATION-AND-SWITCHES.md#31-gain-on-paid-steps)
with quiet vertices $R_j<t$. Take $T=\lceil C_1 t^{-7}\rceil$
with $C_1$ sufficiently large also for the estimates below.
Short blocks connect quiet vertices at distance at most $T$.
Long blocks have lengths from $T$ to $2T$ with at most the
first pre-step quiet. Set aside initial and final pieces
shorter than $T$ as in that proof. A fixed number of steps
at either endpoint costs at most
$C'(A_l^2+A_r^2)+O(\eta^2)Q$ in the scaled units of (2),
by Cauchy–Schwarz on $\Delta a$.

Here are the estimates reused from the cited proof. On
each block write $M$ for the largest pre-step magnitude
of its row. Blocks with joint $Q$ above a large fixed
threshold, or pre-step row magnitude and sign variation
$\max|a_{j,i}-a_{j,k}|>\epsilon t^2 M$, may be discarded
at arbitrarily small cost in $Q$, including their desired
gains. Indeed a cost $C T M^2$ fits the first discard by
$M\le H$ and bounded multiplicity, and the second by a
total $O(\eta^2 T^2\epsilon^{-2}t^{-4})Q$. On the remaining
blocks signs agree, magnitudes are at least $M/2$,
and all residuals vary by at most $\epsilon t^2$ for
small enough step by the
[two-time estimate](CANCELED-WRONG-GATES.md#3-recovering-the-hidden-gain-without-an-activation-cap).
Take $\epsilon$ sufficiently small. The frozen rank-three
estimate there gives on every retained long block a scaled
gain at least $c_2t^2 T M^2$, where $c_2>0$ depends only
on the data, by taking $C_1$ large enough.

On retained short blocks the one-step lower bound
[(4) of the two-event proof](CANCELLATION-AND-SWITCHES.md#3-an-interval-without-switch-marks)
is
\[
  W_j/\eta\ \ge\ \tfrac12 a_j^2 R_j^2
             - B^2 a_j^2 R_j\sum_{i\ {\rm wrong\ switching}}\beta_i .
                                                               \tag{3}
\]
If $R_j\ge\rho$, any switching wrong input was either
active at the initial quiet vertex or had residual below
$c_0t$ there. For the latter, if a correct input is active
at this pre-step then one was active at the start as well,
since only-wrong activity persists with fixed sign. The
gate was within $2B^2\eta T M\le\gamma M/2$ of zero at
the start, so absence of S applies when that gate was
initially off and turns on. An initially off input which
now turns off must already have turned on within the
block. If only wrong inputs are active throughout the
prefix of this block, no initially off input can turn on.
Thus every such switching residual is at most $2t$ at the
current time. This gives gain at least $a_j^2R_j^2/4$.
If $R_j<\rho$, every wrong opening has $\beta_i<c_0R_j$
by absence of S, since otherwise it needs only one step
for that mark. With no correct input active no opening
can occur. For the set $E_k$ of wrong deactivations use
Cauchy–Schwarz and Young in (3) to get
\[
    W_j/\eta \ge \tfrac14 a_j^2 R_j^2
                    -2B^4 N a_j^2\sum_{i\in E_k}\beta_i^2 .   \tag{4}
\]

We detail the sum of the last errors. For a stretch of
consecutive short blocks omit these errors from the
following lookback analysis on its first $F$ steps,
paying them separately. The union here includes discarded
short blocks. If preceded by a long block, the cost of
these first steps is at most $C_{B,N} F M_{\rm long}^2+
O_F(\eta^2) Q_{\rm local}$, where $M_{\rm long}$ is the
preceding long maximum. Use the last pre-step there and
Cauchy–Schwarz on the readout increments through these
$F$ steps. A retained long block pays this from half its
gain by $c_2 t^2 T\gg C_{B,N}F$. On a discarded long block
allow the same additional amount in the discard estimate.
At the outer ends use the fixed endpoint estimate, including
any initial remainder. All these charges have bounded
multiplicity.

For the remaining errors look back $F$ steps. For an error
at $k$ write $M=|a_{j,k}|$, $r_0=R_{j,k}$ and
$E=\sum_{k-F\le i\le k}(q_i+d_{2,i})$. Discard the errors
with $E>C_3 M^2r_0^2$ at total cost
$C_{B,N}(F+1)(Q+D_2)/C_3$ by counting windows, taking
$C_3$ as large as needed after all other constants. On
remaining windows all readout magnitudes on the row are
between $M/2$ and $2M$, with fixed sign. For a specified
$i\in E_k$ one has uniformly over the window
\[
                 \beta_{i,s}\ge\beta_{i,k}/2
       \quad\text{if}\quad \beta_{i,k}\ge c_0 r_0 .
\]
Indeed use
[(7) of the two-event estimate](CANCELLATION-AND-SWITCHES.md#32-recovering-the-cost-of-only-wrong-deactivations)
with this fixed window size. A drop by a factor above two
in going backwards would give a single logistic comparison
term exceeding $c_0r_0/4$, whereas their nonnegative sum
is at most $C\eta r_0$. Errors with $\beta_{i,k}<c_0r_0$
in (4) cost at most $2B^4N^2 c_0^2 M^2r_0^2$ on this step.

If the gate opened within the previous $F$ steps, take its
last opening pre-step $b$. For $R_{j,b}<t_s$ absence of S
gives $\beta_{i,b}<c_0R_{j,b}$ as above. Otherwise
$\beta_{i,k}\le r_0<\rho\le c_0 R_{j,b}$. So
$M^2\beta_{i,k}^2\le16c_0^2 a_{j,b}^2R_{j,b}^2$.
Each opening has at most one following exit before the next
opening. If there was no such opening, the gate was active
through the preceding $F$ steps. The same error before its
coefficient in (4) is at most $16/F$ times the sum of
$a_j^2 R_j^2$ there. These lookbacks with uninterrupted
activity are disjoint for a fixed gate. Thus the total
error charged to short blocks, apart from the discards
and end terms, costs at most
\[
        2B^4N^2(17c_0^2+16/F)
               \sum_{\text{short blocks}}a_j^2R_j^2.
\]
Make this coefficient below $1/16$. This subtraction on
discarded short steps is included in their discard cost.
There remains a fixed positive multiple of $D_2$ from
the retained short and long blocks after all errors,
taking $C_3$ sufficiently large and the step sufficiently
small. This proves (2).

## 3. Controlling a segment from a mixed switch

Reset at a mixed S on row $j$ with partner $l$. Use $s$
for the sign of $a_{j,0}$ in this section. Use
$\alpha=a_0$, $M=A_0$ and the initial row-$j$ mask
$\mathcal O$. Let $\mathcal E$ comprise all other inputs,
including the initially off wrong gate $k$ witnessing S.
Write $\mathcal E^+,\mathcal E^-$ for its two labels
relative to $s$, with $\mathcal E^+$ correct for row $j$.
For a segment use the sums
\[
         \mathcal Q=\eta\sum q,\qquad
         \mathcal D=\eta\sum d .
\]
We claim that for any fixed $\Lambda\ge1$, any prescribed
small $\zeta>0$ and sufficiently small $t_s$ and step, on
any segment from this switch satisfying
\[
    M/3\le A\le H,\qquad \|\Delta a\|\le A/100,\qquad
                    \mathcal Q+\mathcal D\le\Lambda,            \tag{5}
\]
one has, writing $A_*$ for the maximum over the segment and
$A_n$ for its terminal magnitude,
\[
    A_*^2+\mathcal D \le C A_n^2+\zeta\mathcal Q,\qquad
            A_n^2\ge\tfrac34 M^2-\zeta\mathcal Q .              \tag{6}
\]
The constant $C$ here depends only on $H$ and the data.
Choose $\gamma$ sufficiently small depending only on those
same quantities. In (5) all state bounds include both
endpoints and all sums and increments use the steps.
There is no restriction on intervening marks.

### 3.1. Keeping the original large margins apart

Let $m$ be the least initial margin in $\mathcal O$, so
$m>\log(\omega_*/t_s-1)$. The partner has opposite sign.
Apply the [grid crossing](CANCELLATION-AND-SWITCHES.md#1-a-crossing-of-two-segments-in-the-training-grid)
and [its stronger form](SAME-ROW-RETURNS.md#4-two-thresholds-and-a-transition-estimate).
In those arguments the lower bound on an active wrong
height is used to distinguish the chosen wrong point from
the nearest-diagonal wrong point. Here they are distinct
automatically since $k$ is off, and both nearest-diagonal
points $P,N$ are active by mixed activity. Consequently
for some fixed $c_L>0$,
\[
                 |\alpha_l| U_{li,0}<-c_L m
                                     \qquad(i\in\mathcal E^+).
\]
Indeed the intersection used there gives a strict gain
factor above one on $m$ at $k$ if this fails, contradicting
$\beta_{k,0}\ge c_0R_{j,0}$ for large $m$.

All initial margins are nonnegative, since on
$\mathcal E^-$ the partner has the correct sign. The
[displacement theorem](SAME-ROW-RETURNS.md#1-a-projected-estimate-for-perturbed-steps)
with (5) gives
\[
             |\alpha_h|\|u_{h,i}-u_{h,0}\|\le C_\Lambda
                         \quad (h=j,l,\ 0\le i\le n).         \tag{7}
\]
Thus $\mathcal E^+$ stays off on $l$. Every margin in
$\mathcal O$ evaluated with the **reference readouts**
$\alpha$ stays above $m/2$. All other reference margins
are at least $-C_\Lambda'$.

Fix a large $L_1$ depending only on $H$ and the data,
specified below. Call a step regular if the readouts have
their initial signs and all actual margins in $\mathcal O$
exceed $L_1$. At any other step some margin in $\mathcal O$
is at most $L_1$. Indeed if signs change, equal current
signs fail on one of $P,N$, and reversing both signs
cannot preserve the two strict classifications by the
opposite ratio requirements at those points, as in the
same-row argument. Thus on irregular steps
\[
       \alpha\cdot g\ge \frac{\omega_*m}{2(1+\exp L_1)}
                                 -C_\Lambda' .
\]
By increasing $m$ through the choice of $t_s$ we can
require, for any fixed small $\epsilon>0$,
\[
        \mathcal B:=\sum_{\rm irregular}\eta(1+\|g\|)
                                       \le\epsilon\mathcal Q . \tag{8}
\]
This also holds on every prefix.

### 3.2. The projection and its initial value

In estimates below $C$ may change and depends only on
$H$ and the data. For a prefix define
\[
 \Phi=\sum_{\rm regular}\eta\sum_{i\in\mathcal O}\beta_i,\qquad
 X=\sum_{\rm regular}\eta\sum_{i\in\mathcal E^-}
                                          |a_l|\beta_i z_{li}.
\]
These are nonnegative. Let $P_0$ be the orthogonal
projection onto the span of the input $x_k$ and all
inputs from $\mathcal E$ activated at some pre-step on
row $j$ in this prefix. We include $x_k$ even if no
opening occurs within the prefix.

This span has dimension at most two. Indeed by (7) every
one of these functionals at $u_{j,0}$ is bounded in absolute
value by $C_\Lambda''/|\alpha_j|$, also for $x_k$ by the
mark condition. Three independent functionals would bound
$\|u_{j,0}\|$ by a data multiple of the same quantity, by
finiteness. But $\mathcal O$ contains a correct point
whose initial row-$j$ activation is at least $m/|\alpha_j|$.
Take $t_s$ small enough for the contradiction.

For this fixed projection write $r_i=\|P_0u_{j,i}\|$
in §§3.2–3.4 only. We claim
\[
 r_0\le C\left(\gamma M+\Phi+\mathcal B+
                                      \sqrt{\eta\mathcal D}\right).
                                                                  \tag{9}
\]
At dimension one use the smallness of $U_{jk,0}$.
Otherwise consider the first pre-step when an input
of $\mathcal E\setminus\{k\}$ is active. Before that time
the only regular increments from $\mathcal E$ on this
row are from $k$, and each points in direction $-x_k$.
Their total length is at most
$C(\gamma M+\Phi+\mathcal B+\sqrt{\eta\mathcal D})$.
Indeed at their last such step the functional of $k$
is still positive before the update, and all earlier
increments from old inputs or irregular steps have total
length at most $C(\Phi+\mathcal B)$. The last step itself
has length at most $B\sqrt{\eta\mathcal D}$ by
$\|\Delta u\|^2\le B^2\eta^2 d$, with the same bound
on its single-input increment. This proves the length
estimate, including the case of no prior increment from
$k$. The second input was initially off, so its initial
signed height is bounded in absolute value by a data
multiple of that displacement bound plus the other
increments. The two distinct inputs are independent
and span the chosen plane. This proves (9).

### 3.3. The signed radial comparison

First consider a prefix with $\Phi\le2$, using the
projection from its entire length. Let $r_{\max}$ be
the maximum of $r_i$ on it. For any subinterval $[b,e)$
within this prefix restrict the terms $\Phi_{[b,e)}$ and
$X_{[b,e)}$ to the subinterval, allowing error terms
to use the full prefix. Then
\[
 \begin{split}
 A_e^2-A_b^2\ \ge\
 r_e^2-r_b^2+2 L_1\Phi_{[b,e)}+2 X_{[b,e)}
     - C\big(\mathcal B+r_{\max}(\Phi+\mathcal B)
                                            +\eta\mathcal D\big).
                                                               \tag{10}
 \end{split}
\]
Indeed sum $\Delta A^2=2\eta \sum_i\beta_i m_i+\eta^2 q$.
At regular steps the old terms contribute at least $L_1$
times their residual mass. The partner's contribution
on $\mathcal E$ is exactly the summand for $X$ since it
is off on $\mathcal E^+$ and correct on $\mathcal E^-$.
On the switch row all the regular contributions from
$\mathcal E$ in the radial identity are **exactly**
twice $P_0u_j$ paired with the corresponding hidden
increments: the active input vectors are in the projection
plane. Thus the missing signed sum is recovered from
$\Delta r^2$, subtracting the projected squared increments
and allowing $C r_{\max}(\Phi+\mathcal B)$ for all other
hidden increments on $j$. On irregular steps the raw radial
loss is at most $2\eta H\|g\|$. This proves (10).

Take $\epsilon\Lambda,\eta\Lambda\le1$. By (9) the initial
projection has bounded norm on this prefix. At a maximizing
state use (10) from the start and drop the nonnegative
$\Phi,X$ terms. We have $r_{\max}^2\le C(1+r_{\max})$,
so $r_{\max}\le C$ independently of $L_1,\Lambda,\epsilon$.
Consequently, using (9) again and $\Phi^2\le2\Phi$,
\[
 A_e^2\ge (1-C\gamma^2)M^2+r_e^2+
      (2L_1-C)\Phi+2X-C(\mathcal B+\eta\mathcal D)             \tag{11}
\]
at the end $e$ of the prefix. Choose $L_1$ sufficiently
large depending only on $H$ and the data. There cannot be
a first crossing of $\Phi\ge1$, since this prefix would
have $\Phi\le1+\eta\le2$ and violate $A_e\le H$ in (11).
Thus we can apply these estimates to the full segment,
with its own projection, and take $e=n$ in (11).
Decrease $\gamma$ to have $C\gamma^2<1/16$. Increase
$L_1$ if necessary for $2L_1-C\ge1$.

### 3.4. From projected motion to the full residual sum

Let $L_j'$ and $L_l'$ denote respectively the sums of
$\eta |a_j|\beta_i$ and $\eta |a_l|\beta_i$ over regular
steps and inputs in $\mathcal E$ active on the corresponding
row. On $j$ these hidden increments are in the chosen
span. Their projection on $s(0,-1,1)$ sums to at least
$L_j'$ by strict label separation. Hence
\[
             L_j'\le C(r_0+r_n+\Phi+\mathcal B).
\]
For the other row all its corresponding regular
contributions are correct on $\mathcal E^-$. We claim
\[
           L_l'\le C(\sqrt X+\sqrt{\eta\mathcal D}
                                            +\Phi+\mathcal B).
\]
Use the [small-functional displacement bound](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights)
on that row, keeping just the regular inputs in
$\mathcal E^-$ active at heights at most
$D=\sqrt X+\sqrt{\eta\mathcal D}$. The relevant signed
heights at both step ends are bounded by $(1+B^2)D$.
Old and irregular increments have total norm at most
$C(\Phi+\mathcal B)$, and the remaining large contributions
cost at most $BX/D$ by definition of $X$.
The case $D=0$ has zero motion. Thus the bound holds for
the displacement. Test the sum of the regular increments
from $\mathcal E^-$ against $-s(0,-1,1)$, allowing the
other increments as errors. This proves the claim.

Now (9) and (11) give
\[
 (L_j')^2+(L_l')^2+r_{\max}^2+M^2+\Phi+X
                             \le C(A_n^2+\mathcal B+\eta\mathcal D).
\]
For $r_{\max}$ use total row-$j$ variation at most
$C(L_j'+\Phi+\mathcal B)$ and the initial bound. Apply
(10) from a maximizing readout state to the end. This
gives the same upper bound for $A_*^2$. Since
$\mathcal D\le A_*(L_j'+L_l')+C(\Phi+\mathcal B)$, absorb
the $C\eta\mathcal D$ term at small steps. This proves the
first estimate of (6) by choosing $\epsilon$ sufficiently
small in (8). The second follows from (11) using the same
absorption, reducing $\epsilon$ and the step once more.
In particular the coefficient of $A_n^2$ in the first
estimate is independent of $\Lambda$.

## 4. Combining the intervals

We give the details of the uniform constants needed to use
(6) over an unbounded number of cuts. Fix the common
envelope potential $\mathcal U=I-J\eta P$ of
[the same-row accounting](SAME-ROW-RETURNS.md#5-estimates-retaining-the-actual-endpoint-magnitudes)
on the entire segment. Its absolute difference from $I$
is at most $C\eta$. Write $E_{l,r}=\mathcal U_l-\mathcal U_r$
and use $\mathcal Q,\mathcal D,\mathcal D_2$ for the sums
of $\eta q,\eta d,\eta d_2$ on $[l,r)$.

### 4.1. Three interval estimates

For sufficiently small steps we have the following bounds,
where $K_1,K_2$ can be fixed independently of $t_s,J$.

* On every piece,
  \[
   E_{l,r}/\eta\ge \mathcal Q/2-K_1\mathcal D
                           -C_* \eta(A_l^2+A_r^2).            \tag{12}
  \]
* On any piece containing no mixed S,
  \[
   E_{l,r}/\eta\ge c_2(\mathcal Q+\mathcal D_2)-
       K_2\left(A_l^2+A_r^2+\sum_{\rm pure\ returns} A_s^2\right).
                                                               \tag{13}
  \]
  Count only marks in this piece from the chosen original list.
* On a single step
  \[
   E_{i,i+1}/\eta\ge 3\eta q_i/4-C_* \eta A_i^2 .               \tag{14}
  \]

For (12) the [separate row estimates](CANCELED-WRONG-GATES.md#3-recovering-the-hidden-gain-without-an-activation-cap)
on arbitrary pieces imply for any $\xi>0$
\[
      \sum W_{j,k}/\eta\ge-\xi(Q+D)-C_\xi(A_l^2+A_r^2).
\]
Indeed use only nonnegative long-block gain and the
$-CtD$ short-block estimate at a sufficiently small auxiliary
threshold. The fixed endpoint terms use the argument of
§2 above. Thus the one-step envelope inequality in the
same-row accounting gives (12), with $K_1=C_2+1$ in the
notation of that proof, choosing $J\xi\le1/8$.
The single-step bound (14) uses just
$|W_{j,i}|\le B^2\eta a_{j,i}^2R_{j,i}$.

For (13) use the no-C estimate (11) of the same-row
proof, which is unaffected by the definition of S. On
no-S pieces substitute (2) here, which gives the same
lower bound as the no-S line there by choosing $J$ large.
Cut at the start of each run of S marks and just after
its last S, as in [§6 there](SAME-ROW-RETURNS.md#6-choosing-the-cuts-including-large-jumps).
Each run has no C. The scaled endpoint terms
$C_* \eta(A_l^2+A_r^2)$ after summation are absorbed into
the no-C end terms, allowing $C_* \eta$ times the two
outer endpoint squares. Indeed on each no-C piece the
starting square is at most the final square plus
$2\eta W^-$ in the notation there. The coefficient on
$\eta W^-$ in that lower bound is positive and can be
fixed large. For each run followed by C within the
piece, its final square $A_{s+1}^2$ is at most
$2 A_s^2+2\eta^2 q_s$, and the last term is absorbed
at small step. If there is a last S run without such
a C, extend that no-C piece to $r$. The remaining costs
give (13). This uses only the no-C and no-S estimates,
not the transition lemma there. A no-S piece for the
given list also lacks marks if only its internal openings
are tested, as required by (2). Since the piece is
contiguous, consecutive S,C pairs in it are consecutive
in the original list.

For precision about the order, the no-C endpoint coefficient
$C_e$ in the same-row proof is fixed before $\gamma,t_c$.
Choose $\gamma$ small enough also for §3.3. Then fix
$t_c$ as there. The $K_2$ in (13) can use a fixed
multiple of $C_e+1$, and $c_2$ can be a fixed small
positive constant. Choose $t_s$ after the choices of
$\Lambda,\zeta$ below. Then take $T$ as in §2 and $J$
large enough for both estimates, finally $\xi$ small,
the envelope parameter large and the step sufficiently
small. Constants denoted $C_*$ may depend on all of
these choices except the step.

### 4.2. Starting at a mixed S

Choose a fixed $K_3>4(K_2+1)$. From any mixed S at
time $s$ we construct a piece ending at $r>s$, with
either $r$ the horizon or
\[
        E_{s,r}/\eta\ge c_3(\mathcal Q+\mathcal D)
                                  +K_3(A_s^2+A_r^2) .         \tag{15}
\]
For the possible final piece reaching the horizon it
suffices to have the same estimate minus a fixed constant.

Reset time at $s$ with $M=A_s$. Take consecutive steps
satisfying (5) until the horizon, until the first
post-step state with $A<M/2$, or until just before a
step violating the jump or sum bound. In the second case
the endpoint still satisfies $A\ge M/3$ by the relative
jump restriction. In the last case append the rejected
step separately and end the piece. Let $b$ denote the
endpoint before any appended step. The preliminary piece
may be empty.

Apply (6) and (12) to this preliminary piece. Reserving a
small multiple of both sums, we obtain with a fixed
$K_4$ independent of $\Lambda,t_s$,
\[
 E_{s,b}/\eta\ge c_4(\mathcal Q+\mathcal D)
                             +\mathcal Q/4-K_4 A_b^2 .        \tag{16}
\]
Here use $A_s^2\le C(A_b^2+\zeta\mathcal Q)$ and take
$\zeta$ small, $C_* \eta$ small. The sums in (16) extend
only to $b$. If $b$ is the horizon this proves the allowed
final estimate. If $A_b<M/2$ then the second bound of (6)
gives $\zeta\mathcal Q\ge M^2/2$, paying (15) for small
enough $\zeta$.

Otherwise append the step at $b$ with $r=b+1$ and use (14).
Since $A_s\le 2A_b$, $A_r^2\le2A_b^2+2\eta^2 q_b$ and
$d_b\le A_b^2$, it suffices to show
\[
                  \mathcal Q+\eta q_b\ge K_5 A_b^2
\]
for an arbitrarily large fixed $K_5$ chosen in terms of
$K_3,K_4$. A jump exceeding $A_b/100$ gives this for
small step. For a sum violation,
\[
    \Lambda<\mathcal Q+\mathcal D+\eta(q_b+d_b)
           \le (1+\zeta)\mathcal Q+C A_b^2+\eta q_b+\eta A_b^2
\]
by (6). Choose $\Lambda>(2K_5+C+2)H^2+1$ with
$\zeta<1$. This proves the required lower bound. All the
choices of $K_3,K_4,K_5,\zeta,\Lambda$ are thus possible
before choosing $t_s$. A decrease of $c_3$ is harmless.

### 4.3. Finishing the count

Scan forward to the first mixed S, use §4.2, and resume
at the end of its piece. Use (13) on the gaps containing
no mixed S. The two squared endpoint costs of each such
gap are paid by its neighbors in (15), except the two
outer endpoints which cost a bounded constant. At most
one mixed piece uses the horizon allowance. Summing and
using the common envelope gives (1). In particular the
weighted cost of returns following mixed switches has
been removed without imposing a sign lock.

## 5. Scope and replay

This argument does not bound the remaining sum when the
switch row sees only its own label before the new wrong
activation. It leaves bounded-readout convergence in that
case, and unbounded readouts in general, open.

Run `python -B verify_o8_mixed_switch_intervals.py` for
finite checks of the signed projection identity, the
three-rank obstruction, the inactive-gate lookbacks and
the endpoint arithmetic. The estimates for arbitrary
interval lengths and sufficiently small steps are analytic.

Independent AI review checked the lookback bounds, projection
and endpoint accounting. The estimate for a height after a
hidden step includes both factors of $B$. The replay included
15,809 signed projection identities, 13,312 lookbacks and
10,000 rank checks.
