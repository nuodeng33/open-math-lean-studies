# O8 — removing the high charge when both wrong maxima are controlled

Use the simultaneous logistic update at fixed positive
diversity, $L\ge4$, on the two infinitely reversing survivors
of [the high cancellation estimate](HIGH-CANCELLATION.md).
Exclude finite-time zero readouts. We use the notation
\[
 \begin{gathered}
 U_{ji}=u_j\cdot x_i,\quad z_{ji}=[U_{ji}]_+,\quad
 Z_j=\max_i z_{ji},\quad Z_-=\min_j Z_j,\quad
 W_j=\max_{y_i a_j<0}z_{ji},\\
 A=\|a\|,\quad N^2=A^2+\sum_j\|u_j\|^2,\quad I=N^2-2A^2,\quad
 S=\|\Delta a\|^2+\sum_j\|\Delta u_j\|^2,\quad q=\|\Delta a\|^2,\\
 m_i=y_i\sum_j a_j z_{ji},\quad
 \beta_i=\omega_i/(1+\exp m_i),\quad
 R_j=\sum_{i:z_{ji}>0}\beta_i,\quad
 R=\sum_{i:\exists j,\ z_{ji}>0}\beta_i,\quad
 V=\frac{\sum_j a_j^2 R_j}{A^2 R}.
 \end{gathered}
\]
In particular $q$ here counts actual squared increments.
The input norms are bounded by $B=2L+1$ and
$y_i v\cdot x_i\ge1$, $v=(0,-1,1)$.

**Theorem.** Fix $K,T\ge1$, $0<\rho<\omega_*/4$,
$\omega_*=\min_i\omega_i$, and $\xi>0$.
In (1) of the high cancellation estimate one may add the
further condition
\[
                       \max(W_1,W_2)>T A .                    \tag{1}
\]
Explicitly put $P^0=\eta A^2 R$ when all of
\[
 Z_->KA,\quad V<\rho,\quad
 0<\sum_i\omega_i[-m_i]_+\le\xi A^2,\quad
 W_j>\gamma |a_j|,\quad \max(W_1,W_2)>T A                       \tag{2}
\]
hold, and zero otherwise. Here $j$ has larger readout
magnitude and $\gamma$ is the fixed shallow-gate threshold
there. For a sufficiently large fixed $M_0$, set
$P=P^0\mathbf1_{\{A\ge M_0\}}$. Then for sufficiently
small fixed step and every horizon,
\[
             \max_{k\le n}N_k^2+\sum_{k<n}S_k
                          \le C_{\rm init}+C\eta\sum_{k<n}P_k. \tag{3}
\]
The constants and step bound can depend on the data and
the cutoffs. The initial constant may depend on the path.
As before finite accumulated charge implies convergence
to a balanced finite zero-readout endpoint. The statement
does not bound the remaining charge, which allows one or
both wrong maxima to be arbitrarily large compared with
the readouts.

A simultaneous wrong-height bound can occur with **both**
activation maxima unbounded in readout units. We control
such states through the low portions between excursions
without a lower bound on either readout. The details below
include the accounting when a row initially large in
activation units becomes bounded in units of a later peak.

## 1. Estimates for prescribed orientations

For a single row prescribe an orientation $\sigma=\pm1$,
possibly different from the sign at some pre-steps. Use
$P^+,P^-$ for the positive and negative **label** sets,
and call label $\sigma$ correct for the orientation. Let
$W^\sigma$ be the maximum activation on the other label.
Put $R^\pm$ for the row's residuals on the two label sets,
counting active inputs only. Denote by
\[
        E=\sum_{\sigma a<0}\eta |a| R_{\rm row},\qquad
        V_0=\sum_{\sigma a>0}\eta |a| R_{\rm row}
\]
the two lengths on a segment. A step is proper when
$\sigma a>0$ and discrepant when $\sigma a<0$. We use
$V_0$ locally only.
Terms in the first sum have total hidden variation at most
$B E$. The projection of the net displacement on $\sigma v$
is at least $V_0-L E$ by the separator.

### 1.1. Large initial norm

There are data constants $D_0,C$ such that, with $|a|\le H$
on all states, at sufficiently small step, if
\[
        \|u_0\|\ge D_0 H,\qquad W^\sigma_0\le H,\qquad E\le H,
\]
then
\[
                  V_0\le C H .                              \tag{4}
\]
Moreover with $q_0=\sum(\Delta a)^2$ on this row, if
$q_0\le H^2$, then
\[
             \max (\sigma a)_++V_0\le
              C(|a_n|+W^\sigma_0+E+\sqrt{q_0}+\sqrt\eta H).
                                                               \tag{5}
\]
The same $C$ is independent of the cap. We prove the
perturbed version of the [collinearity argument](MACROSCOPIC-WRONG-GATE.md#1-a-one-row-finite-estimate).

For the estimates below keep prefixes through a first
crossing of $V_0=K_0 H$ with large fixed $K_0$, hence
$V_0\le(K_0+1)H$. The squared hidden increments sum to at
most $B^2\eta H(V_0+E)$.
On any subinterval $[b,e)$ put $f(a)=[\sigma a]_+^2$.
Convexity and its 2-Lipschitz derivative give
\[
       0\le f(a_e)-f(a_b)-\sum_{\sigma a>0}2a\Delta a\le q_0.
                                                               \tag{6}
\]
The lower bound has no cost in $q_0$.

If no wrong gate is initially active, first go up to the
pre-step of the first wrong opening, or to the end if none.
A wrong opening here means activation on the label $-\sigma$,
regardless of the current readout sign. With only correct
inputs active each proper step increases every signed
height by at least $\eta |a|R_{\rm row}$, and the reverse
motion on discrepant steps costs at most $B^2 E$ in height.
Thus the proper length $V_{\rm first}$ on this prefix obeys
\[
     V_{\rm first}^2/L^2
       \le 2\sum_{\rm proper}a\Delta a+
                         (2 B^2 E+\eta H)V_{\rm first}.
\]
Indeed for each input sum $b_{ik}=\eta|a_k|\beta_{i,k}$
only over proper steps on which it is active. At each
such step its height is at least the preceding sum on
that input minus $B^2E$, by the gate increments since
first activation. Expand each squared sum and use
Cauchy–Schwarz over inputs. By (6),
$V_{\rm first}\le C(\sqrt{f(a_{\rm reset})}+E+\eta H)$.
Also $f$ is nondecreasing there. If no wrong gate ever
opens this proves both bounds on the prefix, without
the stopping convention. We may therefore take this
prefix first and apply the stopping convention from the
reset onwards.

At reset, or immediately if a wrong gate is initially
active, some wrong point $k$ has absolute signed height
at most $w=W^\sigma_0+B^2\eta H$, and every wrong gate
has activation at most $w$. Until the stop write $V'$
for the proper length from reset. Write $Y,F_0$ for the
two nonnegative sums over proper active terms with
coefficients $\eta|a|\beta_i$ times the absolute initial
height at reset, according as $\sigma y_i U_{i,\rm reset}$
is nonnegative or negative. Thus $Y-F_0$ pairs the proper
hidden displacement with the initial hidden vector.
The collinearity estimate is
\[
         F_0\le C\big((w+E)V'+V' Y/(JH)\big)                 \tag{7}
\]
for fixed $J$ sufficiently large relative to $K_0$ and
$D_0$ sufficiently large relative to $J$. Indeed points
within $JH$ of zero in signed height at reset have rank
at most two, since three independent inputs would bound
the hidden norm there by a data multiple of $JH$.
The initial displacement to reset costs $O(H)$.
The near points include $k$ and every initially negative
input activated by the stop, by $V'\le(K_0+1)H$.
In the grid they are collinear. A near correct point
initially active puts every near correct point on its
ray from $k$ by the strict affine label functional.
Their signed heights are then at least $-Cw$ since the
line coefficients are bounded by finiteness. Otherwise,
at the first activation of a near correct point its
initial negative depth is at most $C(E+Y/(JH))$: earlier
proper positive increments use initially large correct
points and all other positive increments cost $O(E)$.
This point and $k$ now bound all the near heights by
$C(w+E+Y/(JH))$. Initially active wrong gates cost at
most $w V'$. This proves (7).

Let $d$ be the sum of proper hidden increments since
reset. Its norm lies in $[V'/\sqrt2,B V']$. By summing
only proper steps and expanding their displacement square,
\[
       2\sum_{\rm proper}a\Delta a=
          2(Y-F_0)+\|d\|^2+O(E V'+\eta H V') .
\]
The error uses total discrepant hidden variation at most
$BE$ and the squared proper increments. Choose $J$ large
to absorb the $Y$ term in (7). By (6) and Young,
\[
       f(a_{\rm end})+C(w+E+\eta H)^2
                    \ge f(a_{\rm reset})+Y+(V')^2/4 .         \tag{8}
\]
Constants here are independent of $K_0$ since only $J$
and then $D_0$ must increase with it. Choose $K_0$
large enough to exclude stopping. This proves (4).
For (5) use the upper bound of (6) on each prefix
after reset and the monotone right-side terms
$f(a_{\rm reset}),Y,(V')^2$ of (8), dropping $-F_0$.
Together with the first prefix this proves (5).

### 1.2. A small wrong maximum and a small terminal gate maximum

On any interval with cap $H$, either fixed orientation and
positive residuals of total at most one, the **single-row**
bound will be useful:
\[
 \max Z_{\rm row}+ V_0
                  \le C(W^\sigma_0+Z_{\rm row,end}+E+\eta H).
                                                               \tag{9}
\]
Here the orientation on this row is fixed. We detail the
extension of the [two endpoint argument](DOMINANT-ACTIVATION.md#1-a-constant-sign-row-between-two-small-endpoints).
Use $t=u_2-u_1$, $b=u_0$. At any positive-label activation,
either $t\ge-Z^-$ or $b+t\ge-L Z^-$ where $Z^-$ is the
negative-label maximum. At any negative-label activation
both $t\le Z^+$ and $b+t\le 2Z^+$, with $Z^+$ the
positive-label maximum. These are exactly the swapped
point and $(0,1),(L,1)$ comparisons there, using only
the opposite-label heights. Each proper step increases
both $\sigma t,\sigma(b+t)$ by at least $\eta |a|R^+$.
Discrepant steps cost $O(E)$ in the two functionals.

Use the first pre-step with a proper correct activation
and the last pre-step with a proper wrong activation.
Before the first the gates cannot increase on proper
steps. Thus at the first state with such activation
$W^\sigma\le W^\sigma_0+B^2 E$. After the last the gates
cannot decrease on proper steps, so at the last wrong
activation $Z_{\rm row}\le Z_{\rm row,end}+B^2(E+\eta H)$.
When the first precedes or equals the last, the two
comparisons control the sum of $\eta|a|R^+$ on proper
steps between them by the right side of (9), including
one final step. For $\sigma=1$ this bounds the proper
correct length through the last wrong step. For $\sigma=-1$
it bounds the proper wrong length since the first correct
step. Before that first step any proper wrong length costs
at most $W^\sigma_0+B^2 E+\eta H$ by the gate decrease.
If the first follows the last or one is missing, the
same bounds hold by using the decreasing prefix and
increasing suffix alone.

For $\sigma=1$ the total proper wrong length is at most
\[
    W^\sigma_0 +B^2(V_{\rm correct,through\ last}+E)+\eta H .
\]
Indeed a gate still positive at the last wrong step has
lost at least the preceding proper wrong length. Thus
for either orientation the total proper wrong length is
bounded by the right side of (9). Reading backwards from
the end now bounds every activation by that same right
side up to a constant. Finally a proper correct length
before its last such step might be hidden by a negative
initial depth. But from the first proper correct step,
its active correct input's signed gate increases on all
proper correct contributions, and loses at most $B^2$
times the total proper wrong length and $B^2 E$ from the
other increments. Comparison with the ending height
bounds the total proper correct length as well. This
proves (9). On a proper subinterval, starting at magnitude
at most $a_*$, (9) bounds the readout peak there by
\[
              C(a_*+W^\sigma_0+Z_{\rm row,end}+E+\eta H+
                                     \sqrt{\textstyle\sum q})
                                                               \tag{10}
\]
using the readout square identity and only the sum of
$q$ on that subinterval.

## 2. Controlling discrepancies even at low readouts

Prescribe opposite orientations $\sigma_1=-\sigma_2$ and
write $d_j=[-\sigma_j a_j]_+$. If
\[
      W_j^{\sigma_j}\le\lambda Z_-\qquad (j=1,2)
\]
for a sufficiently small fixed data constant $\lambda$,
then
\[
 \Delta\sum_j d_j^2\le -c_0\eta\sum_j d_j Z_j+q,\qquad
 \Delta\sum_j d_j^2/Z_j\le
                   -c_0\eta\sum_j d_j+C q/Z_- .              \tag{11}
\]
The second inequality uses $Z_-\ge C A$ for a sufficiently
large data constant and small step. Its left side denotes
the difference of the whole weighted sum including the
denominators.

For the first inequality if any $d_j>0$ choose a row
maximizing $d_j Z_j$. At the point realizing its $Z_j$,
of label $\sigma_j$, the partner can offset at most
$d_l W_l^{\sigma_l}\le\lambda d_j Z_j$. Thus the residual
is at least $\omega_*/2$ there. With $g=\Delta a/\eta$
we have $\sigma_j g_j\ge(\omega_*/2-\lambda) Z_j$,
whereas $\sigma_l g_l\ge-W_l^{\sigma_l}$. Use the
upper Taylor bound for the negative-part squares.
For the weighted bound first freeze the denominators,
now choosing a row maximizing $d_j$. The offset is still
at most $\lambda d_j Z_j$. This gives the desired
inequality with fixed denominators. Replacing $Z_j$ by
$Z_j'$ adds at most
\[
 C\eta A\sum_j(d_j^2+(\Delta a_j)^2)/Z_j^2
\]
since $|\Delta Z_j|\le B^2\eta A$ and $Z'_j\ge Z_j/2$.
Absorb by $Z_-\ge C A$, reducing $c_0$. This proves (11).

We use the following consequences on sequences with
$\eta\to0$, $M\to\infty$. Fix $T$ of (1). Take $K$
as large as necessary, since an increase of $K$ only
decreases the desired charge.

* **Between high excursions.** Suppose initially
  $A\le21M$, $W_j^{\sigma_j}\le21TM$, $d_j=0$ on both
  rows and $Z_->KM$. Suppose $A\le21M$ on the interval.
  Up to the first state with $Z_-<KM/2$, count
  $\sum q/Z_-$ on the pre-steps. If this is $o(M)$,
  throughout the whole interval we have
  \[
     Z_-\ge KM/2,\quad W_j^{\sigma_j}\le C_T M,\quad
     \sum_{\rm discrepant\ on\ }j\eta |a_j| R_j=o(M),\quad
               \max\|u_j-u_{j,0}\|\le C_T M .                 \tag{12}
  \]
  To verify this stop also at first violation of
  $W_j^{\sigma_j}\le\lambda Z_-$ for either row.
  From (11) each $E=o(M)$ through the step entering
  the proposed stop. Apply (4) with the enlarged cap
  $21(T+1)M$, permitted by $\|u_{j,0}\|\ge KM/B$.
  This gives the asserted movement and wrong bounds
  with $C_T$ independent of $K$. Choose $K$ large
  enough to prevent either stop, and to have
  $C_T<\lambda K/4$.
* **Both activation maxima divergent.** On a segment
  with $A\le G M$, for fixed $G$, suppose initially
  $Z_-/M\to\infty$, $W_j^{\sigma_j}\le C' M$ on both,
  $d_j=o(M)$ and $\sum q=o(M^2)$. Then on the entire
  segment
  \[
          \max |a_j|+\sum\eta |a_j|R_j
                    \le C(C'M+|a_{j,\rm end}|)+o(M).         \tag{13}
  \]
  Constants multiplying the two principal terms do not
  depend on $G$. Indeed stop at the first violation of
  the wrong-height condition in (11) or the first drop
  of $Z_-$ below half its initial value. The unweighted
  estimate gives $E=o(M)$ and $\max d_j=o(M)$. Use (4)
  with cap $(G+C'+1)M$, then exclude either stop by
  bounded movement in units of $M$. Use (5) at the
  final state to prove (13).
* **One divergent row.** With the same cap and squared
  increment assumption as in the previous bullet, (13) holds on a row
  $l$ with $Z_{l,0}/M\to\infty$, $W_l^{\sigma_l}\le C'M$
  and $d_l=o(M)$ initially, if the partner keeps the
  opposite prescribed orientation with strict sign
  throughout. Indeed at every discrepant step the
  maximizing correct-label gate on $l$ is necessarily
  misclassified, by the partner's sign. Apply the
  single negative-part inequality as long as
  $W_l^{\sigma_l}\le\lambda Z_l$ and repeat the same
  stopping argument.

In (13) the additive $o(M)$ is at fixed $G,C'$. All
statements about sequences here and below have their
ordinary uniform consequences by contradiction using
$\eta\to0$, $M\to\infty$ and the relevant relative
budgets tending to zero.

## 3. A band estimate with the new budget

Write $Q=q+P^0$ throughout this section. Call a state
covered if $Z_-\le K A$. Also mark a state W if the
readouts have opposite signs and both $W_j\le T A$.
The W test applies whether or not the state is charged
under the older theorem. We use a Z mark for coverage,
giving it priority if both tests hold. The W mark
therefore has $Z_->KA$. The old charges that have
been removed are all W marks by
[the sign and margin argument](HIGH-CANCELLATION.md#4-structure-at-every-remaining-charged-state).

Consider a fixed range $cM\le A\le DM$, $0<c<1<D$,
including the endpoint states, on a sequence with
$\sum Q=o(M^2)$. A state is late when its ordinary
elapsed time from the interval start, counting steps
times $\eta$, tends to infinity. The following three
facts are used.

* At late states the normalized readouts and hidden
  vectors have vanishing oscillation on the preceding
  unit of ordinary time, and the integral of the hinge
  $\sum_i\omega_i[-m_i/M^2]_+$ tends to zero on it.
  This is the
  [ordinary window argument](DOMINANT-ACTIVATION.md#31-uncovered-intervals-and-late-states)
  using just $\sum q=o(M^2)$. In particular a wrong
  contribution exceeding its offset by a fixed positive
  multiple of $M^2$ is impossible if that gap persists
  on this window.
* If at **one** state $Z_j=O(M)$ for a fixed row $j$,
  the [one bounded state proof](HIGH-CANCELLATION.md#2-finite-cost-on-a-cheap-band)
  applies, again using just $\sum q=o(M^2)$. It gives
  $Z_j=O(M)$ throughout. Passing to a subsequence,
  either both maxima are $O(M)$ throughout and the
  radius decreases, or $Z_l/M\to\infty$ uniformly for
  its partner $l$. In this second case $j$ has
  $|a_j|/M$ bounded below on late suffixes and keeps
  one sign there. Both alternatives have cost
  $\Delta I+c_*\sum S=O(\eta M^2)$ as an upper bound.
* On a portion without Z or W marks the
  [clock estimate](HIGH-CANCELLATION.md#1-the-clock-away-from-two-exceptional-cases)
  applies until the first shallow dominant row, since
  the budgets of the two estimates agree when W is absent.
  Thus on a portion with neither marks nor shallow
  states the total squared hidden cost is $O(\eta M^2)$
  and a start that is late loses at most $o(M^2)$
  in squared radius.

It follows that there are fixed $\delta_0,c_*>0$,
an upper step and a lower scale such that
\[
   cM\le A\le DM,\quad \sum Q\le\delta_0 M^2
   \quad\Longrightarrow\quad
       \Delta_{\rm interval} I+c_*\sum S\le C\eta M^2 .        \tag{14}
\]
Indeed take a violating sequence with unbounded normalized
upper cost and vanishing relative budget. If the second
bullet fails to apply on any subsequence we have
$\min Z_-/M\to\infty$ over the interval. Before the
first W mark or shallow dominant state use the third
bullet. If the first exceptional state is shallow,
the [relative-offset proof](RELATIVE-OFFSET-ESTIMATE.md#4-a-shallow-wrong-activation-as-the-offset-source)
applies with cap $DM$ through the end as in the old
estimate. If it is a W mark, (13) on both rows gives
the required hidden squared cost because each hidden
step has norm at most $B\eta DM$ and total length
$O(M)$. The exact imbalance identity gives (14), using
a common smaller positive $c_*$. Thus (14) needs no
rise-and-fall conclusion for an individual band.

## 4. The sequence of returns

Choose a large fixed $F>22$ as specified below and put
$G=F^2$. At scale $M$ use the
[excursions of the repeated-excursion proof](REPEATED-HIGH-EXCURSIONS.md#2-two-consecutive-excursions-at-the-same-level).
They are maximal runs of states $A\ge M$ on the horizon.
Call one significant at maximum at least $20M$, large
at $FM$, and very large at $GM$. A good excursion here
is significant, internal to the horizon, below $GM$ in
maximum, and has $\sum Q\le\delta M^2$ including the
entering and exiting steps. As in the proof of (14)
we first use sequences with $\delta\to0$.

Write $p$ for its first crossing of $3M$. This state
and all later states are late, by the bound
$\Delta A^2\le 2\eta/e+q$ and the small entering jump.
There is an anchor $t$ after the first maximum with
either a Z or W mark and
\[
            4M\le A_t\le9M,\qquad
                   A\le9M\ \text{from $t$ through exit}.      \tag{15}
\]
Indeed take the last state at least $8M$ and the first
following state at most $4M$. If there are neither marks
nor shallow dominant pre-steps in between, the late clock
estimate excludes this loss. If a shallow state occurs
before any mark in that range, its dominant row has
magnitude above $4M/\sqrt2$ and norm at least $4KM/B$.
The [finite shallow bound](MACROSCOPIC-WRONG-GATE.md#1-a-one-row-finite-estimate)
with cap $9M$ excludes exit below $M$ for large $K$.
Choose a marked pre-step on this last descent. Use a
fixed choice, for example the last one.

Consider successive significant excursions that are
both good. Let $t_0$ be the anchor on the first and
$p$ the crossing on the second. Throughout $[t_0,p]$
the readouts obey $A\le21M$ by (15), no intervening
significant excursion and small jumps within the second.
Declare the edge connecting the excursions acceptable
by the following tests.

1. If $t_0$ is W use the weighted test below from $s=t_0$.
2. Otherwise let $s$ be the last Z or W mark from $t_0$
   through $p$ inclusive. If it is W with $Z_{-,s}>KM$,
   use the weighted test from $s$. In all other cases
   require $\sum_{s\le k<p}S_k\le M^2$.

The weighted test requires
\[
                \sum_{\substack{s\le k<p\\
                      \text{before the first } Z_-<KM/2}}
                         q_k/Z_{-,k}\le\delta M .              \tag{16}
\]
The first drop is measured from $s$. The ordinary test
of case 2 gives by
[active projection](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates)
at least one row with
\[
             Z_{j,p}\le C_{\rm proj}(21K+\sqrt{442})M .       \tag{17}
\]
Indeed at $s$ the selected maximum is at most $21KM$
and the hidden squared growth is at most $442M^2$.
The weighted test gives (12) in the orientations of its
starting W. Thus $W_j^{\sigma_j}\le C_T M$ at $p$ on
both rows, even if the actual signs at $p$ have changed.

### 4.1. Signs at the start of the second high portion

On an acceptable weighted edge consider the states $[p,t]$
of the second excursion, where $t$ is its own anchor.
If both maxima at $p$ diverge in units of $M$, then
$d_j=o(M)$ at $p$ for both. Indeed a discrepancy at
macroscopic amplitude gives a wrong margin of divergent
size in units of $M^2$ since the other opposite-oriented
label has activation at most $C_T M$. This persists on
the preceding unit window by normalized oscillation.
Thus the two-row version of (13) applies and the peak
is at most $C'(T)M+o(M)$ with constant independent of
$G,F$.

Otherwise the second bullet of §3 gives one bounded
activation row $j$ throughout and $Z_l/M$ uniformly
divergent, since the both-bounded case is incompatible
with the rise. At $p$ we have $d_l=o(M)$ by the same
giant activation argument, and $j$ has strict prescribed
sign. For the latter, its magnitude in units of $M$
stays bounded below, its reference correct maximum
is at least $KM/2$ and any offset of that label from
a reversed $l$ is at most $C_T M d_l=o(M^2)$. A
discrepancy would give a strictly negative normalized
margin persisting over the unit window. Hence $j$
keeps its prescribed sign through $t$. Use the one-row
version of (13) for $l$ with this partner, obtaining
\[
                   \max_{[p,t]} |a_l|\le C_5 M+o(M)          \tag{18}
\]
with $C_5$ independent of $F$. If $t$ is W, its two
actual signs are opposite, so the orientation of $j$
is preserved into the next weighted edge.

In case (17) there is likewise one bounded activation
row $j$, with fixed actual sign on $[p,t]$. We choose
that sign as its orientation, and use (17) to bound
its initial wrong maximum. A W endpoint again has
opposite signs.

### 4.2. What one large excursion forces

Start at a **large** good excursion with an acceptable
incoming edge. At $p$ there is a bounded activation
row $j$ by §4.1, taking $F$ above the two-divergent
peak bound there. On $[p,t]$ its initial wrong height
is at most $C_6M$ by (12) or (17) in the established
orientation, with $C_6$ independent of $F$. In this
and all subsequent choices involving constants from
the initial crossing we may use $A_p\le4M$.

There is a constant $C_7$ independent of $F$ such that
\[
                         \|u_{j,p}\|\le C_7 GM .              \tag{19}
\]
To see this, if the norm exceeds $D_0(G+C_6+1)M$, use
(4)–(5) with no discrepancies on this row through $t$.
This gives a peak bound $C(C_6+9)M+o(M)$ on $j$, and
the total proper length is bounded by the same order.
On a weighted edge (18) bounds the other peak. On an
ordinary edge (17) bounds $Z_{j,p}$, hence $Z_j$
throughout $[p,t]$ by the length bound. At the maximum
$|a_l|\ge (F-C')M$ with $C'$ independent of $F$, so the
[wrong gate on the largest activation row](DOMINANT-ACTIVATION.md#22-a-wrong-gate-at-the-largest-activation-scale)
gives a negative margin of order $M^2$ at $F$ large,
contradicting late oscillation and the hinge integral.
Thus the proposed large initial norm is impossible.
All thresholds for $F$ here and below use only $K,T$
and the data.

For any **fixed** subsequent number of consecutive
acceptable edges with W anchors in between, the same
row $j$ remains bounded in units of $M$ and the same
partner $l$ remains divergent in these units. This
follows on each high portion from §3. Between $t$ and
the next $p$ it follows from (12), now starting exactly
at $t$. The signs on the high portions are consistent
by §4.1. The cost in discrepancy length for $j$ in
each intervening portion is $o(M)$. In particular
\[
       \sigma_j v\cdot(u_{j,\rm end}-u_{j,p})
           \ \ge\ \sum V_{0,j}-o(M) ,                       \tag{20}
\]
where the sum is over proper lengths on the high portions
and on intervening ones. On any such finite chain $E=o(M)$
for $j$. This statement is about a sequence with the
relative budgets tending to zero, at fixed $F$ and fixed
chain length.

No anchor at the end of this chain, including its first
large excursion, can be Z. Otherwise $Z_j\le9KM$ there
because the partner is divergent. Apply (9) from the
first $p$, with end at that anchor, using (20) and
$H=GM$. It bounds $Z_j$ and the proper length by
$C_8 M+o(M)$ with $C_8$ independent of $F$. Equation
(10) bounds the first peak on $j$ by $C_9M+o(M)$.
At that peak the giant partner's wrong height again
contradicts the hinge integral, choosing
$\gamma(F-C_9-1)^2>2(C_9+1)(C_8+1)+1$ and $F>C_9+1$.
This also proves the assertion when stopping at the
first proposed Z after several W anchors.

### 4.3. Counting later large excursions

On any fixed number of excursions after (19), as long
as all connecting edges are acceptable and intermediate
anchors W, the row $j$ satisfies
\[
                \|u_j\|\le (C_7+2)GM .                        \tag{21}
\]
Indeed on each high portion its total proper length is
$O(M)$ since the activated heights are $O(M)$ throughout.
Use the separator and projection estimate as in
[(7) of the high-readout proof](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates).
The bound also holds on each intervening portion by (12).
Thus $\sum\|\Delta u_j\|^2=o(M^2)$ on any fixed number of
portions, by the single-step bound $B\eta GM$.
The individual imbalance gives
$\|u_j\|^2\le C_7^2G^2M^2+G^2M^2+o(M^2)$ as claimed.
The use of an upper bound only avoids a need to control
the unweighted readout jump sum on low portions.
In particular by (20) the sum of the proper lengths on
these high portions is at most $C_{10}GM$ with $C_{10}$
independent of $F$.

Each subsequent **large** excursion costs at least $c FM$
in proper length on $j$, for a data constant $c>0$.
Its incoming edge is weighted. By (18) at the peak
$|a_j|\ge(F-C_5-o(1))M$ whereas at $t$ it is at most
$9M$. On that high portion let $V'$ be the proper
length on $j$. Every negative contribution to the change
of the readout square uses a wrong activation of height
at most $C_T M+B^2 V'$ by (12) at $p$. Thus
\[
        ((F-C_5-o(1))^2-81)M^2
                             \le 2(C_T M+B^2V')V'.
\]
Take $F$ sufficiently large to get the claim. This is
why the bound in (21) can be used with $G=F^2$: only
$O(G/F)$ large peaks fit.

We must also exclude arbitrarily many intervening
**significant** excursions of smaller size before the
next large one. For fixed $F$ each subsequent high
portion costs at least $b_F M$ in proper length on
$j$, for some $b_F>0$. We justify the uniformity using
(21). Suppose the length is $o(M)$ on a sequence of
such high portions with that bound, $Z_l/M$ uniformly
divergent and $j$ of fixed sign. On $[p,t]$ the ratio
$|a_j|/M$ is bounded below on that sequence, since
$\|u_j\|=O(M)$ and the states are late in their good
excursions. Thus $\sum\eta R_j=o(1)$, and consequently
the total readout variation on $j$ is $o(M)$.
Its offset $b_i=a_j z_{ji}$ in the other row satisfies
\[
             \sum\left(\|\Delta b\|_\infty+
                    \eta\sum_i\beta_i |b_i|\right)=o(M^2)
\]
by the product estimate, since $|a_j|,Z_j=O(M)$ and
$\sum\|\Delta u_j\|=o(M)$.

Put $P=\max_{[p,t]}|a_l|$. We have $P\ge16M$ from
$A_p\le(3+o(1))M$ and the peak of at least $20M$.
At $p,t$ this magnitude is at most $4M,9M$ respectively.
Take the last crossing upwards through $P/3$ before
a maximum and start at the state just reached, with
magnitude $h=P/3+o(M)$. End after that maximum at the
first state with magnitude at most $2P/3$. The whole
subinterval lies in $[h/2,5h]$ with one strict sign
since jumps are $o(M)$. There is a rise to at least
$2h$ and a fall of at least $h/2$. The
[scalar high-band exclusion](ADDITIVE-REVERSAL-CHARGE.md#2-large-readouts-with-a-different-threshold-on-each-wrong-gate)
applies because the offset cost plus the sum of squared
readout increments is $o(h^2)$. This is impossible.
This proof gives a common $b_F$ by contradiction on
individual high portions, under (21), the stated late
and fixed-sign properties and divergence of the other
activation maximum. It is independent of the length
of the chain.

Here is the precise finite use of the sequential arguments.
With $F$ fixed choose an integer
$J>2+C_{10}G/b_F$, increasing it if necessary. For a
sequence of chains with a first large excursion having
an acceptable incoming edge, analyze at most its first
$J$ excursions beginning there. Pass to fixed patterns
of marks and edges, classifying activation ratios along
subsequences as bounded or divergent. All previous
arguments on fixed numbers of portions apply. A Z
endpoint before the $J$-th is impossible by §4.2, and
$J$ such excursions are impossible by (20)–(21) and the
lower bound $b_F$. Equivalently one may use half that
lower bound by increasing $J$ once more. The number of
large excursions among the first $J$ is at most
$1+C_{10}G/(c F)$. Consequently for sufficiently small
$\delta>0$, sufficiently large lower scale and sufficiently
small step, **any** chain of good significant excursions
linked by acceptable edges has at most
\[
                         C_{11} F                             \tag{22}
\]
large ones. A first excursion with no incoming edge is
counted once more if needed. Otherwise choose violating
sequences with $\delta\to0$, $M\to\infty$, $\eta\to0$,
begin at the first large excursion after the first one,
and truncate as described. Here $C_{11}$ depends on
the fixed data and $K,T$, independently of the large
choice of $F$. The intermediate integer $J$ need not
satisfy such a bound.

## 5. Summing the levels

Choose $F$ satisfying the preceding fixed inequalities
and large enough for the absorption below. Take
$M_i=F^i M_0$, $i\ge0$, with $M_0$ sufficiently large
for (14) at $c=1/(2F)$, $D=2F^2$, and for §4.
Write $n_i$ for the number of large excursions at that
level and $\mathscr N=\sum_i M_i^2 n_i$.

At each level the number of chains in (22) is at most
one plus the number of nongood significant excursions
and the number of failed edges between good ones.
The nongood excursions themselves may also be large.
The endpoint exceptions, failed excursion budgets and
very large excursions have the same bounds as in
[the repeated-excursion count](REPEATED-HIGH-EXCURSIONS.md#3-counting-across-levels-without-a-logarithmic-factor).
In detail, endpoints and the one initial chain per
level with any significant excursion cost
$O(A_{\max}^2)$ before multiplying by (22).
A very large excursion contains a large excursion at
the next level, so their weighted sum is at most
$\mathscr N/F^2$. A non-very-large internal excursion
with budget above $\delta M_i^2$ costs a bounded
multiple of its budget. If the entering radius is below
$M_i/2$ charge its jump instead, using geometric summation
over levels crossed by a jump. Otherwise the budgets
are counted only on pre-steps with radius between
$M_i/2$ and $F^2 M_i$, hence boundedly often. At level
zero an extra entering cost below $M_0$ is at most
$\eta M_0^2$ and can be absorbed by half the failed
budget. These costs are $O(\sum(S+P))$.

For failed ordinary tests of case 2, $s<p$ and the first
mark after $s$ is in the second excursion, because there
are no marks on $(s,p]$ and (15) holds. Its radius is
in $[M_i,F^2M_i)$, giving at most two possible levels
per gap of consecutive marks. This costs $O(\sum S)$.
For failed weighted tests charge
\[
         \frac1\delta\sum_{\text{tested steps}} q_k
                                            \frac{M_i}{Z_{-,k}}.
\]
At each level these intervals are disjoint. At any step
the sum of $M_i/Z_-$ over retained levels is at most
$2/(K(1-1/F))$ since $M_i\le2Z_-/K$ and the levels are
geometric. This cost is also $O(\sum S)$.

Thus, with constants outside the last term allowed to
depend on $F$ and the chosen thresholds,
\[
        \mathscr N\le C(A_{\max}^2+\sum(S+P))
                     +(1+C_{11}F)\mathscr N/F^2 .
\]
Choose $F$ to absorb the last term. Use
[the same shell partition](REPEATED-HIGH-EXCURSIONS.md#4-summing-the-finite-band-costs)
with (14), and the deterministic
[bounded-readout estimate](BOUNDED-READOUT-CONVERGENCE.md#6-a-deterministic-estimate-on-finite-intervals)
at cap $FM_0$. Their summation and absorption apply
unchanged, since on the high shells $q+P$ equals $Q$.
This proves (3) and its convergence consequence.

## 6. Finite checks

Independent AI review checked the two prescribed-sign
bounds, the choice of constants for fixed chains, the
upper count on large peaks and the two overlap arguments.
The replay checked 6,655 grid comparisons, 3,600
discrepancy tests, 9,072 proper-step identities,
18 weighted sums and 29,523 chain words.
Run `python -B verify_o8_two_wrong_heights.py` for the
orientation and projection inequalities, the weighted
overlap bound and the counts of chains on finite words.
These tests do not certify any numerical step threshold
or simulate the compactness arguments. The possibility
of a larger wrong height relative to $A$ in (2) remains
unresolved.
