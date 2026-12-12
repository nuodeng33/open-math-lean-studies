# O8 — high excursions with a bound on just a largest-readout row

Use the simultaneous logistic update and notation of
[the bounded-readout result, §7](BOUNDED-READOUT-CONVERGENCE.md#7-consequence-for-unbounded-excursions).
There are two survivors, both readouts reverse infinitely
often, and no finite-time readout is zero. Reset after
the last death. Let $L\ge4$, $0<\varepsilon\le1$,
$B=2L+1$, $v=(0,-1,1)$ and
\[
 \begin{gathered}
 z_{ji}=[u_j\cdot x_i]_+,\qquad Z_j=\max_i z_{ji},\qquad
 Z=\max(Z_1,Z_2),\qquad A=\|a\|,\qquad
 N^2=A^2+\sum_j\|u_j\|^2,\quad I=N^2-2A^2,\\
 m_i=y_i\sum_j a_j z_{ji},\qquad
 \beta_i=\omega_i/(1+\exp m_i),\qquad
 R_j=\sum_{z_{ji}>0}\beta_i,\qquad
 R=\sum_{i:\exists j,\ z_{ji}>0}\beta_i,\qquad
 V=\frac{\sum_j a_j^2 R_j}{A^2 R}.
 \end{gathered}
\]
The update is $\Delta a_j=\eta\sum_i y_i\beta_i z_{ji}$,
$\Delta u_j=\eta a_j\sum_{z_{ji}>0} y_i\beta_i x_i$.
Time increments of squared quantities below mean differences
of squares.

**Result.** Fix any $K\ge1$, $0<\rho<1/4$. Say a state
is covered if **some** row $j$ with $|a_j|=\max_i |a_i|$
has $Z_j\le K A$. Use all training gates on that row,
and no restriction on the other row. There are fixed data
and cutoff dependent constants $M_0,C$ such that for all
sufficiently small fixed steps and all horizons,
\[
 \begin{split}
 \max_{k\le n}N_k^2+\sum_{k<n}
    \left(\|\Delta a_k\|^2+\sum_j\|\Delta u_{j,k}\|^2\right)
       &\le C_{\rm init}+ C\eta \sum_{k<n} P_k,\\
 P_k&=\mathbf1_{\{A_k\ge M_0,\ \text{uncovered}\}}
       \left[(A_{k+1}^2-A_k^2)_+
                    +\eta A_k^2 R_k\mathbf1_{\{V_k<\rho\}}\right].
                                                               \tag{1}
 \end{split}
\]
Here $C_{\rm init}$ may depend on the trajectory.
In particular the parameters converge to a finite balanced
zero-readout endpoint if all sufficiently late high states
are covered, or if $\sum P_k<\infty$.

The previous estimate charges all high states with $V<\rho$.
This variant localizes both costs to uncovered high states
but also retains the positive radial variation there. The
two bounds do not dominate one another in general. In
particular an uncovered rise with $V\ge\rho$ is still
charged here. No assertion that the charges are summable
on all paths is made.

## 1. A constant-sign row between two small endpoints

There is a grid constant $C_0$ such that on any single
row with one strict readout sign throughout an interval,
including its two endpoint states $0,n$,
\[
 \max_{k\le n}(|a_k|+Z_k)
        \le C_0(|a_0|+|a_n|+Z_0+Z_n) .                        \tag{2}
\]
This uses just the row's update with arbitrary positive
residual weights of total at most one and sufficiently
small step. In this section $Z$ is the row's own maximum.

Put $t=u_2-u_1$, $b=u_0$ in hidden coordinates, and write
$z=z_{pc}$ for the activation at an input. Use the following
two observations.

* If a positive-label input is active, either $t\ge-Z$ or
  $b+t\ge-LZ$. For $1\le p<c$ compare with the swapped
  input $(c,p)$ to get the first inequality. For $(0,c)$
  assume $t<0$. If $u_1\le0$, then $u_2<0$,
  so the gate at $(0,1)$ is positive and
  $b+t=b+u_2-u_1>0$. If $u_1>0$, the signed gate at
  $(L,1)$ exceeds $L u_1-(c-1)u_2> (L-c+1)u_1$ when
  $c>1$, with the obvious weak comparison when $c=1$.
  Thus $u_1\le Z$, and $b+t> -c u_1\ge-L Z$.
* If a negative-label input $(p,c)$ is active, then
  $t\le Z$ by swapping. Also
  $0<b+u_2+(p+c-1)u_1+(c-1)t\le c Z+(p+c-1)u_1$,
  so $u_1>-Z$ and $b+t=b+u_2-u_1\le2Z$.

Write $s$ for the readout sign, $A_*= \max |a|$ and
$R^+$ for the active positive-label residual mass of
this row. Increments of **both** $s t$ and $s(b+t)$
are at least $\eta |a| R^+$, by the coefficients
$|c-p|$ and $y_i+|c-p|$.

Suppose first $s=1$. If there is no positive activation
initially then all gates and the readout magnitude can
only decrease. Otherwise let $k$ be the last pre-step
with a negative-label activation. If there is none,
all gates and the readout magnitude are nondecreasing.
Through the step from $k$ there is in the remaining
case a bound
\[
              \sum_{i\le k}\eta |a_i|R_i^+
                       \le C(Z_0+Z_n+\eta A_*).               \tag{3}
\]
Indeed $Z_k\le Z_n+B^2\eta A_*$ since all subsequent
steps increase all signed gates. Use the first observation
at the start, and the second at $k$, allowing $\eta A_*$
for that step. As only positive inputs can increase gates,
(3) gives $\max Z_i\le C(Z_0+Z_n+\eta A_*)$, including
the nondecreasing suffix. If a peak $A_*$ is higher than
$|a_n|$, it occurs at or before $k$. To rise from at most
$A_*/2$ to the peak after the last such low state, the
first step adds at most $\eta\max Z_i$. All further
upward increments total at most
$2(\max Z_i)\sum_{i\le k}\eta |a_i|R_i^+/A_*$. If there was
no such low state use $A_*\le2|a_0|$. These inequalities
give (2) by taking $\eta$ small.

For $s=-1$, absence of a negative activation initially
means only positive inputs act and all gates and the
magnitude decrease. Otherwise use the second observation
at the start and the first at the last pre-step $k$ with
a positive activation. Without one the endpoint dominates.
The two monotone quantities again give (3).
Reading the gate bounds backwards, only positive inputs
can cause decreases, so $\max Z_i\le C(Z_0+Z_n+\eta A_*)$.
A peak above $2|a_n|$ must fall to at most half its size
before the end. Until and including this first fall
each decline is at most $\eta R_i^+\max Z_i$ and the
pre-step magnitude is at least $A_*/2$. Hence
$A_*^2/4\le (\max Z_i)\sum_{i\le k}\eta |a_i|R_i^+$.
This proves (2) also in the negative case.

## 2. Two useful uniform estimates

### 2.1. One arbitrary partner on a finite interval

For a single row with arbitrary moving offsets $l_i$
in the training logits define
\[
       F=\eta^{-1}\|\Delta l\|_\infty+\sum_i\beta_i|l_i|.
\]
Write $I_j=\|u_j\|^2-a_j^2$. Suppose $M\ge1$ and for a
fixed $D$,
\[
 \max |a_j|\le DM,\qquad
 \max\|l\|_\infty\le D M^2,\qquad \sum\eta F\le D M^2 .
\]
Then for a data constant $c_*>0$ independent of $D$ and
all sufficiently small steps,
\[
    \Delta_{\rm interval} I_j+
       c_*\sum\left((\Delta a_j)^2+\|\Delta u_j\|^2\right)
                                     \le C_D\eta M^2 .         \tag{4}
\]
There is no restriction on the initial hidden norm, even
on this row's positive activations.

Here is the finite-horizon detail of
[the additive forcing argument](ADDITIVE-REVERSAL-CHARGE.md#4-charging-the-high-intervals).
Use its scalar budget $Q_i=(\Delta a_j)^2+\eta F_i$,
fixed threshold $m_0$ and selected high intervals. For
an arbitrary last band, allow one extra starting square
of size $O_D(M^2)$ in the geometric summation. Indeed a
cheap string first decreases then increases geometrically
in starting magnitude. If it is cut by the horizon its
last starting square may use the magnitude bound. A string
exiting below threshold has no such need and the usual
entry charges apply. The additional possible last
singleton and the initial high band's start can also use
$O_D(M^2)$. Thus (7) there gives
\[
  \sum_{\rm high}\|\Delta u_j\|^2\le C\eta(D' M^2+\sum Q_i),
 \quad m_0\sum_{\rm high}\|\Delta u_j\|+m_0^2 N_H
                              \le C(D' M^2+\sum Q_i)
\]
with $D'$ depending on $D$ and $N_H$ counting the selected
intervals. Use (5)–(6) there on complementary low pieces,
keeping a fixed positive multiple of the squared hidden
increments on complete blocks since
$\|\Delta u_j\|^2\le B^2\eta^2 a_j^2 R_j^2$. Incomplete
blocks can pay the same term with their bounded residual
length cost. On high pieces compare the clipped corrections
at endpoints by the Lipschitz loss bound there and use
the exact imbalance identity, allowing twice the squared
hidden cost. The result for the corrected potential is
a decrease of at least a fixed multiple of both squared
increments minus $C\eta(D' M^2+\sum Q_i)$.

At the two outer endpoints the scalar envelope $P$ in
[§3 there](ADDITIVE-REVERSAL-CHARGE.md#3-bounded-readouts-and-the-envelope)
is at least $-\lambda(4m_0)^2/2$ by trial zero and at
most $\mathcal L(l)\le\log2+\|l\|_\infty$ by nonnegativity
of loss. This is why the companion's unbounded activation
needs no boundary term here. Absorb $C\eta\sum(\Delta a_j)^2$
and use the bound on $\sum\eta F$. This proves (4).

### 2.2. A wrong gate at the largest activation scale

For each fixed $b>0$ there is a small step bound and a
large cutoff such that on the two-reverser paths
\[
  Z_j\ge b Z,\quad Z\text{ above cutoff},\quad A\le c_b Z
                     \quad\Longrightarrow\quad
       \max_{y_i a_j<0}z_{ji}>\gamma |a_j|                    \tag{5}
\]
for a small $c_b>0$ and the grid constant $\gamma$ of
[the macroscopic wrong-gate proof](MACROSCOPIC-WRONG-GATE.md).
This form uses the **activation** scale rather than the
joint parameter norm. We give the change in the bootstrap.

Suppose the conclusion fails. At this state put $Z=Z_0$,
$H=b Z_0/(2BD_0)$ where $D_0$ is the norm constant of §1
there, and take $c_b$ so $A\le H/2$. Then
$\|u_j\|\ge b Z_0/B>D_0 H$. On every future prefix with
$A\le H$, that proof's (2) controls the row's readout
variation and its hidden path length by $C H$. Thus all
its activations are at most $C Z_0$. For its partner's
offset $l_i=a_j z_{ji}$ we have
$\sum\eta F\le C Z_0 H$ by the same product estimate as
in §2 there. Apply (4) with scale $Z_0$ to the partner.
Its hidden squared norm grows by at most $C Z_0^2$
on every such prefix. By
[the active projection estimate (6)](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates),
its activations are at most $C Z_0$ as well. A first step
leaving $A\le H$ therefore ends with $A\ge H$ and
$Z\le C Z_0\le C_b A$. Here the activation increment uses
only the pre-step bound on $A$. This strict increase is
forbidden by [part 1 of the large-readout theorem](TWO-REVERSERS-LARGE-READOUTS.md)
for sufficiently small step and large $Z_0$. Remaining
under the cap forever contradicts the sign persistence
from the macroscopic wrong-gate estimate. This proves (5).

## 3. A cheap high interval

In this section omit the cutoff $A_k\ge M_0$ from $P_k$
in (1), calling the resulting expression $P_k^0$.
Use the budget $Q_k=\|\Delta a_k\|^2+P_k^0$ and the
increment sum $S_k=\|\Delta a_k\|^2+\sum_j\|\Delta u_{j,k}\|^2$.

**Lemma.** Fix any constants $0<c<1<D$. There are constants
$C_{c,D}$ and $\delta>0$ such that for large $M$ and
sufficiently small step, on every interval with
\[
          cM\le A\le DM,\qquad \sum Q_k\le\delta M^2          \tag{6}
\]
including both endpoints in the range condition,
\[
      I_{\rm end}-I_{\rm start}+c_*\sum S_k
                                 \le C_{c,D}\eta M^2 .        \tag{7}
\]
Decrease $c_*$ of (4) to at most $1/2$ if necessary.
Moreover for a sufficiently large **fixed** $F$ depending
on $K$ and the data, an interval as in (6) cannot start at
$A=M$, reach $A\ge F M$ and end with $A\le2M$. The same
$F$ works before choosing the fixed bounds $c,D$ around
that rise and fall.

We prove both conclusions by sequences with
$\eta\to0$, $M\to\infty$ and $\sum Q_k=o(M^2)$. Failure
of (7) would give a sequence with the left side divided
by $\eta M^2$ tending to positive infinity. For the second
conclusion use violating intervals. Constants in the
following argument may depend on $c,D$ unless specified.

### 3.1. Uncovered intervals and late states

On an interval with all pre-steps uncovered, the budget
controls the full charge in
[(18) of the residual-clock proof](RESIDUAL-CLOCK-FIRST-PASSAGE.md#33-the-high-readout-estimate-for-arbitrary-duration).
Thus $\sum\eta R\le C$ there. That proof works on $[c,D]$
in normalized radius, with the lower bound $c^2$ in the
separator projection and $D^2$ replacing the upper radius
square. More explicitly, the duration until small hinge
is bounded by the squared-radius telescope using $D^2$.
In each subsequent unit of residual time the same compactness
proof forces a positive radial gain, restarting at a zero
hinge before the end of each completed piece. The argument
uses only a positive lower radius and a fixed upper radius.

Call states late along the sequence when their elapsed time
since the beginning, in increments $\eta$, tends to infinity.
At any late state the preceding ordinary time interval of
length one has, in units of $M$, vanishing variation in
the sense of **oscillation** of the readouts and hidden
vectors, and
\[
           \sum_{\rm window}\eta E_k\to0,\qquad
           E_k=\sum_i\omega_i[-m_{i,k}/M^2]_+ .               \tag{8}
\]
Here the word variation does not assert a bound on the sum
of absolute increments. To justify this without a bound on
the initial hinge, use (4) in the residual-clock proof.
On any window of fixed length $T$ the sum of $\eta E_k$
is at most $D^2/2+O(T/M^2)+o(1)$. Shift the late state to
time zero. On each compact subinterval of $(-\infty,0]$
the harmonic-sum argument of
[§2.1 there](RESIDUAL-CLOCK-FIRST-PASSAGE.md#21-compactness-of-the-cumulative-hinge)
works by allowing one extra unit of time on the left.
In detail for a pair at distance $\le h$ choose a
predecessor at distance in $[h,\sqrt h]$ minimizing
distance times hinge. That product is $O(1/\log(1/h))$
by the uniform integral bound. Inequality (9) there gives
a vanishing modulus for the cumulative hinge and the
normalized readouts. Hidden displacements are Lipschitz.
Use a diagonal subsequence, subtracting the final values
for the cumulative hinge and hidden vectors.

The limiting cumulative hinge is nondecreasing and concave
on this half-line. Indeed the translated-gate and weak
weight arguments in
[§§2.2–2.3 there](RESIDUAL-CLOCK-FIRST-PASSAGE.md#22-the-sign-of-the-averaged-hidden-term)
are interior arguments on each fixed compact window.
They use only the preceding compactness and the vanishing
squared readout increment sum. Thus on such windows
$F_{\rm hinge}''+\sum_j\|\dot w_j\|^2\le0$ distributionally,
with $w_j$ the normalized hidden displacements. The
cumulative hinge has total increase at most $D^2/2$ on the
whole half-line by the bound for each fixed $T$.
Concavity and monotonicity force it to be constant, since
any positive chord slope would continue backwards. Hence
the limiting hidden paths are constant too. To see that
readout oscillation vanishes, choose a state before the
window at ordinary distance between one and two from its
start with $E=o(1)$, by the integral bound just proved.
The two-time inequality (6) there now has vanishing
right side and vanishing gate term from this state through
the window. This proves (8) and the oscillation assertion
by subsequences.

On any interval of uncovered pre-steps starting late the
normalized squared radius loses at most $o(1)$ from start
to end. In fact choose an earlier starting state within
$o(1)$ ordinary time with $E=o(1)$ using (8) (choose the
window length tending to zero sufficiently slowly). This
adds only $o(1)$ to the normalized bad charge, and changes
the radius by $o(1)$. Use the
[residual-clock radial lower bound](RESIDUAL-CLOCK-FIRST-PASSAGE.md#32-radial-growth)
with its total residual duration bounded as above. For
duration larger than two, one can restart at a zero hinge
in the part between lengths one and $3/2$ each time.
There are boundedly many pieces. This proves the assertion.

### 3.2. There is a bounded row

If no pre-step is covered, (7) follows from the residual
duration bound and the exact imbalance identity. The
positive radial changes sum to $o(M^2)$, ruling out the
specified rise. Otherwise the following alternatives exhaust
the possibilities after passage to a subsequence.

* Both activation maxima are $O(M)$ throughout.
* One fixed row $j$ has $Z_j=O(M)$ throughout, and for
  the other row $l$, $\min Z_l/M\to\infty$.

To prove this, if both maxima are $O(M)$ at any common
state, then both are $O(M)$ throughout. Backwards from
this state the hidden squared norms can increase by at
most $D^2 M^2+\sum\|\Delta a\|^2$ by the imbalance
identity. Use the active projection argument backwards:
the displacement lies in the span of inputs used in
the reversed steps so far. At the introduction of a new
normal its functional at the nearer end of this reversed
step is at least $-B^2\eta DM$ since it was active at the
forward pre-step. This replaces zero in the lower bound
of the [basis proof](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates).
Every denominator there is bounded away from zero by
finiteness. This gives $O(M)$ backwards. The argument
works on an individual row, even without a bound on
the other row at the reference state.

Forwards from the common state use the same projection
estimate up to the first cumulative hidden squared
increment sum reaching $M^2$. Until this stop, including
one-step overshoot, each hidden squared norm increases
by at most $(D^2+2)M^2$. Hence both maxima remain
$O(M)$ with a fixed constant. By the
[large-readout decrease](TWO-REVERSERS-LARGE-READOUTS.md)
the squared readout norm decreases by a fixed fraction
times $\eta$ on every such step, since $A\ge cM$.
The elapsed ordinary time up to the stop is bounded,
forcing total squared hidden cost $O(\eta M^2)$,
a contradiction to stopping. This proves the propagation.

Thus if the common-state case fails, only one row can
witness coverage anywhere along the interval: otherwise
propagate the later witness's bound backwards to the
earlier one. Pass to a fixed such row $j$. In any gap
between its covered states, also before the first and
after the last, the residual duration of the uncovered
steps is bounded. Each such step moves its hidden vector
by at most $B\eta D M R$, and a covered step has the
same bound. Therefore $Z_j=O(M)$ throughout. Take
$\min Z_l/M\to\infty$ by the same common-state argument.
This proves the alternatives. In the first case the
large-readout decrease applies throughout, proving both
claims of the lemma.

### 3.3. The bounded row stays significant

In the second case we claim that at late states
$|a_j|/M$ is bounded away from zero on any given sequence.
Otherwise choose late states with $|a_j|/M\to0$.
Then $|a_l|\ge cM/2$ and (5) gives a wrong activation of
height at least $\gamma cM/2$ on $l$. This gives negative
margin of order $M^2$ since the other row contributes
$o(M^2)$. The same holds on the preceding unit ordinary
window by the oscillation statement of (8), contradicting
the hinge integral there. In particular, on any suffix
whose initial states are late, row $j$ has one sign and
a positive lower bound on $|a_j|/M$ after a subsequence.
The sign follows from $\max\|\Delta a\|=o(M)$.

For (7), if the claimed normalized cost were unbounded,
we could discard an initial ordinary duration tending
slowly to infinity, retaining unbounded cost on the
remainder. Indeed the upper bound on the cost per step
is $C\eta^2 M^2$ by the imbalance identity. On the late
suffix the separator bounds $\sum\eta |a_j| R_j$ by a
constant times the row's total displacement between the
two endpoints. The latter is $O(M)$: apply the active
projection estimate from the suffix start with
$G\le D^2 M^2+B^2\eta D M\sum\eta|a_j|R_j$ and solve
the resulting quadratic inequality. Thus
$\sum\eta R_j\le C$ there. Its offset $l_i=a_j z_{ji}$
for the other row has size $O(M^2)$ and
\[
          \|\Delta l\|_\infty+\eta\sum_i\beta_i|l_i|
                                      \le C\eta M^2 R_j ,
\]
by $Z_j=O(M)$ and both updates. Apply (4) to the other
row. Row $j$ itself costs $O(\eta M^2)$ in squared hidden
increments. This contradicts unbounded normalized cost.

### 3.4. The rise and fall

Take a violating rise and fall. The first crossing of
$A\ge 3M$ is late, since the squared radius can increase
by at most $2\eta/e+\|\Delta a\|^2$ per step. Take $F>6$.
Before the first crossing of $FM$ there must be a
covered state after this $3M$ crossing at magnitude
at most $4M$: otherwise the rise through $4M$ charges
at least $(16-9-o(1))M^2$ to uncovered positive increments.
After the peak there must be a covered pre-step or the
uncovered radial lower bound of §3.1 is violated.
Moreover the **last** covered pre-step after the peak
has magnitude at most $(2+o(1))M$ by applying that
bound to its uncovered suffix and using
$\max\|\Delta a\|=o(M)$.

Between the two covered states $j$ has fixed sign, and
their gate maxima on this row are at most $4K M$ and
$3K M$. By (2) there is a constant $C_4$ depending only
on the data and $K$, independently of $c,D,F$, such
that throughout this part
\[
                     |a_j|+Z_j\le C_4 M .
\]
At the peak $|a_l|\ge(F-C_4)M$. By (5) the row contributes
a wrong margin of magnitude at least
$\gamma(F-C_4)^2 M^2$. Choose $F$ large enough that
$\gamma(F-C_4)^2>2 C_4^2+1$. This negative margin,
even after adding row $j$, contradicts (8) at this late
state by the same unit-window argument. This proves the
lemma, with the choices in the stated order.

## 4. Global first passage

Fix $F$ of the lemma, then take $c=1/(2F)$ and $D=2F^2$
in (6). Choose the lower scale $M_0$, small budget
$\delta$ and upper step accordingly. Take the step also
sufficiently small for the
[finite bounded-readout estimate](BOUNDED-READOUT-CONVERGENCE.md#6-a-deterministic-estimate-on-finite-intervals)
at $H=4F M_0$. Reduce $c_*$ further to fit its squared
increment coefficient.

Mark the maximal runs of pre-step $A\ge M_0$ which
reach $H$, including their entering steps from below
if present. Also mark the last step separately if needed
to cover a last endpoint at or above $H$. Ignoring entering
steps for now, divide each run into successive bands
starting at the current $M=A$. Stop a band just after
exiting $[M/F,FM]$, reaching a budget
$\sum Q\ge\delta' M^2$ or ending the run. Call it
expensive if it reaches this budget, even at an exit.
Use the actual cutoff in (1) for $Q$ throughout.
Fix $\delta'$ so small that $\sqrt{\delta'}<1/(2F)$
and $\delta'(1+(F+\sqrt{\delta'})^2)<\delta$.

Each band costs at most $C\eta M^2$ in
$\Delta I+c_*\sum S_k$, by (7) before the last step and
the single-step upper bound on that step.
A cheap up exit is to a magnitude between $FM$ and
$(F+\sqrt{\delta'})M$. It cannot be followed by a cheap
down exit. The two bands together, including the last
endpoint, satisfy (6) with the fixed $c,D$, and their
last radius is below $2M$. This contradicts §3.4.
An up exit followed by a cheap final return below $M_0$
is excluded by the same argument, since this would be
a down exit.

Thus the sum of the starting squares and $M_0^2$ times
the number of marked runs are bounded by
\[
         C\left(1+A_{\max}^2+
                         \sum_{\rm marked} Q_k\right) ,
     \qquad A_{\max}=\max_{k\le n} A_k .
\]
Indeed, as in [the geometric accounting](RESIDUAL-CLOCK-FIRST-PASSAGE.md#5-charging-the-high-pieces-and-closing-the-bound),
starts in a cheap string decrease then increase by
geometric factors. An expensive band pays its starting
square and the next one, since the latter is at most
$2F^2 M^2+2\|\Delta a_{\rm last}\|^2$. A cheap string
ending at an expensive band can charge a last upward
exit to that band. A cheap string ending below threshold
cannot have had an up exit. If a run enters from below
at $A\ge 3M_0/2$, its entering step pays at least a ninth
of that starting square. Otherwise a run reaching
$4FM_0$ and returning below $M_0$ needs an expensive
band, since a cheap up exit would be necessary and
could not be undone cheaply. The initial run and the
horizon-truncated run may each use $A_{\max}^2$.
The possible final singleton costs once. This proves
the stated sum with bounded multiplicities.

The entering steps cost $O(\eta^2 M_0^2)$ each in the
same upper bound by the imbalance formula. On unmarked
pieces both endpoint norms are at most $H$ so use
the finite bounded-readout estimate, costing $O_H(\eta)$
per piece. Summing, and absorbing the terms
$C\eta\sum\|\Delta a\|^2$, gives
\[
      I_n+c'\sum_{k<n} S_k
          \le I_0+C\eta\left(1+A_{\max}^2+\sum_{k<n}P_k\right).
\]
Finally, the [individual excursion estimate](TWO-REVERSERS-LARGE-READOUTS.md#5-iteration-and-proof-of-the-theorem)
and the lower bound for each row's imbalance give
$\max N_k^2\le C_{\rm init}+C\max(I_k)_+$.
Apply the last inequality on every prefix, absorb the
$A_{\max}^2$ term and then use it at the horizon to prove
(1). When $\sum P_k<\infty$ the resulting boundedness
gives a positive lower bound on each survivor's residual
sum at each step, since the logits are bounded on this
path. Hidden square summability and the separator force
$\sum A_k^2<\infty$. The
[cluster-point proof](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
finishes the convergence claim.

## 5. Finite replay

Independent AI review checked the activation-scale argument,
late-window compactness, the order of choices of constants
and the first-passage costs. The replay passed 10,985
grid states, 9,216 constant-sign subintervals and 312
ordered band strings. Run
`python -B verify_o8_dominant_activation.py` with assertions
enabled for the grid comparisons, constant-sign estimates,
high-budget arithmetic and geometric strings. These are
finite checks only, not a simulation of the compactness
or long-time conclusions.
