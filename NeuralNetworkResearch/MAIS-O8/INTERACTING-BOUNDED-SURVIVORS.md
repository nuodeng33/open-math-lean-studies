# O8 — one common unbounded sign with arbitrary bounded survivors

Consider the original simultaneous ReLU logistic update, any finite
width and length $L\ge4$, fixed $0<\varepsilon\le1$ and an
absolutely continuous initialization. Call a unit unbounded if
its parameter sequence is unbounded. A train-dead unit is frozen.

**Theorem.** For each sufficiently small fixed positive step,
consider trajectories with at least one unbounded unit, all
unbounded units having an eventual common strict sign. On this
event, outside a null set, every bounded survivor eventually
activates only examples whose label is that common sign.
Consequently its readout sign stabilizes and its training mask
stabilizes. The strict probe verdict is almost surely eventually
constant on the event. If the common sign is negative, the total
probe tends to minus infinity. If it is positive the total probe
is eventually nondecreasing with a finite limit, and its eventual
strict verdict is positive exactly when that limit is positive.

This extends [the one bounded reverser argument](QUIET-STRETCH-EXCLUSION.md)
to an arbitrary number of bounded units, including bounded units
whose signs do stabilize. No sign or mask restriction is placed
on bounded units at the outset.

## 1. Initial reductions

Orient the sign as positive as in §§1–3 of the cited proof.
In these coordinates $\mathcal R$ denotes positive-label and
$\mathcal W$ negative-label examples. Use $B=2L+1$ and
$\omega_*=\min_i\omega_i$. Correct and wrong in this proof
always refer to $\mathcal R,\mathcal W$ respectively, regardless
of the sign of a bounded unit. Remove dead units on a finite tail
and write $U$ for the nonempty unbounded group. The remaining
training offset is bounded. The estimates in those sections
use only a bounded offset and therefore give, on a tail,
\[
 t_j\to\infty,\quad t_j/2\le A_j\le 3Bt_j/2,\quad
 \|u_j\|\le Bt_j,\quad
 u_j\cdot x_i\ge t_j/(8L)\quad (j\in U,\ i\in\mathcal R).
\]
Put $S=\sum_{j\in U}t_j^2$ and
\[
        P=\sum_{i\in\mathcal R}\frac{\omega_i}{1+\exp(f_U(x_i))}.
\]
Then $P\le\exp(-S/(16L))$, the actual correct residual sum
is between two positive constants times $P$, and each wrong
residual is at least $b_*>0$. Constants on a trajectory may
depend on the bounded offset. The step choice does not.
A pulse is a step on which some unit in $U$ activates a wrong
example. Other steps are quiet. Through time $T$ there are
$O(\log\log(T+e^e))$ pulses and the whole surviving parameter
norm is $O(\log(T+2))$ by the bounded-offset estimate.
All these facts allow arbitrary bounded survivors.

For a bounded survivor use $a,u$ for its readout and hidden
vector, $z_i=u\cdot x_i$, and $W=\max_{i\in\mathcal W}[z_i]_+$.
At any sufficiently late step with $W>0$, every training gate
moves opposite to the readout. More precisely, for
$g=\sum_{z_i>0}y_i\beta_i x_i$ with actual logistic residuals,
\[
          -B^2\le g\cdot x_i\le-b_*/2\quad\text{for all }i.
                                                               \tag{1}
\]
This follows from positive training inner products and $P\to0$.
When $W=0$ all gates move with the readout.

## 2. The wrong class is eventually absent or always present

Suppose $W=0$ at a late time. If $a<0$, the gates decrease until
death, persistence of this sign, or entry to a positive readout
with $W=0$. While $a>0,W=0$, all gates and the readout increase.
If this turns on a wrong gate, its height at the new step is at
most $C\eta aP$. By (1) the next update switches all wrong gates
off again and decreases the readout by at most $C\eta^2 aP$,
preserving positivity. This argument uses the previous step's
$P$, not a ratio of residuals across a pulse.

We prove such isolated wrong activations cannot recur indefinitely.
Write $A_j$ for the positive bounded readout immediately before
the update at the $j$-th such activation, and let $P_j^-$ be $P$
one step earlier. The loss of squared readout on the update is
at most $C\eta^2 A_j^2P_j^-$, since the previous readout was
at most $A_j$. Immediately afterwards every wrong gate is at
most $-c\eta A_j$ for a fixed trajectory constant $c>0$.
The following correct-only steps up to and including the step
creating activation $j+1$ therefore have total
\[
         D=\sum_{k,i\in\mathcal R} d_{ki}\ge c\eta A_j/B^2,
 \qquad d_{ki}=\eta a_k\beta_i(k)\mathbf1_{\{z_i(k)>0\}} .
\]
Here the sum in $k$ ranges only over those correct-only steps.
If $A_{j+1}\ge2 A_j$ there is already a fixed multiplicative
gain. Otherwise throughout this interval $a_k\le2A_j$, so
$\max d_{ki}=o(\eta A_j)$ along the putative infinite sequence.

For one correct input, after its first positive step its gate
stays positive and is at least the sum of its own earlier
$d_{ki}$ in this interval, since $\|x_i\|^2\ge1$. The squared
readout gain over this interval is at least
\[
  2\sum_{k,i}d_{ki}[z_i(k)]_+
 \ \ge\ \sum_i\left(\sum_k d_{ki}\right)^2-\sum_{k,i} d_{ki}^2
 \ \ge\ D^2/L^2-D\max d_{ki}.
\]
This is at least $D^2/(2L^2)$ eventually, dominating the previous
loss. Thus $A_{j+1}^2\ge(1+c'\eta^2)A_j^2$ for some $c'>0$
on a late tail of activations, impossible for a bounded unit.

It follows that each bounded survivor eventually has $W=0$
always or $W>0$ always. In the former case its signed readout
$a$ is nondecreasing, so has eventual fixed sign off the
finite-time null sets. Each gate is then monotone and the mask
stabilizes. Denote the set of the latter, always-present units
by $J$. The remaining proof excludes $J\ne\varnothing$.

## 3. Smallness in the interior of a long quiet interval

At quiet steps all correct logits of $U$ increase. There exist
constants $c,C>0$ so that for $i\in\mathcal R$,
\[
       c\eta S P\le f_U'(x_i)-f_U(x_i)\le C\eta S P .        \tag{2}
\]
Indeed each hidden gate grows between positive constants times
$\eta t_j P$ by positivity of all inner products and correct
coverage. Readout growth is nonnegative and at most $C\eta t_jP$.
Multiply the two factors and sum. Thus $P'/P\to1$ uniformly
along late quiet steps since $SP\to0$.

For each member of $J$ on the entire tail we have
\[
 a'=a-\eta b_k W+\eta e_k,\qquad W'=W-\eta c_k a,\qquad
 0\le e_k\le C P,\quad 0<c\le b_k,c_k\le C_0              \tag{3}
\]
where $C_0$ can be $B^2$. For the scalar update use the sum
of wrong residuals times their positive gates divided by $W$.
For the maximum use (1), since $W,W'$ are positive.
With $Z=W+|a|$, if $a<0$ then
$Z'\ge W'-a'\ge (1+c\eta) Z-C\eta P$.
If $a\ge0$, use the previous step and
\[
 Z=W+a=(1-\eta b_{k-1})W_{k-1}
       +(1-\eta c_{k-1})a_{k-1}+\eta e_{k-1}
 \le (1-c\eta) Z_{k-1}+C\eta P_{k-1}.
\]
On a quiet interval, a sufficiently large value of $Z/P$ at
an interior point therefore forces a neighbor with value at least
$(1+c_1\eta)Z/P$ for some $c_1>0$, by the ratio estimate after
(2). The next forced neighbor cannot be the previous point.
Iteration moves monotonically to one of the interval boundaries.

Over an interval $[K,T)$ the logarithm of the maximum possible
$Z/P$ is bounded above by $C\log^2(T+2)$ from the parameter
norm bound and the quadratic logits. Thus after discarding at
most $C'\log^2(T+2)$ steps from each end of a sufficiently late
quiet interval, the remaining consecutive steps satisfy
\[
                 |a|+W\le C''P\qquad(j\in J).                \tag{4}
\]
All constants can be taken common to the finite group. We use
this estimate only on the retained middle, and may drop an extra
step at either edge.

## 4. Counting words on the retained middle

On this middle every bounded unit changes its parameters by at
most $C\eta P$ in a step. For $J$ this follows from (3)–(4)
and the hidden update. The other bounded units have only correct
activations. Hence changes of bounded-subnetwork logits on all
training data are at most $C\eta P$.

Fix a unit in $J$. Let $\beta_i^0$ be the actual residual with
just this unit's readout replaced by zero. Put
\[
 b=\sum_{i\in\mathcal R}\beta_i^0[z_i]_+
               -\sum_{i\in\mathcal W}\beta_i^0[z_i]_+ .
\]
This $b$ is a new scalar, distinct from the coefficients in (3).
The actual step has $a'=(1-\eta\lambda)a+\eta b$ where
$\lambda\ge0$ tends uniformly to zero on these late middle steps.
Use the integrated sigmoid derivative. Correct logits diverge
along the integration segment while wrong gate heights are
$O(P)$ when active.

Hold $\beta_i^0$ fixed and change the gates. Then $b$ changes
to $\widetilde b=b+\eta c'_k a$, with
$0<c'\le c'_k\le B^2$ on a late tail: at least one wrong
gate is active at both ends by (1) and the nonempty wrong
mask at both ends. Its contribution gives a positive lower
bound on the difference quotient, while the adverse correct
part is $O(P)$. The argument uses only the direction of motion
in (1) and the lower bound on wrong residuals.

For the update of the coefficients there exists a common
$\rho_k$ close to one with
\[
 \frac{(\beta_i^0)'}{\beta_i^0}\le\rho_k\ \ (i\in\mathcal R),
 \qquad
 \frac{(\beta_i^0)'}{\beta_i^0}\ge\rho_k\ \ (i\in\mathcal W).
\]
In fact on wrong inputs $U$ is off at both ends, so the log
ratio is at least $-C\eta P$ by the bounded-unit change and
the log sigmoid's Lipschitz bound. On correct inputs the logit
without this unit increases by at least $(cS-C)\eta P$ by (2).
At large positive logits the derivative of log residual is
at most $-1/2$, so take $\rho_k=\exp(-C\eta P)$ after increasing
the tail time. In particular $b'\le\rho_k\widetilde b$.

A change $a>0>a'$ forces $b<-(1-\eta\lambda)a/\eta$ and then
$b'<0$, since $1-\eta\lambda>\eta^2B^2$. Once both $a,b$
are negative they remain so through the middle. There are at
most two readout sign changes per unit in $J$ on this interval,
and gate monotonicity on each piece follows from (1). The other
bounded masks are fixed on the tail and the unbounded masks
are fixed on quiet steps. Thus the number of full mask words
on a retained middle of length $n$ is polynomial in $n$ with
degree depending on the finite data and width.

## 5. Simultaneous expansion with several bounded units

One needs expansion even though the fastest expanding unit can
change along a word. We give an elementary product estimate.
Use Euclidean norms on single units. At quiet steps the difference
coordinates of a member of $J$ are $\alpha=\Delta a$ and
$v=-\Delta u$. Define
\[
   H(G)(\alpha,v)=(\alpha+\eta G\cdot v,\ v+\eta\alpha G),
 \quad G=\tfrac12\sum_{i\in\mathcal W:z_i>0}\omega_i x_i.
\]
All coordinates of $G$ are nonnegative, $G_0\ge d_*=\omega_*/2$,
$\|G\|\le B G_0\le B$. Denote by $e=(1,0,0,0)$ the readout
direction. Let $M$ be any $n$-step product of these matrices and
$m=e^\top M e$. Then
\[
 m\ge\tfrac12(1+\eta d_*)^n,\qquad
 \|M e\|,\|M^\top e\|\le C_B m.                             \tag{5}
\]
Indeed starting from $e$ the intercept difference $v_0$ remains
nonnegative and at most $\alpha$ since the other coordinates are
nonnegative and $\eta G_0<1$. The sum $\alpha+v_0$ grows by at
least $1+\eta d_*$ per step and $\|v\|\le Bv_0$. The same
argument in reverse order applies to the transpose. One can take
$C_B=1+B$.

We claim
\[
      \left\|M-\frac{(M e)(M^\top e)^\top}{m}\right\|
                 \le C_B'\exp(C_B'\eta^2 n).                \tag{6}
\]
To prove it, first take a trajectory with terminal $\alpha_n=0$.
The transpose bound applied to every remaining product gives
$|\alpha_i|\le B\|v_i\|$ throughout, by the stronger
$\|v\|\le B\alpha$ on the transposed readout column. Put
\[
 L_i=\|v_0^{\rm init}\|^2+
           \sum_{j<i}\eta^2 B^2\alpha_j^2 ,
\]
where $v_0^{\rm init}$ denotes the full initial hidden difference.
The identity for $\|v\|^2-\alpha^2$ has increment
$\eta^2\alpha^2\|G\|^2-\eta^2(G\cdot v)^2$.
Thus $\|v_i\|^2-\alpha_i^2\le L_i$. At every index with
$\alpha_i\alpha_{i+1}\le0$, $|\alpha_i|\le\eta B\|v_i\|$ and
$\|v_i\|^2\le2L_i$. Also
$\|v_{i+1}\|\le(1+\eta^2 B^2)\|v_i\|$ there.

For a run of one strict sign $s$ starting at $l$ and ending at
the last pre-step index $b$ before a crossing or terminal zero,
\[
 s v_b=s v_l+\sum_{j=l}^{b-1}\eta|\alpha_j|G_j .
\]
The last step requires $s G_b\cdot v_b\le0$. Nonnegativity and
$G_b\cdot G_j\ge G_{b,0}G_{j,0}$ give
$\sum_{j=l}^{b-1}\eta|\alpha_j|G_{j,0}\le B\|v_l\|$.
Hence $\|v_i\|\le(1+B^2)\|v_l\|$ throughout the run.
The run starts at zero time or just after a crossing.
Together these estimates give $\|v_i\|^2\le C L_i$ with a data
constant, allowing also consecutive zero coefficients. The bound
on $|\alpha_i|$ then gives $L_{i+1}\le(1+C B^4\eta^2)L_i$.
This bounds the product on the terminal-zero subspace. For any
initial vector $z$, subtract $e(e^\top Mz)/m$ before applying
$M$. The adjusted vector has terminal readout zero and the same
initial hidden vector. This proves (6).

Choose $\eta$ sufficiently small from the data so that
$C_B'\eta^2<\log(1+\eta d_*)/2$. On the full space use the
maximum norm over the single-unit Euclidean norms. Consider
a block diagonal product of length $n$ on $J$, with identity on
the remaining units. Let $\mathcal C$ be the closed union of the
positive and negative cones consisting of vectors with all
coordinates of one sign and norm at most $C_B$ times the
absolute readout. For every $M$, $M e\in\mathcal C$.
Choose $\delta_1>0$ so small that
$(1-\delta_1)/C_B-C_B\delta_1\ge1/(2C_B)$.
Use the following cone in the full difference space on its unit
sphere. Each $J$ component is within $\delta_1$ of $\mathcal C$
and each other component has norm at most $\delta_1$.

At least one $J$ component $z$ then has norm one. Approximate it
by a vector in $\mathcal C$ and apply (5) and positivity. It
satisfies $|e^\top Mz|\ge m/(2C_B)$. Every output component
in $J$ is within $C_B'\exp(C_B'\eta^2 n)$ of $\mathcal C$
by (6), since the rank-one term belongs to that cone with
either sign. Thus for a sufficiently large **fixed** block size
$n_*$ the norm expands by a factor greater than three, and after
normalization all defining distances are less than $\delta_1/2$.
These bounds have uniform slack. They persist with expansion by
at least two under sufficiently small operator perturbations of
the product, by the distance inequality or compactness. This
argument does not prescribe which unit carries the maximum norm
at later block times.

## 6. Volume and sparse pulses

For $j\in J$ one has $|a_j|+W_j\to0$ on the **whole** tail.
If the unit reverses infinitely often, apply the last excursion
argument in [§4 of the quiet-stretch proof](QUIET-STRETCH-EXCLUSION.md#4-the-bounded-reversing-unit).
It only uses (1), $P\to0$ and a bounded norm. Explicitly, at
the exit from a negative sign run, $W_j$ and $|a_j|$ are $O(P)$
by the readout increment, and the next $W_j$ tends to zero too.
Between these designated times the maximum rises on the negative
runs and falls on the positive ones, with change of magnitude
at least $c\eta |a_j|$. If the sign is eventually negative,
$W_j$ increases from a positive value and the readout increment
is eventually bounded above by a negative constant, impossible.
If eventually positive, $W_j$ decreases to zero since a positive
limit would give the same contradiction. Equation (1) then
forces $|a_j|\to0$.

On a fixed quiet mask the derivative between two localized states
is uniformly close to the block diagonal matrix of §5, by
[the Hessian formula](QUIET-STRETCH-EXCLUSION.md#6-expansion-on-each-prescribed-quiet-word).
For clarity, bound all bounded units' norms and take their $J$
readouts and active wrong gates sufficiently small, with all other
bounded wrong gates off. Bound the separator coordinates of $U$
below by a sufficiently large constant, retaining the linear
gate and readout bounds and norm cone of §1. For the fixed mask
these constraints persist on the joining segment. The correct
derivative terms are $O((1+S)e^{-S/(16L)})$ with a constant from
the bounded offset. On each wrong input only $J$ can be active,
the logit gradients from all its units tend uniformly to zero,
and the residual tends to half the weight. Thus the mixed Hessians
give precisely the $H(G)$ blocks in the designated difference
coordinates, with arbitrarily small errors. This also gives a
uniform one-step lower Lipschitz bound of $1/2$ in the full
Euclidean norm on the localized quiet mask for sufficiently small
step and error.

Take the errors small enough to apply §5 on successive blocks of
$n_*$ steps. The number of factors is fixed and the unperturbed
one-step norms are bounded, so this follows by telescoping products.
For a fixed word on a retained middle, slice by all coordinates
except the readout of one specified member of $J$. Initial
differences lie in the cone. The maximum norm of the differences
grows by at least two per block, and the largest coordinate block
at the block endpoints belongs to $J$, whose parameters are bounded.
Consequently each slice has diameter $O(2^{-\lfloor n/n_*\rfloor})$
for a middle of length $n$ (use only complete blocks). Fubini
and §4 give a volume bound polynomial in $n$ and the starting
radius times this exponential.

Finally apply [the pulse pullback estimate, §§7–8](QUIET-STRETCH-EXCLUSION.md#7-pullback-across-pulses).
Its analytic lemma holds for every fixed width. Use the same
countable localizations, including fixed choices of $U,J$, tail
signs of $U$, bounded norm constants, the threshold in (4) and
the required boundary length constant. The quiet inverse bound
applies even **outside** the retained middle by the whole-tail
smallness proved above. In the logarithmic partition there is
a quiet interval $[K,T)$ with $T/K\ge\exp(c\sqrt l)$ between
$2^{l/2}$ and $2^l$. Discarding $O(l^2)$ steps at either end
leaves the same ratio lower bound with a smaller $c$ and a
middle of length comparable to $T$. Use a deterministic discard
length at the fixed localization. Pulling the middle estimate
back to the tail start loses at most a factor $l^{-C}$ in the
negative exponent and an additive $O((K+l^2)l^2)$ in log volume,
including the earlier word count. The negative term of order
$T l^{-C}$ dominates, also after summing over the partition
intervals. This proves that $J\ne\varnothing$ has zero volume.
Finite-time absolute continuity and the countable union complete
the exclusion.

## 7. Strict verdict

Undo the sign orientation. If there is an unbounded negative unit
the [tilted probe theorem](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md)
forces the probe to minus infinity under the stated hypotheses.
Otherwise all unbounded units eventually have zero probe output.
Every bounded live unit eventually sees only positive examples,
so its readout is nondecreasing and of fixed eventual strict sign.
Both its positive readout and probe gate increase when its sign is
positive. When negative, its magnitude and positive gate part
decrease. In either case its probe contribution is eventually
nondecreasing and bounded. Frozen offsets are constant. Thus the
total is eventually nondecreasing with a finite limit, which gives
the asserted strict verdict even at limit zero.

Combining this result with the same tilted theorem for both signs,
the strict probe decision is almost surely eventually constant on
the event that **some unit is unbounded and every unbounded unit
has eventual strict sign**, without assumptions on bounded units.
For the full question this leaves the entirely bounded case and
the case with at least one unbounded infinitely reversing unit.
There is no claim of a computable stopping time on the whole
event.

## Reproduction and review

Run `python -B verify_o8_quiet_stretches.py`. The finite replay
covers both grid orientations through length 64, isolated activations
and recovery estimates, varying-mask products and a change of the
dominant component. The controlled residuals illustrate inequalities
and do not assert actual logistic trajectories. Separate AI contexts
checked the proof including the sparse-pulse inverse-volume argument.
The analytic and asymptotic portions are classical proofs.
