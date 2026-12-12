# O8 — charging the height of exclusive mistakes

Assume the [two reversing survivors and data](HIGH-CANCELLATION.md)
of the high cancellation result. Use $j$ for the row of
larger readout magnitude and $l$ for the other. Put
$Z_-=\min_i Z_i$ over the two row maxima and
$W_j=\max_{y_i a_j<0} z_{ji}$. Write
$\mathcal E=\sum_i\omega_i[-m_i]_+$ and
\[
   z^-=\max\big(\{z_{li}:m_i<0\}\cup\{0\}\big),\qquad
   \mathcal X=\{A\ge M_0,\ Z_->K A,\ W_j>\gamma|a_j|,
                  \ V<\rho,\ 0<\mathcal E\le\xi A^2\}.
\]
As before $A=\|a\|$, $N$ is the joint norm, $S$ the sum
of squared increments in one step, $R$ the residual on
the active union and $V=\sum a_i^2R_i/(A^2R)$ over the
two rows. On $\mathcal X$ all negative margins occur
on inputs active solely in $l$.

**Theorem.** For every fixed $K\ge1$, $0<\rho<\omega_*/4$
and $\xi>0$, with the same grid constant $\gamma$, there
are $M_0,C$ and a sufficiently small upper step bound
such that on every finite horizon at such a fixed step
\[
     \max_{k\le n}N_k^2+\sum_{k<n}S_k
          \le C_{\rm init}+C\eta^2\sum_{k<n}
              A_k R_k\min(A_k,z^-_k)\mathbf1_{\mathcal X_k}.
                                                               \tag{1}
\]
Thus the cost of a negative event with small exclusive
activation is reduced in proportion to its height.
No lower bound on $|a_l|/A$ is assumed. The reduction
can matter even on an infinite set of negative pre-steps.
A finite right-hand cost implies convergence to a finite
balanced zero-readout endpoint by the same square-sum
argument. The estimate does not give summability on
every trajectory.

## 1. The new clock

We prove the two inputs used on intervals with **neither
covered nor shallow pre-steps** in
[the high cancellation argument](HIGH-CANCELLATION.md#1-the-clock-away-from-two-exceptional-cases).
Thus $Z_->K A$ and $W_j>\gamma |a_j|$ at those pre-steps.
Use fixed bounds $cM\le A\le DM$, $0<c<1<D$, including
the two endpoint states. Define
\[
    r=a/M,\quad w_i=(u_i-u_{i,0})/M,\quad
    b_{hi}=z_{hi}/M,\quad E=\mathcal E/M^2.
\]
We first omit the scale cutoff on $\mathcal X$ and write
$\mathcal X^0$ for the result. A special step satisfies
\[
       V<\rho,\quad 0<E\le\xi\|r\|^2,\quad z^-\le A .
\]
On a special step every input active in $j$ has strictly
positive margin, since a nonpositive one would give
$V\ge\omega_*/4$. Hence the two signs are opposite
by the wrong gate of $j$, and every negative input
is exclusive to $l$.

At each pre-step partition the active union into a
retained set $T$ and separate sets $D_h$ of inputs
exclusive to row $h$. Use these rules.

* At $E=0$ retain shared inputs and separate all exclusive ones.
* At a special step separate the inputs exclusive to $l$,
  retaining all other active inputs.
* At every other step retain the whole active union.

The step of the clock is $\eta p$ where
\[
       p=\sum_{i\in T}\beta_i+
                         \sum_h|r_h|\sum_{i\in D_h}\beta_i .
\]
Let $\tau_{s,t}=\sum_{k=s}^{t-1}\eta p_k$.
We still have $0<p\le\max(1,D)$, $\|\Delta w\|\le C\eta p$
and $\sum_h\|\Delta u_h\|^2\le C\eta^2 M^2 p$.
Unlike the [earlier exclusive clock](EXCLUSIVE-INPUT-CLOCK.md),
a separate input can now have a negative margin.

Take a sequence of such intervals with $\eta\to0$,
$M\to\infty$, $\tau_{0,n}\le2$, $E_0\to0$ and
\[
    q=\sum\|\Delta r\|^2\to0,\qquad
    U=\sum\eta R\min(1,z^-/A)\mathbf1_{\mathcal X^0}\to0 .    \tag{2}
\]
The special steps satisfy
\[
        \sum_{\rm special}\eta R z^-/M\le D U,\qquad
        \sum_{\rm special}\eta E\le C U                       \tag{3}
\]
because $E\le D z^-/M$ and $R\ge\omega_*/2$ there.
The first estimate uses **height** rather than the
product with the small readout. It will control a
comparison using the readout at a different time.

## 2. Small-hinge times and total negative work

Choose $\epsilon\downarrow0$ slowly with
$E_0\le\epsilon$ and $U/\epsilon\to0$. Consider the
maximal runs of pre-steps with $E>\epsilon$. Their
total ordinary duration (step count times $\eta$)
is bounded. On nonspecial steps of these runs $p=R$
and $R\ge\omega_*/2$. The special steps in these runs
have total duration $o(1)$ by (3). Prepend the preceding
step to each run, so each starts at $E\le\epsilon$.
The resulting intervals are disjoint, and their total
ordinary duration remains bounded.

Their maximum ordinary duration tends to zero. Otherwise
take a subsequence of such intervals of positive
limiting duration. By [ordinary-time compactness](RESIDUAL-CLOCK-FIRST-PASSAGE.md#2-a-bounded-window-in-ordinary-step-time)
the integrated hinge tends to zero, the limiting
normalized hidden paths are constant and the readouts
converge uniformly along a subsequence. Within the run
the time with $V<\rho$ is negligible. Indeed special
steps there have negligible duration. For $z^->A$,
$0<E\le\xi\|r\|^2$, $V<\rho$, the full residual is
charged in (2). The remaining possibility $E>\xi c^2$
is negligible by the integrated hinge bound. With
$v=(0,-1,1)$ we have
\[
             \sum_h r_h v\cdot\Delta w_h
                       \ge\eta R\,\|r\|^2 V .
\]
After summation the right side has a positive lower
limit. The left tends to zero by uniform convergence
of the readouts and weak convergence of bounded hidden
velocities to zero. This proves the assertion.

There is in fact a bound on **all** negative work:
\[
                             \sum_{k<n}\eta E_k=o(1).         \tag{4}
\]
On each enlarged run of ordinary duration $d$,
[the two-time inequality (6)](RESIDUAL-CLOCK-FIRST-PASSAGE.md#1-a-two-time-inequality)
bounds its hinge integral by
$d(\epsilon+1/(eM^2))+C d^2+q_{\rm run}/2$.
The sum of these bounds tends to zero by disjointness,
bounded total duration and vanishing maximum duration.
Special steps outside the runs use (3). All other
positive-hinge pre-steps outside have ordinary duration
bounded in sum since $p=R\ge\omega_*/2$ there, and
$E\le\epsilon$. This proves (4).

Every state can use its last pre-step with $E\le\epsilon$
at or before it as an anchor, allowing state zero when
needed. For the terminal state use the last such pre-step.
The ordinary distances to these anchors, and the ordinary
distances between consecutive anchors, are uniformly
$o(1)$. The same is true in the new clock since $p$
is bounded above. Normalized readouts change by $o(1)$
over each such gap by the same ordinary two-time estimate.
In particular **no actual zero of the hinge is needed**.

## 3. Comparison at the anchors

At each pre-step anchor the signs are opposite. With
equal signs the dominant wrong gate gives
$E>\omega_*\gamma c^2/2$. The opposite-sign quadrants
in $\|r\|\ge c$ are separated, so one orientation
$\sigma$ applies at all anchors, and
$\sigma_h r_h\ge-o(1)$ everywhere. At every pre-step
where an input is separate the actual signs are
opposite, by §1 or by zero hinge and the dominant
wrong gate. Hence those signs agree with $\sigma$
exactly, including on special steps.

For an anchor $s$ and any $t\ge s$ put
\[
  J_{s,t}=\sum_{k=s}^{t-1}\eta\sum_{i\in T_k}
       \beta_{i,k} y_i\, r_s\cdot(b_{i,k}-b_{i,s}),
\]
where $b_i$ denotes the two gate heights in normalized
units. We have
\[
 r_s\cdot(r_t-r_s)
   \ge J_{s,t}-(\epsilon/\omega_*)\tau_{s,t}-D^2 U,
       \qquad |J_{s,t}|\le C\tau_{s,t}^2 .                    \tag{5}
\]
For a retained input use
$y_i r_s\cdot b_{i,s}\ge-\epsilon/\omega_*$.
For a correct separate input the signed projection at
time $k$ using $r_s$ is nonnegative by orientation.
The negative separate inputs have total adverse
contribution at most $D\sum_{\rm special}\eta R z^-/M$,
as required by (3). Gate changes are Lipschitz in
the new time.

Thus for arbitrary pairs of states, moving the start
to its anchor gives
\[
 \|r_t\|^2-\|r_s\|^2\ge
               \|r_t-r_s\|^2-C\tau_{s,t}^2-o(1) .             \tag{6}
\]
In fact (4) and the exact squared-radius update already
give the uniform $-o(1)$ lower bound on radial changes:
$\sum_i\beta_i m_i\ge-M^2 E$ on every step. The extra
information in (6) controls the direction as well.

## 4. Strict gain on the modified clock

Assume (2) and $1\le\tau_{0,n}\le2$. There is a strictly
positive lower limit on the change of $\|r\|^2$.
Otherwise pass to a sequence with change tending to
zero. The uniform no-loss bound makes the radius
asymptotically constant, so (6) yields uniform convergence
along a subsequence to Lipschitz paths in the new
time, as in the [earlier gain proof](EXCLUSIVE-INPUT-CLOCK.md#4-the-strict-gain).
Use limits of the durations and take the fixed orientation
along a further subsequence.

Since total negative work is $o(1)$ by (4), the squared
readout telescope now gives
\[
       \sum_k\eta\sum_{i}\beta_{i,k}[m_{i,k}/M^2]_+=o(1).
\]
In particular the sum of $\eta |r_h|\beta_i b_{hi}$
over **all** separate inputs tends to zero. For the
correct ones use this display and exclusivity, and
for the wrong ones use (3). This replaces the earlier
summation through exact zeros.

Use weak limits $\lambda_i,\lambda_{hi},\nu_{hi}$ of
the retained, row-masked retained and separate densities
$\beta_i\mathbf1_{i\in T}/p$,
$\beta_i\mathbf1_{i\in T,\ z_{hi}>0}/p$ and
$|r_h|\beta_i\mathbf1_{i\in D_h}/p$ as in
[the separate-input argument](EXCLUSIVE-INPUT-CLOCK.md#41-where-the-separate-inputs-can-move).
They are bounded by one. Separate velocities now have
directions $\sigma_h y_i x_i$ rather than just $x_i$.
The preceding vanishing sum still confines each $\nu_{hi}$
to the zero set of the translated gate. It follows
that
\[
 \dot w_h=r_h\sum_i\lambda_{hi}y_i x_i+
                 \sum_i\nu_{hi}\sigma_h y_i x_i,\qquad
 \sum_i\lambda_i y_i r\cdot\dot B_i=\sum_h\|\dot w_h\|^2 .
\]
Here $B_i$ denotes the limiting gate changes. Indeed
$x_i\cdot\dot w_h=0$ almost everywhere on the zero
set, so either sign in the separate term gives the
same orthogonality. Passing (5) to the limit from
nearby anchors gives
\[
 0\ge r(s)\cdot(r(t)-r(s))
       \ge\int_s^t\sum_i\lambda_i(u)y_i\,
                          r(s)\cdot(B_i(u)-B_i(s))\,du .
\]
At common Lebesgue points and differentiability times,
divide by $(t-s)^2/2$ and let $t$ decrease to $s$.
This forces all hidden velocities to vanish almost
everywhere.

The signed separator projection contradicts this. At a
special step, the strong row contributes at least
$\eta(c/\sqrt2)R_j$, and the weak row contributes at
least its separate clock mass, by exact orientation.
At zero hinge the projection is at least
$\min(1,c)\eta p$. On other steps it is at least
$\eta(c V-o(1))R$ as in the earlier proof.
Of these other steps those with $V<\rho$ have negligible
clock duration, either by (4) when $E>\xi c^2$ or by
the full charge when $z^->A$ and $E\le\xi\|r\|^2$.
This proves strict gain.

## 5. Restarting and summing the estimate

For precision choose proposed small-hinge thresholds
$e_*\downarrow0$ and require $E_{\rm start}\le e_*$,
$q+U\le e_*^2$ on the tested segment. Take **the same**
$\epsilon=e_*$ in §2. Its proof only needs $U/\epsilon$
tending to zero. Therefore there is a fixed small
$e_*>0$ and uniform upper step and lower scale bounds
so that every segment of clock duration between one
and two gains at least a fixed positive amount of
normalized squared radius, and has an anchor with
$E\le e_*$ in every clock subinterval of length $1/3$.
Otherwise a violating sequence with $e_*\to0$ would
contradict §§2–4. The same $e_*$ can be used at each
restart. Before the first such small hinge the ordinary
duration is bounded by the squared-radius telescope
since $1/(eM^2)$ is sufficiently small.

It follows by restarting between clock times one and
$3/2$ whenever at least two units of duration remain
that the total clock duration of any sufficiently
cheap stretch in §1 is bounded. Thus its squared hidden
cost is $O(\eta M^2)$. If the stretch starts late on
a sequence with vanishing relative budget, it loses
at most $o(M^2)$ in squared radius. To justify the
initial anchor without assuming anything about earlier
masks, use the [ordinary late-window estimate](DOMINANT-ACTIVATION.md#31-uncovered-intervals-and-late-states).
If the stretch has ordinary duration tending to zero,
apply that estimate at its terminal state. Otherwise
pass to a positive lower duration and use it at an
interior state at fixed positive ordinary distance
at most one from the start. The initial part through
that state has vanishing normalized oscillation and
hinge integral. Select a pre-step within this part
with $E=o(1)$, then use §2 with $\epsilon\to0$.
The remaining bounded clock duration is covered by
boundedly many pieces with restarts at the same
vanishing threshold, since the entire relative budget
tends to zero. This proves the no-loss assertion.

These are exactly the two replacements needed in
[the band estimate](HIGH-CANCELLATION.md#2-finite-cost-on-a-cheap-band)
and [the descent and excursion count](HIGH-CANCELLATION.md#3-finding-a-covered-return-despite-shallow-states).
Use $Q=\|\Delta a\|^2+\eta A R\min(A,z^-)\mathbf1_{\mathcal X^0}$.
On $[cM,DM]$ its sum divided by $M^2$ controls $q+U$
up to fixed constants. The other cases of those
arguments use just the squared readout jump part.
The threshold correction below $M_0$ is no larger than
before. This proves (1).

## 6. Checks

Independent AI review checked the duration bounds, sign
anchors and the choice of a common restart threshold.
The [local replay](verify_o8_height_clock.py), run with
`python -B verify_o8_height_clock.py`, checks 300
rational comparisons with both signs among the separate
inputs, and 2,048 configurations of large-hinge runs.
Weights are prescribed for the local identities. The
script does not verify the logistic compactness or the
infinite-time conclusion numerically.
