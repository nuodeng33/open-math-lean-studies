# O8 — from an initial cap to a width-two probability limit

Use the original positive-diversity simultaneous update and strict
probe decision $V_n=\mathbf1_{\{f_n(X)>0\}}$, at width two.
Fix $D>0$. Write
\[
 A^2=a_1^2+a_2^2,\qquad Z=\max_{i,j}[u_j\cdot x_i]_+,\qquad
                 \mathcal B_D=\{A_0\le D,\ Z_0\le D\}.
\]
Only a cap **at initialization** appears in this event. The
hidden norms can be arbitrarily large, and no future bound,
sign, activation overlap or convergence is assumed.

**Theorem.** At lengths and diversities
\[
 L=4,\quad 0<\varepsilon<28/55,\qquad
 L=5,\quad 0<\varepsilon<110/239,\qquad
 L=6,\quad 0<\varepsilon<16/37,
\]
for every sufficiently small fixed positive step depending on
$D,L,\varepsilon$, $V_n$ is almost surely eventually constant
on $\mathcal B_D$ for any absolutely continuous law. Thus
$\Pr(\mathcal B_D,V_n=1)$ has an ordinary limit. This proves
existence on any fixed compactly supported absolutely continuous
initial law in this step regime. Section 3 gives a formula
using finite stopping events. A bounded survivor next to
a positive unbounded one cannot give a positive limiting
verdict.

For the original Gaussian law with scale $\sigma>0$, put
$q_\eta(n)=\Pr(V_n=1)$, leaving $L,\varepsilon,\sigma$ fixed.
In these ranges the theorem implies
\[
 \lim_{\eta\downarrow0}
     \left(\limsup_{n\to\infty}q_\eta(n)
                          -\liminf_{n\to\infty}q_\eta(n)\right)=0.       \tag{1}
\]
This controls the oscillation of **ordinary iterates** in a
small-step limit. We do not interchange the time and step
limits or infer existence at a single fixed step on the
unrestricted Gaussian support.

## 1. A forced escape alternative at any positive diversity

For now take any $L\ge4$ and $0<\varepsilon\le1$.
Discard the null sets of finite-time ties and readout zeros.
Work on trajectories where both units stay live. We claim
that for sufficiently small steps, depending on $D$ and the
data, a path starting in $\mathcal B_D$ has one of two outcomes.

* Its readout norm and rectified gate maximum stay below
  fixed bounds determined by $D$ and the data.
* The readout norm tends to infinity and there is an unbounded
  unit with eventually fixed readout sign.

### A large readout record

We first make explicit the use of
[the two-reverser proof, §§1–5](TWO-REVERSERS-LARGE-READOUTS.md).
Given $K_0\ge1$, take the step sufficiently small and the
threshold $M_*$ sufficiently large there. A state of two live
units satisfying
\[
      A\ge M_*,\qquad Z\le K_0 A,\qquad A>A_{\rm prev}           \tag{2}
\]
forces the second outcome if both stay live. In detail, use
scale $M=A$. Since $Z_{\rm prev}\le(K_0+B^2\eta)M$ with
$B=2L+1$, the previous strict increase gives
$E_M({\rm prev})\le1/(eM^2)+K^2\eta$ by the radial bound (13)
there, which uses only the gate upper bound. Here $E_M$ is
the weighted mean negative part of the margins divided by
$M^2$, and $K$ is the fixed larger scale constant chosen there.
The one-step change is $O_K(\eta)$, so by the threshold choices
the initial hinge condition (20) there holds.

The estimates through (19) in that proof impose no reversal
assumption on **finite** segments. The nontermination alternative
of an infinite admissible segment can be excluded here even
without a reversal hypothesis. Indeed its $A,Z$ stay bounded
at that fixed scale. All residuals are bounded below by a
positive number. The completed-piece count in §4 leaves a last
infinite piece with one magnitude at least $M/4$. That unit
remains live at every step. This contradicts (8) there, since
$\sum\eta R_j$ then diverges. Thus each scale ends in finitely
many steps. The imbalance and projection bounds of §5 there
exclude both a downward stop and excessive gate growth without
assuming reversals. The hinge condition renews at each doubling.
Inductively $A$ doubles infinitely often and stays at least
three quarters of the current scale until each doubling,
so $A\to\infty$. Both units cannot reverse infinitely often
by part 1 of that theorem, in view of (2). If every unbounded
unit still reversed infinitely often, the only alternative
would be one unbounded reverser beside one bounded eventual-sign
unit. This is excluded by
[the square-summable perturbation result](SQUARE-SUMMABLE-RESIDUAL-ERRORS.md#2-removing-bounded-companions).
Take the step small enough for this result as well. This
proves the record claim.

### Control before the first exit

Let $C_0\ge1$ be the projection constant in
[(6) of the large-readout proof](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates).
Fix $K_0=8C_0$. Choose $H\ge M_*$ for (2), strictly larger
than $2(D+1)$. Stop at the first $n$ with
\[
                  A_n\ge H\quad\text{or}\quad Z_n\ge K_0 H .
\]
If it never occurs we have the first outcome. On a finite
stopped path including the endpoint we have $A\le2H$ and
$Z\le2K_0 H$ for small steps, by the increment bounds
$|\Delta A|\le\sqrt2\eta Z$, $|\Delta Z|\le B^2\eta A$.

On all prefixes of this path we claim, writing
$I_j=\|u_j\|^2-a_j^2$,
\[
                I_{j,l}-I_{j,0}\le C_H\eta\qquad(0\le l\le n). \tag{3}
\]
The constant can depend on the data and the fixed rectangle
but not on inactive depths, time or small step. Indeed on this
rectangle the finite [joint block estimate](MULTI-LIVE-BOUNDED-CONVERGENCE.md#2-a-common-direction-for-the-coupled-network-on-a-short-block)
applies by the Lipschitz and projection argument of the
[activation-cap proof](VANISHING-ACTIVATION-ROWS.md).
The rectangle is convex in the parameters and all pre-step
masks are nonempty. For a fixed integer $T$, the improvement
over loss $\log 2$ gains at least
$k_H\eta T M_l^2$ over any complete block starting at $l$,
where $M_l^2$ is the sum of squared readouts and squared
readout gradients there. Within each block $M\le2M_l$.
The improvement is bounded above by $\log 2$ and below
by a constant on the rectangle. Summing on consecutive
disjoint full blocks from time zero bounds the total
$\sum\eta A_i^2$ by a fixed constant, adding at most
$4\eta H^2 T$ for any final incomplete block.
Since $\Delta I_j\le B^2\eta^2 a_j^2$, this proves (3).

Now take $C_H\eta\le1$. The increase in squared hidden norm
of each unit anywhere before or at the stop is at most
$4H^2+1$. Applying the projection estimate from time zero,
\[
                 Z_n\le C_0(D+\sqrt{4H^2+1})<K_0 H .
\]
Thus a stop is necessarily a strict readout record with
$A_n\ge H>A_0$ and $Z_n<K_0 A_n$. Apply (2).
All choices were made in order, first $K_0$, then $H$,
then the step bounds for the chosen rectangle. In particular,
the compactness threshold for that rectangle is not being
used at later unbounded scales.

## 2. An initial-cap limit

Now take the three low-diversity ranges at the start. Let
$\tau$ be the first time with at most one live unit. On
$\tau<\infty$ use the
[one-unit decision theorem](POSITIVE-DIVERSITY-FINITE-DECISION.md).
It applies after a finite death by absolute continuity of the
projected finite-time law, summing over reset times. The
survivor either dies or is unbounded and passes a permanent
sign test. The negative survivor sends the probe to minus
infinity, a positive one eventually contributes zero.
Frozen contributions are constant.

On $\tau=\infty$ and the first outcome of §1, take the step
also sufficiently small for
[the uniform two-survivor proof](UNIFORM-TWO-BOUNDED-ROWS.md)
at the fixed cap $K_0 H$. It gives eventual verdict zero
up to a null set because at width two there is no frozen
offset. On the second outcome the unbounded eventual-sign
unit rules out another unbounded infinitely reversing one by
[the one-partner theorem](FORCED-REVERSAL-BUDGET.md).
The [bounded companion proof](INTERACTING-BOUNDED-SURVIVORS.md#7-strict-verdict)
and [tilted comparison](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md)
give an eventual strict verdict. Only a finite list of step
bounds at fixed constants has been combined. Bounded convergence
of the indicators proves the asserted probability limit.

The same proof applies on an event of **ever entering** the
rectangle $\mathcal B_D$ with two live units. Use the first
entry time instead of initialization and project the law after
the finite reset. In a larger network a frozen offset can be
kept in §2, provided only two units remain at the entry, by
the strict verdict results already used. The formula in §3
below is specifically for original width two.

## 3. Probability by finite stopping events

Let $S$ be the first time every unit is either dead or has
passed its [permanent activity test](FINITE-ACTIVITY-TESTS.md).
On this finite stopping event put $W=1$ precisely if no
negative test passed and the total frozen probe is strictly
positive. Then
\[
    \lim_n\Pr(\mathcal B_D,V_n=1)
       =\sum_{t\ge0}\Pr(\mathcal B_D,S=t,W=1).                \tag{4}
\]
Indeed, on $\tau<\infty$ the stopping rule eventually fires
almost surely by the one-unit theorem (or both units freeze).
On $\tau=\infty$ the bounded case gives verdict zero as above.
In the unbounded case the
[leftmost positive residual theorem](LEFTMOST-POSITIVE-RESIDUAL.md#3-excluding-the-extra-positive-contribution)
gives verdict zero even for one bounded survivor. The stopping
rule is correct whenever it fires. Its positive decisions
already require a frozen contribution. This proves (4) by
disjointness of the first stopping events.

In particular a width-two positive limiting decision on this
domain almost surely requires at least one death. This is a
nonnegative series of finite-time probabilities and supplies
lower approximations. No effective bound on its unexamined
tail or almost-sure stopping of $S$ on the zero-decision
event has been proved. The theorem does not yield a two-sided
terminating computation for the unrestricted Gaussian law.

## 4. A Gaussian oscillation bound

For the independent Gaussian parameters and $B=2L+1$,
$\mathcal B_D^c$ implies that the eight-dimensional parameter
norm exceeds $D/B$. Indeed $A$ is at most that norm and
$Z$ is at most $B$ times it. At the fixed steps of the theorem
the sequence restricted to $\mathcal B_D$ converges. Hence
\[
  0\le\limsup_n q_\eta(n)-\liminf_n q_\eta(n)
   \le \Pr(\mathcal B_D^c)
   \le e^{-x}(1+x+x^2/2+x^3/6),
           \qquad x=\frac{D^2}{2B^2\sigma^2}.                 \tag{5}
\]
The last bound follows by integrating the $\chi^2_8$ density
or by four successive exponential waiting times after dividing
by two. The same estimate bounds the probability of a probe
indicator that fails to stabilize. One may take any fixed $D$
before decreasing the step. Letting $D$ grow after the upper
limit in the step gives (1). These quantifiers allow no passage
to an unbounded cap at a fixed step.

In fact write $P_S=\sum_t\Pr(S=t,W=1)$ without an initial
restriction. Whenever the uniform results apply at $D$,
\[
  P_S\le\liminf_n q_\eta(n)\le\limsup_n q_\eta(n)
              \le P_S+\Pr(\mathcal B_D^c,S=\infty).
\]
The sequence on the stopping event converges by the permanent
test, and on $\mathcal B_D$ outside the stopping event its
limit is zero. The same conclusion holds with the last
probability restricted further to no entry into the rectangle
while both units are live. One death already gives almost
sure stopping, and the first finite entry is covered by §2.

A sharper elementary numerical upper bound for the unrestricted
initial tail uses the five vertices of the training hull,
\[
 V=\{(1,0,1),(1,L,1),(1,L,L-1),(1,L-1,L),(1,0,L)\}.
\]
The maximum linear preactivation is attained at a vertex.
With $p=\exp(-D^2/(2\sigma^2))$ and standard Gaussian upper
tail $\overline\Phi$, independence of readouts and hidden
weights and the union bound give
\[
  \Pr(\mathcal B_D^c)\le
   p+(1-p)\min\left(1,2\sum_{x\in V}
                \overline\Phi(D/(\sigma\|x\|))\right).
\]
Here $p$ is the exact two-dimensional readout tail. One can
take the smaller of this bound and (5).

## 5. Verification scope

Independent AI review checked the finite-rectangle estimate,
escape argument and Gaussian quantifiers. The separate residual
proof removes the bounded-companion contribution. Run
`python -B verify_o8_initial_cap.py` for the slope comparisons,
companion geometry, exit constants and Gaussian tail checks.
The 89,426 input inequalities use lengths four through 64.
These computations do not verify the infinite-time assertions
or give an explicit sufficient step.
