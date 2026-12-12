# O8 — the mixed ray at length six and diversity 6/7

**Theorem.** In the width-one, sufficiently small fixed-step regime
at $L=6,\ \varepsilon=6/7$, the basin of infinitely reversing
trajectories converging to the ray $(32,-2,-5)$ has measure zero
under every absolutely continuous initialization.

Use the [endpoint](REVERSAL-ENDPOINTS.md) and
[alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md) theorems.
In particular $Q_\infty=1+q$, $1/(256L^2)<q<1$, $\kappa=1-q$.
Only trajectories with strict alternation on a tail and no finite
gate ties or readout zeros need be considered. Put $s=1/504$ and
$h=\eta s$. The half-weights are $6s$ off the top row and $12s$
on it. Use $P=(1,1,6)$ and $Z=(1,6,4)$, with signed gates
$U=P\cdot u$ and $V=-Z\cdot u$. The sign of $V$ is deliberately
reversed. These are the only two training ties at the proposed
limit. The following table gives the limiting gradient in units
of $s$, its projections on $P,-Z$ and its squared norm in those
units. The actual positive input $P$ is active when $U>0$ and
the actual negative input $Z$ when $V<0$.

| State | Signs of $(U,V)$ | Gradient $g$ | $P\cdot g$ | $-Z\cdot g$ | $\|g\|^2$ |
|---|---|---|---:|---:|---:|
| A | $-,-$ | $(12,-288,192)$ | 876 | 948 | 119952 |
| B | $-,+$ | $(18,-252,216)$ | 1062 | 630 | 110484 |
| C | $+,-$ | $(24,-276,264)$ | 1332 | 576 | 146448 |
| D | $+,+$ | $(30,-240,288)$ | 1518 | 258 | 141444 |

Indeed $g=(72+12{\bf1}_{U>0})P-(54+6{\bf1}_{V<0})Z$,
and the zero-logit readout gradient is $H=s g\cdot u$.
At a step of readout $a$ the gate increments are $ha$ times
the indicated projections plus $O(a^2)$. Both gates therefore
increase on a positive step and decrease on a negative one.
Use consecutive readouts $p,-n,p_+,-n_+,\ldots$ with positive
magnitudes. Call the states of $p,-n$ a start and a middle.
Write $r=n/p,\ t=p_+/n$. We use the following facts:
\[
 \begin{split}
 r &= q_i-\eta H(u_i)/p,\qquad
 t=q_{i+1}+\eta H(u_{i+1})/n,\\
 R_j(1-q_{j+1}+R_{j+1})&=q_j+\delta_j,\qquad
 \delta_j=\eta(H(u_{j+1})-H(u_j))/a_j .
 \end{split}                                                   \tag{1}
\]
Here $q_j=Q_j-1\to q$ and $R_j=|a_{j+1}/a_j|$.
As in the [mixed triple proof](MIXED-FOUR-ELEVENTHS.md),
$|\delta_j|\le\eta^2(2L+1)^2<10^{-8}$ assuming
$\eta\le1/(512(2L+1)^3)$, and the ratios are bounded above and
away from zero on the tail. When $\kappa\ge0.01$, the spread
estimate gives $\limsup |R_j-q|\le10^{-8}(1+2/\kappa)$.
Also the minimum norm in the table and
[the endpoint energy identity](ALTERNATION-AND-NULL-FAST-LIMITS.md)
give
\[
                       \kappa\ge55242 h^2 .                 \tag{2}
\]
All $o(1)$ errors below are taken along the fixed trajectory.
In comparisons a fixed positive gap, even when depending on $\eta$,
eventually dominates these errors.

## 1. Reducing the pair alphabet

A start D is impossible. Both its gates increase on the first step,
and $H>0$ gives $r<1-\kappa/2$ eventually, so they increase over the
pair, preserving the same conditions. This contradicts convergence
of both to zero. By the reversed argument a middle A is impossible:
$H<0$ gives $t<1-\kappa/2$, forcing strict decrease at every later
middle.

For $q\le0.82$, every late start C also gives two increasing gates
over the pair: the middle is C or D, and
$1332-1518r>0$, $576-576r>0$ by the spread estimate. This
preserves C or creates the impossible start D. For $q>0.82$ an
entry into C from a start A or B requires a middle C or D and
$r\le1062/1332+o(1)$. If $\kappa\ge0.01$ this conflicts with
the spread estimate. Otherwise (1) implies $\eta H(u_i)>0.18p$
at the entering pair. The pair changes $\eta H$ by at most
$\eta^2(2L+1)^2(p+n)$ by Lipschitz continuity. But at the new
start C, $V_+<0$ and $U_+\le (1062+o(1))hp$, since the former
start had $U<0$ and the second step decreases $U$. Thus
$\eta H(u_{i+2})\le(84\cdot1062+o(1))h^2p$, a contradiction.

If starts are eventually all C, the $P$ gate is permanently on.
Only the $Z$ gate can recur. Its two oriented slopes have the
same strict sign by the table, and $g_C,g_D$ are independent.
Apply the [single-tie argument](SINGLE-TIE-AND-PERSISTENT-RAY.md#2-one-recurring-gate-with-slopes-of-the-same-sign)
or its middle and near-critical versions, using the sufficiently
small step restrictions for those two slopes. Thus ignore this
null event. Late pairs can only be
\[
                     AB,\quad AC,\quad AD,\quad BB,\quad BD.
\]

## 2. Small ratios

For $q\le0.66$ all late ratios are at most $1.002q$ by (1) and
the spread bound $10^{-8}(1+2/0.34)<0.002/(256\cdot36)$.
The five-letter bound suffices since
$5(0.66)^4(1.002)^6<(0.998)^2$.
In detail choose rational $b<q<d<1$ with $d$ exceeding the
limiting upper ratio and $5d^6<b^2$. These exist by the strict
comparison. All mask extensions have limiting absolute determinant
$q+h^2\|g\|^2>q$. On a sufficiently small common bounded ball
they are injective with determinant magnitude at least $b$.
For a tail in this ball with ratio bound $d$, after $2k$ steps
the readout is $O(d^{2k})$ and so is the distance of the hidden
parameter to the limiting line by summing the future increments.
The three restricted coordinates give volume $O(d^{6k})$.
The inverse factor per word is at most $b^{-2k}$ and there are
at most $5^k$ words. The volume tends to zero. Use countably many
balls, thresholds and start times and finite-time absolute continuity.

## 3. A C middle cannot be reentered for $q>0.66$

An entry from a middle B to a middle C requires the intervening
start A because C has $V<0$. For this transition
$V_{\rm mid}\le(630+o(1))hn$. Thus $t\le q+34020h^2+o(1)<1.01$
by (1). The middle-to-middle change of $U$ divided by $hn$ is
$-1062+876t+o(1)<0$, contradicting the required increase from
a negative value. Entry from a middle D via A would require
$t\le258/948+o(1)$ by $V$. But $H>0$ in D forces $t\ge q-o(1)$.
Thus either C remains the middle forever or disappears. In the
former case the only pair is AC, whose two gradients are independent,
so [two-step nullity](PERIOD-TWO-EXCLUSION.md#4-null-basin-for-two-alternating-masks)
applies. Hence take only B and D middles.

## 4. A B middle cannot be followed by an A start

For $\kappa\ge0.01$ such a middle in fact cannot occur at all.
We have $t<0.991$, and the next start has $U$-slope at most
1062. Thus $U$ strictly decreases between middles from a negative
value. Since C middles are absent and A middles impossible, the
new middle is B and the decrease perpetuates.

Take $\kappa<0.01$. Consider any late B middle followed by an A
start. We have already seen that $t<1.01$ in this situation, so
the new middle is B, with strictly smaller $U$. Moreover
\[
 \frac{n_+}{n}=q+\delta_{i+1}-\kappa t+o(1)>0.97,\qquad
 0<V_{\rm new\ mid}\le (948+o(1))h p_+ .
\]
Equation (1) at this new middle gives
\[
 t_+\le q+(54\cdot948\cdot1.01/0.97)h^2+o(1)
                  < q+54000 h^2=:t_*<1,                  \tag{3}
\]
by (2). A B middle with $t\le t_*$ remains B at the next middle
because $U$ decreases strictly. We claim the ratio bound persists.
For a next start A use (3). For a next start B both intervening
steps have the same mask on their full segments. Hence
$\delta_{i+1},\delta_{i+2}=110484h^2+o(1)$, where the two
indices denote the current negative and next positive steps.
Eliminate the ratios in (1) to get
\[
 (t_+-t)n_+/n=
 t(\delta_{i+2}-\delta_{i+1})
 -\kappa(q+\delta_{i+1}-\kappa t-t^2)+o(1).
\]
The parenthesis is decreasing in positive $t$ and at $t_*$ it is
\[
 110484h^2-(1+q)54000h^2-(54000h^2)^2+o(1)>0
\]
for the stipulated step. This proves the claim. Consequently
$U$ would decrease forever at B middles, a contradiction.

## 5. Finishing the argument

A start B followed by a middle D has
$U_{\rm start}\ge-(1062+o(1))hp$ and $V_{\rm start}>0$, hence
$r\le q+72\cdot1062h^2+o(1)<1.01$. Its pair increment of $V$
in units of $hp$ is $630-258r+o(1)>0$. If the middle was B,
Section 4 also forces the next start B. Therefore any late B
start perpetuates. Then $Z$ stays off and $P$ alone can recur.
The two gradients $g_B,g_D$ are independent and their $U$ slopes
have the same strict sign. The same-sign single-tie proof again
applies. Otherwise late starts are all A. By Sections 3–4 the
only remaining pair is AD, with independent gradients, excluded
by the two-step argument. This proves the theorem.
