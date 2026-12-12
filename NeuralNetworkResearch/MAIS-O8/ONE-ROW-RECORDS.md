# O8 — a one-survivor record bound for every fixed positive step

Take $L\ge4$, $0<\varepsilon\le1$ and **any fixed $\eta>0$**.
Reset to one training row, so other, training-dead rows have
zero training logits. Write
\[
\begin{gathered}
 z_i=[u\cdot x_i]_+,\quad m_i=y_i a z_i,\quad
 \beta_i=\omega_i/(1+\exp m_i),\quad
 R=\sum_{z_i>0}\beta_i,\qquad
 h=\sum_{z_i>0}y_i\beta_i x_i,\quad g=u\cdot h,\\
              a'=a+\eta g,\qquad u'=u+\eta a h,\\
 A=|a|,\qquad Z_s=\max_{y_i=s}z_i,\qquad Z=\max(Z_+,Z_-).
\end{gathered}
\]
Use $B=2L+1$, $\omega_*=\min_i\omega_i$, $v=(0,-1,1)$.
Then $\|h\|\le BR$ and $v\cdot h\ge R$. Constants below may
depend on the step as well as the grid and weights.

**Theorem.** For every finite horizon $n$,
\[
       \max_{k\le n}Z_k\le
           C\left(1+Z_0+\max_{k\le n} A_k\right).              \tag{1}
\]
Consequently a bounded readout forces bounded parameters,
without any eventual sign, margin or mask hypothesis.
The converse also holds for the hidden norm: if that norm
is bounded, so is the readout. When
\[
                         \eta>4\sqrt2/\omega_* ,              \tag{2}
\]
almost surely under an absolutely continuous initialization
a survivor has $\limsup A_k=\infty$ and the joint parameter
norm tends to infinity. In that range bounded survivors
can only be trajectories reaching an exact stationary state
in finite time. We prove the deterministic statement
including possible zeros before using absolute continuity.

The two estimates below address complementary arrangements
of the high gates. In both, assume $A\le H$ at all vertices,
$H\ge1$. Thus at each pre-step $|g|\le2H/\eta$. We require
no bound on the gradient at the final vertex.

## 1. A large gap between the two classes

There exist $\tau>0$ small and $K>1$ large with the following
property. Starting at $Z_s=P\ge K H$ and $Z_{-s}\le\tau P$,
one has $Z\le 2P$ throughout the rest of the capped segment.

Use a small constant $\rho>0$ and a large constant $J$.
Some $a_*\in\{1,J^{-1},\ldots,J^{-L^2}\}$ gives no initial
positive height in $(a_*P/J,a_*P)$. Take $\tau$ below
$J^{-L^2}/(2J)$. Call the inputs of initial height at least
$a_*P$ high. All have label $s$. Stop temporarily when
\[
                     T=\sum\eta A R\ \ge \rho a_* P .
\]
Include the entering step. For $K$ large each term is at most
$\eta H\le\rho a_*P$, so $T\le2\rho a_*P$ up to this point.
Use the same estimates if the segment ends first.
Hidden displacement is at most $BT$, so high gates remain
above $a_*P/2$, the initial maximizer stays above $P/2$,
and the other label's gates are at most
$(\tau+2 B^2\rho a_*)P$.

If $s a\le0$ at a pre-step, the initial maximizer alone
gives $s g\ge\omega_* P/4-(\tau+2B^2\rho a_*)P$.
This contradicts $|g|\le2H/\eta$ for the choices below.
Thus every pre-step has sign $s$ and the separator gives
$T\le\sqrt2\|u_{\rm end}-u_{\rm start}\|$.

For the total coefficient mass $V$ on high inputs,
telescope $\eta ag\le((a')^2-a^2)/2$. They contribute
at least $a_* P V/2$, and all negative terms together
cost at most $(\tau+2 B^2\rho a_*)P T$. Thus
\[
                V\le H^2/(a_*P)+C(\tau/a_*+\rho)T .           \tag{3}
\]
Apply the [projected displacement lemma](SAME-ROW-RETURNS.md#1-a-projected-estimate-for-perturbed-steps)
to the other active inputs, taking the high terms as
errors of total length at most $B V$. For these designated
increments the sum of squares is at most $B^2\eta H T$
and their pairings with the old vector have prefix sums
at most $H^2/2$, since the high work is positive. The
designated inputs have initial heights at most $a_*P/J$.
Hence
\[
      T\le C'\left(a_*P/J+B V+B\sqrt{\eta H T}+H\right).      \tag{4}
\]
Indeed take the parenthesis as the scale in that lemma.

Choose $\rho$ small, then $J$ large and then $\tau$ small
so the coefficients of $T$ from (3) in (4) total at most
$1/4$ and $C'/J<\rho/8$. Ensure also the strictly positive
lower bound for $sg/P$ in the wrong-sign test. For $K$
large enough after these choices all remaining terms in
(4), excluding $C'a_*P/J$ and the absorbed terms, total
at most $\rho a_*P/4$ because $T\le2\rho a_*P$ and $a_*$
is bounded below. This excludes the stop. The displacement
bound proves the claimed height estimate even at the final
vertex.

## 2. Both labels have high gates

Consider a consecutive interval $[l,r)$ of pre-steps on
which $Z\ge Z_0'$ and both $Z_s\ge\tau Z$, taking
$Z_0'=K H$ for a sufficiently large fixed $K$.
We claim
\[
                       \sum_{l\le k<r}a_k^2\le C .            \tag{5}
\]
In particular the constant does not grow with interval
length or the gate heights. Write $A_k=|a_k|$.

At each such pre-step $A Z\le C_0$. Indeed at $A>0$
a maximal wrong input gives at least $\omega_*\tau Z/2$
to the wrong part of the gradient and all correct
terms together cost at most $1/A$ by
$t/(1+e^t)\le1$ for $t\ge0$. Use $|g|\le2H/\eta$
and take $K$ large. This also gives $R\ge\omega_*/2$.
The constants in subsequent estimates are uniform in
sufficiently large $K$.

### The readout derivative is controlled backwards

For $l\le k<r-1$ the heights at adjacent pre-steps are
comparable in maximum, since
$\|u_{k+1}-u_k\|\le\eta B C_0/Z_k$. The gradient at fixed
old gates, as a function of the readout, has derivative
\[
            -\sum_i\omega_i z_i^2
                  \frac{\exp(y_i a z_i)}{(1+\exp(y_i a z_i))^2}.
\]
Between the two readouts its absolute value lies between
$c_1 Z_k^2$ and $C Z_k^2$ since both endpoint products
with the old heights are uniformly bounded. At the new
readout, changing old gates to new ones changes $g$ by at
most $C\eta A_k$. This uses the Lipschitz dependence of
$z/(1+\exp(y a z))$ on $z\ge0$ at bounded $|a z|$.
Thus
\[
       g_{k+1}=(1-\eta C_k)g_k+e_k,\quad
       C_k\ge c_1 Z_k^2,\quad |e_k|\le C\eta A_k .
\]
This is valid through changes of the active set. Increase
$K$ so that $|1-\eta C_k|\ge c_1\eta Z_k^2/2$. Hence
\[
 Z_k^2|g_k|\le C(|g_{k+1}|+A_k),\qquad
 \|\beta_{k+1}-\beta_k\|\le C(Z_k|g_k|+A_k^2).
\]
The second estimate is by the change of margins. Put
$S=\sum_{l\le k<r}A_k^2$, $Q=\sum_{l\le k<r-1}g_k^2$.
By squaring, summing and absorbing the term with $Q$,
using only $|g_{r-1}|\le 2H/\eta$ at the last pre-step,
\[
 Q\le C(Z_0')^{-4}(S+H^2),\qquad
 D:=\sum_{l\le k<r-1}\|\Delta\beta_k\|^2
                      \le C(Z_0')^{-2}(S+H^2).                \tag{6}
\]
For the second estimate multiply the first pointwise
inequality by $1/Z_k$ before squaring and use
$A_k\le C_0/Z_0'$. An empty interval needs no estimate.

### Hidden work on blocks

Put $W_k=a_k\sum_i y_i\beta_{i,k}\Delta z_{i,k}$.
For some fixed $c_2>0$ and a sufficiently large fixed $K$,
\[
                     \sum_{l\le k<r-1} W_k\ge c_2 S-C.        \tag{7}
\]
Here constants absorb fixed factors of $\eta$.
Use consecutive blocks of a sufficiently large fixed length
$T$ in $[l,r-1)$, allowing the endpoint pre-step in the
tests. At most $T$ leftover steps including $r-1$ cost
$O(1)$ since $|W_k|\le B^2\eta A_k^2$ and $A_k\le C_0/Z_0'$.

On each full block let $M$ be the maximum pre-step
magnitude (omit zero $M$). Discard the block if the row
readouts have diameter above $\epsilon M$, or if any residual
has diameter above $\epsilon$, using just the pre-steps.
In the first case $M^2\le C_{\epsilon,T}\sum_{\rm block}g_k^2$.
In the second case $M^2\le C_{\epsilon,T}\sum_{\rm block}
\|\Delta\beta_k\|^2$, since $M$ is bounded. Thus discarded
blocks cost at most $C_{\epsilon,T}(Q+D)$ for the absolute
work and desired squares.

In a remaining block the sign is fixed at $s$, and
$A_k/M=1+O(\epsilon)$. Freeze each residual at the start.
All frozen weights are bounded below by a positive constant
since all margins there are bounded. For
$w_k=u_k/(\eta M)$ the increments therefore meet the
[long-path lemma](RESIDUAL-SCALE-DRIFT.md#1-a-long-path-lemma-with-bounded-endpoint-masses)
with relative error $O(\epsilon)$, using exactly the actual
masks. The sum of frozen active masses is at least a fixed
multiple of $T$ since every pre-step has both labels active.
Both endpoint masses are at most one. Thus the gain of the
frozen signed rectified sum is at least $c_3 T$, by taking
$T$ sufficiently large and $\epsilon$ small. The actual
$\sum W_k/(\eta M^2)$ differs by at most $C\epsilon T$
by the bounded lengths of the normalized increments.
This supplies a fixed multiple of all squares on the block.
Fix these constants first, then increase $K$ in (6) to
absorb the discarded terms, proving (7).

### Actual loss

Use the terminal tangent of the improvement $G=\log 2$
minus loss as in [the two-time comparison](AVERAGED-LOSS-WITHOUT-A-CAP.md#1-a-two-time-comparison).
For $k<r-1$ in this interval it gives
\[
 G_{k+1}-G_k\ge\eta g_{k+1}g_k+W_k-
                            C A_k^2\|\Delta\beta_k\| .
\]
Summing, the first cost by Cauchy–Schwarz is at most
$C\sqrt{Q(Q+H^2)}\le C(Z_0')^{-2}(S+H^2)$. The last
cost is at most $C\sqrt{D S}/Z_0'$ by the amplitude bound.
These are at most $C K^{-2}(S+1)$ by (6). Since $G$
is bounded above and the initial margins are bounded, (7)
after increasing $K$ proves (5).

## 3. The record and its converse

Take $H=\max(1,\max_{k\le n} A_k)$.
Every stretch on which the hypotheses of §2 hold has
\[
  \max_{\rm stretch}(\|u_k\|^2-\|u_{\rm start}\|^2)
                     \le H^2+B^2\eta^2 C
\]
including its endpoint. Indeed apply (5) on prefixes and use
$\Delta(\|u\|^2-a^2)=\|\Delta u\|^2-\eta^2 g^2$.
The [projection estimate](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates)
then bounds every height there by a constant times the starting
maximum plus $C H$. A stretch starts either at the original
vertex or just after a vertex with $Z<K H$, unless §1 already
applies. A jump from below the threshold enters at height
at most $(K+B^2\eta)H$. At the **first** high pre-step
with one label at most $\tau$ times the maximum, apply §1
to the entire remaining segment. Its starting height has
already been bounded. This proves (1).

If the readout stays bounded, (1) bounds all positive
training heights. The
[small-functional displacement estimate](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights)
applies with every active gate designated: each such gate
also has bounded signed evaluation just after the step by
the increment bound. Thus $u$ is bounded, including directions
invisible to the active masks. Conversely, if $\|u\|\le D$
then $|g|\le B D$. At every step with $A>2D+1$ one has
$\eta\|h\|\le2D/A<1$ since the hidden increment is bounded
by $2D$. At all such steps the row imbalance is bounded
below by the minimum of its old value and zero by
Cauchy–Schwarz. A step with $A\le2D+1$ ends at magnitude
at most $2D+1+\eta B D$. Thus the imbalance has a uniform
lower bound and the readout is bounded.

## 4. Large steps and bounded survivors

Assume (2). Put $N=\|u\|^2+a^2$. We have exactly
\[
              \Delta N=4\eta a g+\eta^2(g^2+a^2\|h\|^2).
\]
If $ag<0$, an active wrong input gives $\|h\|\ge
\omega_* /(2\sqrt2)$ by the separator. Then
$4\eta |a g|\le [2/(\eta\|h\|)]\eta^2(g^2+a^2\|h\|^2)$.
Thus at every step, including when $ag\ge0$, the increase
of $N$ dominates a fixed positive multiple of the squared
movement. An unbounded trajectory necessarily has $N\to\infty$.

A bounded survivor has finite squared motion. By the
[finite endpoint argument](DIRECTIONAL-MOVEMENT.md#3-a-verdict-on-the-unbounded-part)
it converges to $(0,u_*)$ with
$\sum_i y_i\omega_i[u_*\cdot x_i]_+=0$.
At late times all its strict limiting gates have their
limiting status. Therefore
\[
 u_*\cdot h=\sum_i y_i\beta_i [u_*\cdot x_i]_+,\qquad
                         a\,u_*\cdot h\le0 .
\]
For the inequality subtract the same sum with residuals
$\omega_i/2$, which vanishes by balance. Each product
$a y_i(\beta_i-\omega_i/2)$ is nonpositive.
Every live mask has at least one active input, and now
$\beta_i\to\omega_i/2$ for all inputs. Hence
$\liminf\|h\|\ge\omega_* /(2\sqrt2)$. Expanding the squared
distance to the limit gives
\[
  \Delta(\|u-u_*\|^2+a^2)=\Delta N-2\eta a\,u_*\cdot h
                                                            \ge0
\]
on the tail. A nonnegative nondecreasing distance tending
to zero is already zero there. Thus the only bounded
survivors reach a stationary state with zero readout in
finite time.

Use [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
at each finite time and a countable union to discard such
zero readouts. This also applies after projecting onto the
remaining row at any finite reset. Hence under (2) every
survivor almost surely has diverging joint norm and,
by (1) and the bounded-parameter implication, unbounded
readout magnitude.

This does not prove that surviving at these steps has
positive or zero probability, nor that the strict verdict
on unbounded trajectories stabilizes. For all step sizes,
(1) is a statement about **historical maxima**, not a
pointwise comparison of a height to the current readout.
The comparison constant is allowed to depend on $\eta$.

## 5. A necessary condition for survival at large steps

Here use
\[
           \eta\ge 8B^2 L/\omega_*,\qquad
           \delta=\omega_* /(8 B^2 L^2),\qquad
           M=\log(1/\delta).
\]
Exclude finite-time zero readouts. Call a pre-step a contact
if some active **correct-label** input has $0<m_i\le M$.
Call a pre-step adverse if some wrong input is active. The
two sets can overlap. Write $Z$ for the largest rectified
training height as above. On any live interval $[s,t]$
whose last update is adverse,
\[
 Z_t+\frac{\omega_*}{8}\eta
             \sum_{\substack{s\le k<t\\\rm adverse}} A_k
   \le Z_s+2 B^2\eta
             \sum_{\substack{s\le k<t\\\rm contact}} A_k .     \tag{8}
\]
In particular almost surely **every** surviving row at
these steps has infinite total contact weight $\sum A_k$
on the contacts.

For (8), split the updates into successive groups consisting
of a possibly empty run with only correct active labels and
then one adverse update. Let $a_*$ be the readout magnitude
at that last pre-step. During the initial run the sign stays
fixed, magnitude is nondecreasing, and all training gates
increase by positivity of their inner products.

Use only noncontact pre-steps of the initial run. Write
$b_{ik}=\eta A_k\beta_{i,k}$ on active gates there, zero
elsewhere, and $V=\sum b_{ik}$. At any use of input $i$
its gate height is at least the sum of its earlier masses:
it stayed active after first use and each update of that
input contributes at least its own mass. The other steps
only help. Thus
\[
 V^2/L^2\le\sum_i\left(\sum_k b_{ik}\right)^2
     \le 2\sum_{i,k}b_{ik}z_{i,k}+\sum_{i,k}b_{ik}^2
     \le a_*^2+\eta\delta a_* V .
\]
For the last step use the readout square identity, and
$\beta_{i,k}\le\delta$ on these gates. Consequently
$V\le (L+L^2\eta\delta)a_*$ and the increase of $Z$ from
these steps is at most $B^2 V\le\eta\omega_*a_*/4$.
All contacts in the run cost at most $B^2\eta A_k$ apiece.

At a noncontact adverse step the correct active residual
mass is at most $\delta$ while the wrong mass is at least
$\omega_*/2$. Every signed gate drops by at least
$\eta a_*(\omega_*/2-B^2\delta)\ge3\eta\omega_* a_*/8$
since all input inner products lie in $[1,B^2]$. The same
decrease holds for $Z$ since the endpoint remains live.
At an adverse contact use the crude upper increment
$B^2\eta a_*$. Combining proves (8) on each group.

A survivor must have infinitely many adverse steps. On an
eventual correct-only run the readout magnitude is bounded
below and all gates keep increasing. If $\sum\eta A_k R_k$
diverges, all gates open. If it converges, the hidden vector
is bounded and $\sum R_k$ is finite. Then $|g_k|\le Z_k R_k$
bounds the readout, which precludes summability of residuals
on a live tail. This proves the assertion. Consequently if
the contact weight were summable, (8) would give finite
total adverse weight. Monotonicity of the magnitude on the
intervening runs then bounds the entire readout, contrary
to §4 outside the stated null set.

## 6. Checks

Run `python -B verify_o8_one_row_records.py`. The replay
checks the backward readout identity, activation changes,
the large-step inequality and the sign of the pairing with
a balanced endpoint. It tested 6,498 backward identities (1,559 mask changes),
1,492 large steps, 240 endpoint pairings and 199 live
prefixes ending in an adverse update. At 79 saturated
tails the entire live hidden gradient underflowed to zero.
The replay stops those tails before testing the affected
update. The all-horizon bounds are analytic. An independent
AI review checked §§1–4.
