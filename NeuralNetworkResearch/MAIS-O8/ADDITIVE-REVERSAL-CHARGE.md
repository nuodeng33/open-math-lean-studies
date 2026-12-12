# O8 — an additive forcing charge for several locked partners

This note sharpens the charge in [the forced reversal proof](FORCED-REVERSAL-BUDGET.md).
Use the same sufficiently small fixed-step assumptions with
$0<\varepsilon\le1$, and discard finite-time gate and readout ties
under an absolutely continuous law.

**Theorem.** At any finite width and sufficiently small fixed step,
on the event that after the last death all but one survivor are
unbounded with eventual strict readout signs and at least one such
survivor exists, the strict probe verdict is almost surely eventually
constant. If all these signs agree, an unbounded infinitely reversing
remaining unit is impossible. In particular the only unbounded case
at width two with a locked unbounded unit has an almost-sure
eventual verdict.

No synchronization of the partners, comparison of their growth
rates or coverage hypothesis on the other unit is assumed. The
argument uses a sum of charges weighted by each partner's **own**
squared norm. The conclusion does not say that an unbounded
reverser can always be excluded when both locked signs occur.

## 1. Reduction and estimates for the moving logits

Only a remaining unit with unbounded norm and infinitely many
readout reversals needs analysis, by the
[bounded companion theorem](INTERACTING-BOUNDED-SURVIVORS.md)
and the tilted barrier. Write $(a,u)$ for this unit and
$A=|a|$, $X=A^2+\|u\|^2$, $I=\|u\|^2-a^2$,
$z_i=[u\cdot x_i]_+$. Denote all its partner logits together by
$l_i$ on a training input $i$. The actual residuals are
$\beta_i=\omega_i/(1+\exp(y_i(l_i+a z_i)))$.
Set $g=\sum_i y_i\beta_i z_i$, $h=\sum_{z_i>0}y_i\beta_i x_i$
and $R=\sum_{z_i>0}\beta_i$. The update is
$a'=a+\eta g$, $u'=u+\eta a h$.

For §§2–4 one may in fact prescribe **arbitrary finite moving
training offsets** $l$ at every step, possibly depending on the
trajectory. This deterministic estimate assumes nonzero readouts
at every finite time on the tail. The null-set assertion above is
only for the original network. Use $B=2L+1$ and the training set, weights and loss of
[the one-partner proof](FORCED-REVERSAL-BUDGET.md). Define
\[
 Z=\eta^{-1}\max_i|\Delta l_i|+\sum_i\beta_i|l_i|,
 \qquad Q=\eta Z+(\Delta a)^2 .
\]
The choice counts movement on all inputs and residual-weighted
sizes even when the unit is inactive.

For the application, for each locked partner $j$ write $Y_j$ for its squared parameter
norm, $t_j$ for its positive signed separator coordinate and $R_j$
for the sum of actual residuals on its active gates. Work after
entry into the cones on the tail and put $S=\sum_j t_j^2$.
Use time subscripts on $Z,S,Q$ when summing. We have
\[
 \max_i|\Delta l_i|\le\eta Z,\quad
 \sum_i\beta_i |l_i|\le Z,\qquad
 Z\le C\sum_j Y_j R_j,\quad \eta Z\le C(S'-S).                \tag{1}
\]
Only the first two inequalities are used for arbitrary offsets.
The third holds for the actual sum of partner logits without a
sign restriction. Indeed each partner's output increment is bounded by its norm
times its parameter increment and the quadratic correction, using
the ReLU Lipschitz bound. For the second inequality bound its
logit by $B Y_j/2$, $B=2L+1$, on the activated inputs, and zero
elsewhere. Finally for locked partners $Y_j\le C t_j^2$ and
$\Delta t_j\ge\eta t_jR_j/2$.
All constants multiplying these sums are independent of the path
and small step.

## 2. Large readouts with a different threshold on each wrong gate

We verify the two high-band inputs of the forced proof with this
new $Z$. Consider any segment with common pre-step sign $s$,
$M/2\le A\le5M$ at all pre-steps, $M\ge M_0$, and
$\sum Q\le\delta M^2$, with small data constants chosen below.
Write
\[
 D=\sum\eta A R,\qquad D_b=\sum\eta A
    \sum_{\substack{y_i=s,\ z_i>bM\\ A z_i\ge2|l_i|}}\beta_i,
 \qquad d_i=4|l_i({\rm start})|/M .
\]
For all subsegments keep these same $d_i$. By (1),
$|l_i-l_i({\rm start})|\le C\delta M^2$. Define
$W=\max_{y_i=-s}(z_i-d_i)_+$, using the positive part.
The shifts need not themselves be bounded by a constant times $M$.

**Displacement.** For every subsegment beginning with $W\le w M$,
\[
            D\le C_1\big[(w+b+\sqrt\delta+\eta)M+D_b\big].   \tag{2}
\]
Here $D,D_b$ sum just over the subsegment. To see this, telescope
the squared distance of $u$ from the starting hidden vector on
this subsegment, as in [the endpoint argument](REVERSAL-ENDPOINTS.md#2-a-large-readout-with-small-wrong-gates-keeps-its-sign).
The displacement norm lies between $D/\sqrt2$ and $BD$ by
the separator. A wrong active gate contributes a linear factor
at most $wM+d_i$. Over the path the extra shift contributes at
most
\[
 \sum\eta A\sum_{i\ {\rm active}}\beta_i d_i
                     \le C\delta M^2+C\delta M D
\]
by $A\le5M$, (1), and the offset variation. For correct gates
initially off, their initial negative depths whenever eventually
activated are at most $B^2D_{\rm prev}$, where $D_{\rm prev}$
is the clock before the latest first appearance, or zero if none.
Thus for correct gates outside $D_b$ the linear factor is at most
$bM+B^2D_{\rm prev}+2|l_i|/A$. The last term again contributes
at most $C\delta M^2$. For the gates counted by $D_b$ use $B^2D$.
The quadratic correction is at most $5\eta B^2MD$. Consequently
\[
 D^2\le C\left[\big((w+b+\delta+\eta)M+
                       D_{\rm prev}+D_b\big)D+\delta M^2\right].
\]
If $D\le\sqrt\delta M$ there is nothing to prove. Otherwise divide
by $D$, then repeat on the prefix defining $D_{\rm prev}$. The
first appearances decrease strictly, so at most $L^2$ repetitions
are needed. This proves (2) with a constant independent of all
small parameters and $M$.

**Initial large wrong gates.** While $W>\rho M$ some active wrong
gate satisfies
\[
 A z_i-|l_i|\ge |l_i({\rm start})|
                              +(\rho/2-C\delta)M^2.
\]
Its residual is at least $\ell=\min\omega_i/2$ for $\delta$
sufficiently small. For the correct terms with $A z_i\ge2|l_i|$,
the total readout gain per unit step size is at most $4/(e M)$
by the exponential tail, since $A\ge M/2$. All other correct
terms contribute at most $C Z/M$ by (1). Therefore
\[
 s\Delta a\le -\ell\rho\eta M/2+C\eta Z/M                 \tag{3}
\]
by taking $M_0$ large after fixing $\rho$.
This first portion before $W\le\rho M$ has $D=O_\rho(M)$
since its signed decline cannot exceed $5M+\sqrt\delta M$
and $R\le1$. It permits total signed increase at most $C\delta M$
on any of its subintervals.

**After a small wrong maximum.** On each subsequent stretch of
$W>\rho M$ the entering value is at most $(\rho+5B^2\eta)M$.
Each term in $D_b$ then has residual at most its weight times
$\exp(-bM^2/4)$, while $R\ge\ell$. Hence $D_b\le D/(2C_1)$
for large $M_0$. Applying (2) on every prefix of each such
stretch gives
\[
 W\le C_2(\rho+b+\sqrt\delta+\eta)M=:\tau M
\]
on the entire remaining segment. This is a bound on the shifted
maximum. The full cost of the shifts will still be charged.

On any subinterval of this remaining portion use (2) with $b=1$
and $w=\tau$. Each correct gate in $D_1$ contributes at least
$1/5$ per unit of its clock to $s\Delta a$ since $z_i>M$.
A wrong gate contributes a loss bounded by
$2\tau$ times its clock plus the shift charge. Thus
\[
 \sum s\Delta a\ge D_1/5-(2\tau+C\delta)D-C\delta M
                    \ge D_1/10-M/8.                        \tag{4}
\]
All constants in the last choice are fixed by the data. First
choose $\rho,b$ sufficiently small relative to $C_1,C_2$, then
$\delta$ small relative to them, then $\eta$ sufficiently small
and $M_0$ sufficiently large for (3) and absorption.
This bounds $D_1$ by $O(M)$ and (2) bounds the whole remaining
clock by $O(M)$. Equations (3)–(4) forbid a rise from $M$ to
at least $2M$ followed by a fall of at least $M/2$ from that
higher value. A rise of that size cannot end in the first portion
and no such fall is permitted in the second.

These conclusions include the terminal update. A last step outside
a budget-limited prefix still contributes at most $5\eta M$ to
$D$ if its pre-step magnitude is at most $5M$.

## 3. Bounded readouts and the envelope

We record why the low-band estimate of the forced proof applies
unchanged with the smaller charge (1). On steps with both endpoint
magnitudes at most $H=4M_0$, write
\[
 G(a,u,l)=\mathcal L(l)-\mathcal L(l+a z),\qquad
 P=\max_{|b|\le4M_0}
      \big(G(b,u,l)-\lambda(b-\operatorname{clip}(a))^2/2\big),
 \quad V=I-K\eta(P+\mu\operatorname{clip}(a)^2)
\]
with clipping to that same interval. Choose $K,\mu$ as in
[the one-partner proof, (12)](FORCED-REVERSAL-BUDGET.md#4-bounded-readouts-with-arbitrary-partner-size),
then fix $\lambda\ge\max(1,4K^2B^2(1+H/2)^2)$ as in its §5.1.
For the maximizing scalar
$\hat b$, concavity and the endpoint optimality conditions give
\[
 |\hat b-a|\le |g|/\lambda,\quad
 \sum_i z_i|\beta_i(\hat b)-\beta_i(a)|\le |g|.
\]
For the latter use monotonicity of each term $y_i\beta_i(b)$ in
$b$ and the fact that the gradient at the maximizer lies between
$0$ and $g$ in either order. By the sigmoid derivative bound and
Cauchy–Schwarz the sum of the absolute residual differences is at
most $|g|/(2\sqrt\lambda)$. Along the hidden step it increases by at
most $C\eta A R$ by bounded scalar arguments. Evaluating the new
envelope at the old maximizer costs at most $C\eta Z$ for moving
the offsets, by (1) and the Lipschitz loss. Thus if
$J=G(a,u',l)-G(a,u,l)$,
\[
 \frac{V-V'}{\eta^2}\ge
 \tfrac34 g^2-2 B^2 A^2 R^2+KJ/\eta+2K\mu ag-C_K Z .       \tag{5}
\]
Indeed the hidden integration error after this scaling is at
most $KB^2(1+H/2) A R |g|/\sqrt\lambda+K H^2 B^4\eta A^2R^2/2$,
the scalar penalty loss is at most $K\lambda\eta g^2/2$, and the exact imbalance
change is $\eta^2(A^2\|h\|^2-g^2)$. Absorb the errors for
sufficiently small steps by Young's inequality. Also
$|J|\le B^2\eta A^2R$ by the $BA$ Lipschitz bound in the hidden
variable and $\|\Delta u\|\le B\eta A R$.

If $R<\ell=\min\omega_i/2$, each active wrong gate must have
$A z_i\le|l_i|$, so $(ag)_-\le C Z$. Otherwise use
$2K\mu A|g|\le g^2/4+4K^2\mu^2 A^2$ and $R\ge\ell$.
This gives the same incomplete-block bound as in the forced proof.

For clarity, on complete low blocks of clock $\sum R\in[T,T+1]$
one gets
\[
 \sum (V-V')/\eta^2
    \ge\sum (g^2/4+A^2R^2-C' Z).                           \tag{6}
\]
Here are details on the only limit argument. Choose a light cutoff
$r=\min\omega_i/(1+e^2)$ and use $\ell/2$ for the heavy lower
bound as in the choices (12) just cited.
Choose $C'$ sufficiently large to cover (5), the negative
penalty when $R<\ell$, and the light-step offset cost below,
with at least one unit of slack. On hypothetical violating blocks
with $T\to\infty,\ \eta T\to0$ and maximum $M$ of the pre-step
magnitudes, (5) then gives
\[
        \sum(g^2+|ag|+Z)=O(M^2 T).
\]
Indeed retain the positive part of $ag$ and use the preceding
negative-part estimates; then use Cauchy–Schwarz on heavy steps
to bound the negative part there. For $M=0$ (5) already suffices.
Thus $A/M\to1$ uniformly and the sign is constant by the
squared-readout telescope and $\max|\Delta a|/M=o(1)$.
The offsets vary by $O(\eta M^2 T)=o(1)$ over the block.

Pass to extended-real limits of initial offsets and signed initial
preactivations divided by $\eta M S_b$, where $S_b=\sum R$ is
the block clock. For bounded limiting offsets the residuals
freeze uniformly, since at fixed gate and bounded offset the
derivative in $\log A$ is uniformly bounded, and the hidden
and offset variations in the logistic arguments are $o(1)$.
For a divergent offset the cumulative residual is $o(T)$ by
$\sum\beta_i|l_i|\le C Z$ in (1). Hence its contribution to the
normalized displacement and hidden gain tends to zero. For gain
use variation of the residual along each step $O(\eta M^2 R)$
and $R\le1$; alternatively integrate with the old gate velocity
and charge each divergent residual by its full step value.

Thus the residual-time interpolation of [the original
block proof](REVERSAL-ENDPOINTS.md#3-a-potential-for-bounded-readouts) applies with the details of
[the one-partner proof, §4.3](FORCED-REVERSAL-BUDGET.md#43-the-limiting-hidden-gain).
Write $e_k$ for the residual sum on divergent-offset inputs at step
$k$. Then $\sum e_k=o(T)$. The normalized velocity is bounded
by $B$ and its signed separator projection has limiting lower bound
one. On a mask of positive frozen residual $r_{\mathcal M}$ the
velocity differs from the frozen normalized gradient by
$o(1)+O_{\mathcal M}(e_k)$, negligible after integration since
$\sum R_ke_k=o(T)$. On any mask with $r_{\mathcal M}<r$ a heavy
visit requires $e_k\ge(r-r_{\mathcal M})/2$ eventually, giving zero
limiting heavy proportion. Thus the projected tangent estimate
(24) there yields nonnegative limiting normalized hidden gain,
at least $r^2/8$ if the limiting light fraction is at most
$p_0=1/(4\sqrt2 B)$.

If a wrong gate stays active throughout a subsequence of blocks
and $A z_i>2|l_i|$ somewhere on each such block, its residual is
at least $\ell/2$ throughout for late blocks. Indeed when the
offset limit is zero the margin is at most $o(1)$ throughout.
Otherwise the relative change of $A$ tends to zero, the change in
$z_i$ is $O(\eta M S_b)$ and that in $l_i$ is $o(1)$, so
$A z_i>|l_i|$ throughout. This gives no light steps and the
heavy penalty bound of §4.4 in the one-partner proof applies.

Otherwise every wrong gate is either off somewhere, giving
$z_i\le B^2\eta M S_b$ throughout, or satisfies $A z_i\le2|l_i|$
everywhere. On a light step every active correct input with
$|l_i|\le1$ has $A z_i>1$, since its margin is greater than
two. Every active wrong input on such a step has
$|l_i|>2+A z_i$, so its residual is also covered by the offset
charge. All active inputs with $|l_i|>1$ have total residual at
most $Z$. Hence at every step
\[
 ag+3Z\ge R\,\mathbf1_{\{R<r\}}-B^2\eta M^2 S_b R.
\]
The last term is negligible on summing and dividing by $M^2S_b$.
Take $C'\ge C_K+1+6K\mu$ in (6). The gain and light penalties
then give the two strict contradictions in §4.4 of that proof
with $3$ in place of $B+1$. This proves (6).

## 4. Charging the high intervals

For completeness we give the required accounting. Sum through
a finite reversal horizon, including the reversal step and ending
at the following state. Select the maximal consecutive stretches of
pre-step magnitudes at least $M_0$ which reach $4M_0$, and include
the step entering each selected stretch, if present. A stretch cut
by the horizon has a charged reversal at its final step. If the
terminal magnitude is at least $4M_0$ and the last step is still
unmarked, include it as a singleton. Its reversal costs at least
$16M_0^2$ in $(\Delta a)^2$ while its hidden displacement is at
most $4B\eta M_0$, enough for both bounds (7). Outside
the selected high parts both ends of each step have magnitude at
most $4M_0$.

Within a stretch begin a band at magnitude $M\ge M_0$. Take
steps until the first exit from $[M/2,2M]$, sign reversal,
end of the stretch or cumulative $Q$ at least $\delta' M^2$.
Include the crossing step. Call the band expensive in the last
budget case even if another condition also holds. Use a fixed
$\delta'>0$ so small that
$\delta'(1+(2+\sqrt{\delta'})^2)<\delta$ and
$\sqrt{\delta'}<1/4$. Start the next band at the next state
if still in the stretch. By (2)–(4) applied before the final
step, then bounding that step separately, each band satisfies
\[
             \sum\|\Delta u\|\le C M,\qquad
             \sum\|\Delta u\|^2\le C\eta M^2 .
\]
The second bound uses the step maximum $2B\eta M$.
An expensive band pays for its starting square and the next
starting square, since the latter is at most
$8M^2+2(\Delta a_{\rm last})^2$. A cheap band cannot reverse.
A cheap upward exit reaches $[2M,(2+\sqrt{\delta'})M]$.
A following cheap downward exit would end at most half that new
magnitude, contradicting the forbidden rise and fall on the
combined two-band segment. The pre-step range there is indeed
$[M/2,5M]$. Thus between expensive bands the starts first fall
at least geometrically and then grow at least geometrically, and
the sum of their squares is at most a constant times the two
end squares. The same holds allowing one last band cut by the
low boundary. Such a terminal cheap band cannot directly follow
a cheap upward exit, since its own starting magnitude would then
exceed $2M_0$ and leaving below $M_0$ would be a downward exit.

Consequently each stretch costs at most a constant times the
first starting square and the sum of the expensive budgets.
For a terminal declining group the initial square of that group
pays for all of it, and a terminal group with a cheap upward
exit cannot end the stretch cheaply. The entering step pays the
first square up to a factor nine when it reaches at least
$1.5M_0$. With smaller entrance and no expensive band, the
stretch could not reach $4M_0$ and end: an upward exit would
be necessary and could not be followed by a cheap termination.
A stretch already present at the initial time is allowed a fixed
initial cost. The entering step itself has displacement at most
$B\eta M_0$.

Writing $\mathcal H$ for the selected high steps including entries
and $N_H$ for the number of selected stretches, we conclude
\[
 \sum_{\mathcal H}\|\Delta u\|^2\le C_{\rm init}+C\eta\sum Q,
 \qquad M_0\sum_{\mathcal H}\|\Delta u\|+M_0^2 N_H
                             \le C_{\rm init}+C\sum Q .       \tag{7}
\]
The constants outside the initial term are independent of the
trajectory and step.

On each selected stretch the clipped envelope has variation
between its endpoints bounded by
$C M_0\sum\|\Delta u\|+C\eta\sum Z+C\lambda M_0^2$
by the Lipschitz loss, (1) and clipping. Combine (7) with the
imbalance identity there. On the complementary runs use (6) on
successive complete blocks with clock in $[T,T+1]$, and the
one-step inequality (5) on each last incomplete block retaining
$g^2/4$ and losing at most $C M_0^2 T+C\sum Z$ in the scaled
bound. There are at most $N_H+1$ such incomplete blocks.
This yields at the terminal state $n$
\[
 V_n\le C_{\rm init}-\tfrac14\sum_{i<n}(\Delta a_i)^2
                      +C\eta\sum_{i<n} Q_i .
\]
Although $T$ can be large, it was chosen before the step
threshold. For the terminal bound $P\le C M_0\|u\|$ by the
incremental gain and the bounded trial readouts. After a reversal
the squared parameter norm is bounded by a fixed multiple of
$I_n$: before crossing $A\le\eta B\|u\|$, and the updated
readout is at most $\eta B\|u\|$ while the new hidden norm is
at least $(1-\eta^2 B^2)\|u\|$. Absorb the endpoint linear
term by Young's inequality and take $C\eta\le1/8$. Thus on
every post-reversal horizon, **for arbitrary offsets**,
\[
 X_n+\sum_{i<n}(\Delta a_i)^2
               \le C_{\rm init}+C\eta^2\sum_{i<n} Z_i .
\]
The [same-sign excursion bound](FORCED-REVERSAL-BUDGET.md#5-the-forcing-estimate)
uses only the update of this unit, its next reversal and the
residual bounds. It controls intermediate states by the preceding
post-reversal norm, with a data constant. Thus for an infinitely
reversing unit
\[
 \max_{i\le n}X_i\le C_{\rm init}+C\eta^2\sum_{i<n} Z_i
                      \le C_{\rm init}+C\eta S_n.             \tag{8}
\]
Only the final inequality assumes locked partners and uses (1).
In particular finite total $Z$ implies boundedness, square summable
readout increments and, by the imbalance identity, square summable
hidden increments. The same bound with $S_n$ allows additional
offsets whose cumulative charge is $o(S_n)$ at the fixed step,
using subadditivity of the two terms defining $Z$ with the same
actual residuals. For example, bounded companions of finite readout
variation and $\sum A_j R_j<\infty$ have finite total charge,
by the update and Lipschitz bounds on their bounded domain.

## 5. A uniform dominance threshold

For each nonempty common-sign group with $T_i=\sum t_j^2$ as
in [the historical coverage proof](SMALLER-REVERSING-GROUPS.md#1-coverage-with-a-historical-bound),
one can choose the historical ratio threshold $\zeta>0$
**independently of small steps**. The starting time may still
depend on the path and fixed step.

Indeed in that lemma replace the threshold $W\ge\eta t$ for a
large wrong gate by $W\ge\rho t$ and the gate cutoff in the
displacement inequality by $bT$, with fixed small positive
$\rho,b$. Entrance from below gives $W\le(\rho+C\eta)t$.
On any suffix with offset bounded by
$\min(\rho,b)t^2/8$, such a large wrong gate has residual at
least half its weight and correct gates above $bT$ have
exponentially small residual in $tT$ for $t\le T$.
Thus after the initial large stretch the estimate becomes
$W\le C'(\rho+b+\eta)t$ with constants independent of
$\rho,b,\eta$. For an initial stretch starting at scale $t_0$
the bound becomes
\[
            (T-t_0)/L\le 2C_1(B^2t_0+(b+\eta)T).
\]
Choose $\rho,b$, then the upper bound on $\eta$, to absorb the last
term and make $C'(\rho+b+\eta)$ at most the fixed small
$\xi$ in [the intercept estimate](QUIET-STRETCH-EXCLUSION.md#3-every-correct-gate-is-eventually-large).

If no common threshold existed there would be arbitrarily small
ratios on violating histories, possibly with different fixed steps,
whose largest final separator coordinate $R$ exceeds arbitrarily
large multiples of its reset value and tends to infinity. Choose
these histories after all cone entries. The suffix from $t_0=o(R)$
in the historical proof then has outside logits $o(t^2)$ uniformly,
hence satisfies the new fixed offset bound. With fixed $\xi$ the
initial large stretch and both initial intercept transients end at
scales $o(R)$ as in that proof. No lower bound on the step enters
those displacement comparisons. This contradicts failure of coverage.

If all partners have the same sign, (8) makes the whole sufficiently
late tail dominated as required in §§2–3 of the smaller-group proof,
including the condition $4C\zeta<c$ there. The excursion sum on that
single tail bounds the reversing unit, a contradiction.

If both locked signs occur, each sign has a positive lower fraction
of $S$ **uniformly for sufficiently small steps**, on a tail
depending on the path. We spell out the strengthening of §4
of the smaller-group proof. Write $T=S_+$, and suppose at
arbitrarily large terminal times $i$ one has $S_-(i)\le b_0 T_i$.
Let $R=T_i$ and choose a fixed $\nu$ so small that
$4C_B\nu<1/2$ where $N_+\le C_B T$ is the cone norm estimate.
Start at the first crossing of $\nu R$ by $T$, at time $l$.
Throughout $[l,i]$ the cumulative historical maximum of outside
squared norm for the positive group is bounded by
\[
       C_{\rm init}+C_B b_0R+C\eta(1+b_0)R
\]
by (8) and monotonicity. Choose $b_0>0$ and then $\eta$ small
enough to make this at most $\lambda R$ for late times with
$\lambda/\nu$ below the uniform coverage threshold just proved.
Choose also $B\lambda<c_0\nu/4$, $c_0$ the constant of coverage.
The correct residual sum is at most $\exp(-c_0\nu R/2)$ and
the minority anchor residual at least
$(\min\omega_i/2)\exp(-B\lambda R)$.
The permanent minority anchor therefore bounds
$i-l\le C_\eta R\exp(B\lambda R)$ on this trajectory. With
the same radial estimate as in the smaller-group proof this
gives $R/2\le4 C_B\nu R+o(R)$, impossible. Exchanging orientations
gives the other lower fraction.

Thus the outside logits on the training and probe set, bounded
by $B X/2+O(1)$ including the frozen probe contribution,
are at most $C'\eta\, T_-$ eventually, where
$T_-=\sum_{j\ {\rm negative\ locked}}|a_j|t_j\ge S_-/2$.
In [the tilted barrier, §4](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md#4-global-probe-barrier-without-residual-convergence-or-fixed-masks)
the small-offset assumption bounds the training offset by
$T_-/(64\lceil L/2\rceil)$ and, at the end, bounds the probe
offset by $c_*T_-/2$. Both constants are positive independently
of small step. After decreasing its upper bound, the same proof
gives total probe at most $-c_*T_-/2\to-\infty$.
This proves the theorem.

The additive charge treats one reversing survivor facing any
number of locked unbounded partners. Replacing one of those
partners by another unbounded reversing unit would invalidate
the last inequality of (1). The same conclusion has not been
proved here for that case.
