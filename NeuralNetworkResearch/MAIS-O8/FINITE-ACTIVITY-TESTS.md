# O8 — finite tests for permanent activity and the limiting probe

Fix any width, $L\ge4$, $0<\varepsilon\le1$ and
$0<\eta\le1/(512B^3)$, $B=2L+1$. Use the original simultaneous
full-batch logistic update and $X=(1,h,0)$, $h=\lceil L/2\rceil$.
All statements before the probability calculation are deterministic.
Training death means no strictly positive training gate. It is
absorbing even when the frozen probe contribution is nonzero.

## 1. A finite test for one live unit amid arbitrary other units

For that unit use $s=\operatorname{sign}(a)$, $A=sa$, $b=su$,
$t=b_2-b_1$, $I=\|b\|^2-A^2$. The subscript on $u$ denotes its
coordinate, including intercept $u_0$. Test liveness and
\[
 A>0,\quad t>0,\quad \|b\|<Bt,\quad -B^2t^2<I<t^2/8,\qquad
 |u_0|<(1+1/(16h))t.                                      \tag{1}
\]
For $s=-1$ require also
\[
                      16u_1>t+u_0.                        \tag{2}
\]

**Theorem 1.** Every unit passing this test remains train-live
with the same sign forever, independently of the other units.
Every unbounded unit with eventual strict readout sign eventually
passes it. A negative unit that passes keeps the training input
$(p,c)=(L,1)$ active forever.

To see this put $x_{pc}=(1,p,c)$, $y_{pc}=\operatorname{sgn}(c-p)$.
The active weights $\beta_{pc}=\omega_{pc}/(1+e^{y_{pc} f(x_{pc})})$
are positive. For $g=\sum_{\rm active}\beta_{pc}y_{pc}x_{pc}$ and
$d=\sum_{\rm active}\beta_{pc}|c-p|$ the increments are
$\Delta u=\eta a g$ and $\Delta t=\eta A d$.
Use the [sign-lock argument](BOUNDED-OFFSETS-AND-DIAGONAL.md#1-improved-sign-lock-step-size)
for persistence of the first four conditions in (1), with
$t/2\le A\le 3Bt/2$. Its inequalities also preserve strict
inequalities. The bias bound persists by $|\Delta u_0|\le\Delta t$.
In particular with $\xi=3\eta B^3/2\le3/1024$ we have
\[
 |\Delta u_1|,\quad |\Delta(u\cdot x_{pc})|,\quad\Delta t
                         \ \le\ \xi t.                     \tag{3}
\]
If all active inputs have label $s$, every gate increases by
positivity of all training inner products. Thus for liveness only
steps with at least one wrong active input require a check.

For $s=+1$ take an active wrong input $p>c$ and $\lambda=L/(p+c)$.
Then
\[
 u\cdot(x_{0L}-\lambda x_{pc})=(1-\lambda)u_0+\lambda p\,t.
\]
Here $\lambda p>L/2$ and $|1-\lambda|/(\lambda p)<1/2$ by
$2\le p\le L$ and $1\le c<p$. Using $|u_0|<5t/4$, the anchor
has gate greater than $3Lt/16$ and survives (3). This relaxes
the intercept condition in [the positive anchor lemma](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md).

For $s=-1$, $t=u_1-u_2$. Suppose some active wrong input $p<c$
has $c\ge2$. Its gate is $u_0+(p+c)u_1-ct>0$, hence
\[
 u_1>\frac{c-5/4}{p+c}t\ge t/4 .
\]
Consequently (2) holds after this step since
$1/4-\xi>(9/64)(1+\xi)$. Put $\lambda=(L+1)/(p+c)$ and
$\kappa=(Lc-p)/(p+c)$. The negative anchor satisfies
\[
 u\cdot(x_{L1}-\lambda x_{pc})=(1-\lambda)u_0+\kappa t .
\]
We have $\kappa>(L-1)/2$ and
$|1-\lambda|/\kappa=|p+c-L-1|/(Lc-p)<1/2$, since the numerator
is at most $L-1$ and denominator at least $2L-1$.
The anchor exceeds $3(L-1)t/16$ and survives the update.

In the remaining negative-sign steps the only possible wrong active
input is $x_{01}$. That input contributes zero to the change of
$16u_1-t-u_0$. Each correct active input contributes
$\eta A\beta_{pc}(16p-(p-c)-1)>0$, so (2) persists.
If $x_{01}$ is active, $u_0>t-u_1$ and (2) give $u_1>2t/17$.
The negative anchor gate is the gate of $x_{01}$ plus $L u_1$,
so it stays positive by (3). Thus liveness persists in every case.

In fact the negative anchor is active at **every** tested negative
state. If $u_1\le0$, then $u_0<16u_1-t<0$ and $u_2<0$, impossible
for a live unit. If $0<u_1\le t$ then $u_2\le0$ and $x_{L1}$
maximizes the gate. If $u_1>t$ its gate exceeds $u_0+Lt>0$.

For eventual entry use the [unbounded sign-stable cone proof](SIGN-LOCK-AND-ACTIVE-RESIDUAL.md)
with the [improved step constants](BOUNDED-OFFSETS-AND-DIAGONAL.md).
There $t\to\infty$, $\|b\|\le 2Lt+O(1)$,
$\limsup I/t^2<1/8$, and the negative part of $I$ is bounded
since $I'\ge(1-\eta^2\|g\|^2)I$. Also $|u_0|\le t+O(1)$.
Thus (1) holds strictly eventually. For a negative unit,
one late wrong activation with $c\ge2$ suffices for (2).
Otherwise on that tail the summed coefficients $\eta A\beta_{pc}$
on correct active inputs must diverge. If they were summable,
$t\to\infty$ would force divergence of the coefficients of
$x_{01}$. Its own gate would then tend to minus infinity since
the contributions from the other inputs are bounded in total
and its own are strictly negative. This would prevent further
activation. Divergence of the correct coefficients now gives
$16u_1-t-u_0\to+\infty$, completing the proof.

## 2. A finite stopping rule at any width

Run until each unit is either dead or has passed the test. These
statuses persist. On stopping let $Z$ be the sum of frozen probe
contributions from dead units (zero if none). Return one precisely
if no negative unit passed the test and $Z>0$.

**Theorem 2.** Whenever the rule stops, it returns the eventual
strict positive-probe verdict. If any negative unit passed,
the total probe tends to minus infinity. Otherwise it eventually
equals $Z$ exactly.

A tested unit has nondecreasing positive $t$. If bounded, its active
residuals are summable because $A\ge t/2$ and $\Delta t=\eta A d$.
If any tested negative exists but all negative units remain bounded,
the residual of $x_{L1}$ is bounded below by a positive constant:
every positive unit contributes nonnegatively, so the logit has a
finite lower bound. This contradicts summability for the permanently
active negative anchor. Hence some negative unit is unbounded.
All unbounded units have locked signs, so
[the tilted barrier, Theorem 2](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md)
forces the total probe to minus infinity.

Otherwise every live unit has positive readout. Bounded such units
eventually have no active wrong input, since negative-label
residuals are at least half the corresponding weight. In particular
$x_{h1}$ is off. For $s=+1$, $u\cdot X\ge0$ would give
\[
 u\cdot x_{h1}=(1+1/h)u\cdot X+t-u_0/h>0
\]
by (1), a contradiction. Thus bounded live probes are eventually
zero. For the positive unbounded units use Theorem 3 of the same
tilted barrier with the remaining bounded logits as offsets.
This proves the second assertion, including $Z=0$.

## 3. Two-sided probability bounds

Let $T$ be the first stopping time and $p_j(N)$ the probability
of stopping by $N$ and returning $j\in\{0,1\}$. At arbitrary width,
without assuming that the unrestricted limit exists, we have
\[
 p_1(N)\ \le\ \liminf_k q_\varepsilon(k)
 \ \le\ \limsup_k q_\varepsilon(k)\ \le\ 1-p_0(N).          \tag{4}
\]
Both bounds improve monotonically with $N$. Their limiting gap is
exactly $\Pr(T=\infty)$. Indeed on either finite-return event the
indicator converges to the stated bit, so use dominated convergence
on each event separately. The inequalities concern asymptotic
probabilities. Stopping need not decide the current iterate.

For computable parameters each finite bound is computable to any
absolute accuracy. By [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md),
the training-gate, readout and cone-test boundaries up to any fixed
time are null. Each extra boundary on a sign chamber lies in the
zero set of a nonzero polynomial. Given a frozen subset and its
probe mask at the stopping iterate, $Z$ is identically zero if
no frozen gate is active and otherwise its zero set is null by
the distinct bilinear terms. Thus after truncating the initial
Gaussian to a box with certified small tail one can subdivide
using interval arithmetic on the finite update. Count a cell only
once the relevant strict tests and the resulting decision or
nonstop status are certified throughout it. For fixed horizon the
unresolved mass tends to zero by the almost-everywhere strictness,
convergence of interval enclosures at continuity points, and
dominated convergence. This procedure prices numerical integration
error separately from the gap in (4).

At width one also impose the [reversal endpoint](REVERSAL-ENDPOINTS.md)
step hypotheses. The nonstopping event is then, up to null sets,
exactly the event of a bounded never-dead trajectory. Indeed an
unbounded trajectory has eventual strict sign and passes the test.
A tested bounded survivor is impossible since its readout stays
away from zero and bounded logits give a uniform positive lower
bound on every active residual. Consequently the limiting upper
minus lower bound for the first-death formula is the mass of
bounded survivors. Proving that this mass vanishes would make
(4) an arbitrarily accurate terminating calculation. Such a
vanishing result is not assumed here.

## 4. The initial bracket at any width

At initialization put $D=\Pr(\text{dead})$,
$D_0=\Pr(\text{dead and probe gate off})$, and let $C_+,C_-$
be the probabilities that a single unit passes with the indicated
sign. At $N=0$, independence gives
\[
 p_1(0)=\frac{(D+C_+)^m-(D_0+C_+)^m}{2},\qquad
 p_0(0)=(D+C_++C_-)^m-p_1(0).
\]
Indeed a positive verdict requires no tested negative and at least
one dead unit with active probe. Conditional on the status pattern,
the hidden vectors and the tested units' readouts, the sum over
dead units is then a centered nondegenerate Gaussian. This symmetry
is only used at time zero.

For explicit lower bounds take
\[
 W=\frac{2}{\pi}\int_{\arctan(1/6)}^{\pi/4}\sin^2\phi\,d\phi .
\]
Then
\[
 C_+\ge W\left(\frac16-\frac{\arctan(1/4)}{4\pi}\right),\qquad
 C_-\ge W\left(\frac16-\frac{\arctan(1/2)+\arctan(1/4)}{4\pi}\right).
\]
For either sign the polar angle condition about the signed readout
axis gives $1<A/\|u\|<6$, independently of the hidden direction.
Impose $su_1<0<su_2$ and $|u_0|<\max(|u_1|,|u_2|)$.
These have joint probability $1/6$ by exchangeability and signs.
Here $t=|u_1|+|u_2|$, $\|u\|^2<2t^2$, so the lower imbalance
bound follows from $35\cdot2<B^2$ and the upper one from $A>\|u\|$.

For a positive unit with $u_0<0$ also require $|u_1|<4u_2$.
Then $x_{0L}$ is active, as it already is for $u_0\ge0$.
For a negative unit require $|u_2|<2u_1$ if $u_0<0$ and
$|u_2|<4u_1$ otherwise. These conditions give activation of
$x_{L1}$ since $L\ge4$. Also $t+u_0<9u_1$, giving (2).
The discarded wedges of the specified $(u_1,u_2)$ quadrant have
angular widths $\arctan(1/4)$ or $\arctan(1/2)$. Each requires
its own specified intercept sign, so the loss in hidden-direction
probability is at most its angle divided by $4\pi$. This proves
the bounds at every positive Gaussian scale.

Using the alternating series for $\arctan$ and Machin's identity,
the replay gives $C_+>0.01322993$ and $C_->0.00991319$.
In particular at width two the probability that both units are
certified live from time zero is greater than $(0.02314312)^2$.
These paths never reach a single survivor. This is a lower bound
on the mass decided, not on the probability of a positive verdict.

The proof of the two permanent tests and the asymptotic verdict
received a separate AI review. Run `python -B verify_o8_stopping.py`
for the rational projection margins, one-step checks and the
initial angular bounds. Neither finite checks nor the open-event
bracket prove almost-sure stopping at positive diversity.
