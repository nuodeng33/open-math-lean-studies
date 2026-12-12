# O8 — large readouts of two infinitely reversing units

Take the original simultaneous logistic update with two training
survivors, $L\ge4$, $0<\varepsilon\le1$, and nonzero finite-time
readouts. Assume **both** readouts change sign infinitely often.
Write
\[
 A=(a_1^2+a_2^2)^{1/2},\qquad
 N=\left(\sum_{j=1}^2(a_j^2+\|u_j\|^2)\right)^{1/2},\qquad
 Z=\max_{j,i}[u_j\cdot x_i]_+ .
\]
Here $Z$ measures just the largest active training gate. It ignores
arbitrarily deep inactive gates. The signed margin at input $i$ is
$m_i=y_i\sum_j a_j[u_j\cdot x_i]_+$. For a scale $M>0$ put
\[
                 E_M=\sum_i\omega_i[-m_i/M^2]_+ .
\]

**Theorem.** Fix any $K_0\ge1$. There exist $h>0$, $M_*>1$
and $\eta_*>0$, depending only on the data and $K_0$, such that
for every fixed $0<\eta<\eta_*$ the following holds.

1. At **every** state with $A\ge M_*$ and $Z\le K_0 A$,
   \[
       E_A>h,\qquad (A')^2\le (1-\eta h)A^2 .                 \tag{1}
   \]
   Such a state cannot be the endpoint of a step increasing $A$.
2. If $N$ is unbounded, then the historical maxima satisfy
   \[
       \limsup_{n\to\infty}
       \frac{\max_{i\le n} A_i}{\max_{i\le n} Z_i}
                      \le 1/K_0 .                            \tag{2}
   \]
   In particular two infinitely reversing units cannot be
   unbounded under a fixed bound $Z\le C_{\rm path}+K_0 A$
   on a tail, at sufficiently small step depending on $K_0$
   (apply the result with $2K_0$).
3. For any fixed $\epsilon>0$, after decreasing the upper step
   bound depending also on $\epsilon$, on a tail
   \[
                         A\le M_*+\epsilon N                 \tag{3}
   \]
   with $M_*$ allowed to depend on $\epsilon$ too.

There is no assumption on the relative timing of the two reversals
or on a bound for the initial norm. These quantifiers do not assert
little-oh growth at a single fixed step. The remaining possibility
is growth with large active gates compared to the two readouts.
The argument includes interactions with opposite readout signs.

The main step is a uniform bound on the number of changes of the
unit carrying a large readout on an interval where $A$ stays of
order $M$ and $Z=O(M)$. The hinge quantity $E_M$ controls large
negative margins there, including those created by cancellation.
At small $E_M$, transferring a macroscopic amount of readout
between two simultaneously large units costs a definite **increase**
of $A^2/M^2$. The other unit can still reverse arbitrarily often
while one large unit persists. For that part we use the existing
single-unit forcing estimate with the initial cost retained.

## 1. Estimates independent of inactive depths

Use the notation and data of
[the forced reversal proof](FORCED-REVERSAL-BUDGET.md#1-setup-and-the-estimate-to-be-proved).
For convenience $x_i=(1,p_i,c_i)$, $v=(0,-1,1)$, $B=2L+1$,
$\omega_*=\min_i\omega_i>0$, $\sum_i\omega_i=1$,
$\|x_i\|\le B$, and $1\le y_i v\cdot x_i\le L$.
At a step put $z_{ji}=[u_j\cdot x_i]_+$,
$\beta_i=\omega_i/(1+\exp m_i)$, and
\[
 R_j=\sum_{z_{ji}>0}\beta_i,\quad
 h_j=\sum_{z_{ji}>0}y_i\beta_i x_i,\quad
 g_j=\sum_i y_i\beta_i z_{ji},\quad
 I_j=\|u_j\|^2-a_j^2 .
\]
In particular
\[
 \begin{split}
 \Delta u_j&=\eta a_jh_j,\qquad \Delta a_j=\eta g_j,\qquad
 \|h_j\|\le B R_j,\quad v\cdot h_j\ge R_j,\quad |g_j|\le Z R_j,\\
 \Delta I_j&=\|\Delta u_j\|^2-(\Delta a_j)^2,\qquad
 I_j'\ge(1-\eta^2\|h_j\|^2)I_j,\\
 \Delta A^2&=2\eta\sum_i\beta_i m_i+\eta^2\sum_j g_j^2 .
 \end{split}                                                \tag{4}
\]
A useful uniform identity with error is
\[
     0\le \sum_i\beta_i m_i+M^2 E_M\le1/e .                   \tag{5}
\]
Indeed the error per example is
$\omega_i |m_i|/(1+e^{|m_i|})$. Also
$|\Delta A|\le\sqrt2\eta Z$, $|\Delta Z|\le B^2\eta A$
and $|\Delta N|\le\eta B N$.

### 1.1. Displacement and growth of active gates

For any one unit and any finite interval beginning at time $0$
in local notation, put
$G=\max_k(\|u_k\|^2-\|u_0\|^2)_+$ over the interval.
There is a data constant $C_0\ge1$ such that
\[
 \max_k\left(\|u_k-u_0\|+\max_i[u_k\cdot x_i]_+\right)
                  \le C_0\left(\max_i[u_0\cdot x_i]_++\sqrt G\right).
                                                               \tag{6}
\]
For the proof let $P$ project onto the span of inputs activated
by this unit strictly before the current time within this interval.
Displacement is in this span. Thus
\[
 \|P u_k\|\le \|P u_0\|+\sqrt G,\qquad
 \|u_k-u_0\|\le2\|P u_0\|+\sqrt G .
\]
If a newly active input $x$ enlarges the span, its initial inner
product is between $-B(2\|P u_0\|+\sqrt G)$ and the initial gate
maximum. The new orthogonal coordinate of $u_0$ is
$(x\cdot u_0-x\cdot P u_0)/\|(1-P)x\|$. Every nonzero denominator
is bounded below by a positive data constant, by finiteness.
Adding simultaneous inputs one at a time is allowed since the
previous displacement is still in the enlarged span. There are
at most three strict enlargements, starting at the zero span.
This bounds $\|P u_0\|$ as required and proves (6).

On a segment of constant pre-step sign for this unit where
$A,Z\le K M$, put $D=\sum\eta |a_j|R_j$. For the same segment,
\[
                  D\le C_K M,\qquad
             \sum\|\Delta u_j\|^2\le C_K\eta M^2.             \tag{7}
\]
Indeed the signed separator projection gives $D\le\sqrt2\|u_{\rm end}-u_0\|$.
By (4) the hidden squared norm increases at each step by at most
$(2K M+B^2\eta K M)\eta |a_j|R_j$, so $G\le C_K M D$.
Equation (6) implies $D\le C_K(M+\sqrt{M D})$, giving the first
claim. The second follows from $\|\Delta u_j\|\le B\eta |a_j|R_j$.
Throughout, $C_K$ can increase from line to line, depends only
on the data and $K$, and is independent of the time horizon,
initialization, $M\ge1$ and sufficiently small step.

### 1.2. A finite interval with one large readout

Use steps $[l,r)$ and include both endpoints in state restrictions
unless specified. Suppose $A,Z\le K M$ and $|a_1|\ge M/4$ on
the pre-step states. For sufficiently small steps depending on $K$,
unit 1 has constant pre-step sign since $|\Delta a_1|\le\eta K M$.
By (7)
\[
                       \sum\eta R_1\le C_K .                  \tag{8}
\]
Without any restriction on how often unit 2 reverses we have
\[
        I_{j,r}-I_{j,l}\le C_K\eta M^2 \qquad (j=1,2).        \tag{9}
\]
Here and below it suffices that the norm bounds hold on all
states, with the lower bound on $|a_1|$ only needed on pre-steps.

For unit 1 use (7). For unit 2 use (7) after its last reversal,
or throughout if none. We justify the estimate through the last
reversal including that step. Apply
[the additive forcing proof, §§1–4](ADDITIVE-REVERSAL-CHARGE.md)
to unit 2 with offsets $l_i=a_1 z_{1i}$, using $i$ here as an input
index. Its charge and budget are
\[
  F=\eta^{-1}\|\Delta l\|_\infty+\sum_i\beta_i|l_i|,
  \qquad Q=(\Delta a_2)^2+\eta F .
\]
Using (4), $|\Delta a_1|\le\eta K M R_1$ and the gate Lipschitz
bound gives $F\le C_K M^2 R_1$ and hence
$\sum\eta F\le C_K M^2$ by (8). In particular no factor of the
full hidden norm enters this charge.

We spell out the dependence on the initial state in that proof.
Use its fixed large-readout threshold $M_0$, clipping to
$H=4M_0$, its fixed envelope coefficient $\lambda$ and potential
$V=I_2-K' \eta(P+\mu\operatorname{clip}(a_2)^2)$ with its fixed
data constants $K',\mu$. In its high-interval bounds (7) one can
use
\[
 \begin{split}
 M_0^2 N_H+ M_0\sum_{\mathcal H}\|\Delta u_2\|
     &\le C(M_0^2+a_{2,l}^2+\sum Q),\\
 \sum_{\mathcal H}\|\Delta u_2\|^2
     &\le C\eta(M_0^2+a_{2,l}^2+\sum Q).
 \end{split}
\]
Indeed the sole uncharged squared band scale is the first one
if already high at the start, namely $a_{2,l}^2$. Every band
pays $O(\eta)$ times its squared scale for squared displacement.
On the low pieces the complete and incomplete block estimates
(5)–(6) of that note retain $(\Delta a_2)^2/4$, with total possible
error $C\eta^2(\sum F+M_0^2(N_H+1))$ since block length in
residual time is bounded by a fixed constant. On the high pieces
use the exact $\Delta I_2$ and the endpoint variation of $V-I_2$,
at most
\[
 C\eta\left(M_0\sum_{\mathcal H}\|\Delta u_2\|
                       +\sum\eta F+M_0^2 N_H\right)
\]
in total. Thus on this prefix ending just after the last reversal,
\[
 V_{\rm end}-V_l\le -\tfrac14\sum(\Delta a_2)^2
                         +C\eta(M_0^2+a_{2,l}^2+\sum Q).
\]
The clipped envelope obeys $-\lambda H^2/2\le P\le H Z$ by using
trial readout zero and the Lipschitz loss bound, respectively.
At both endpoints $|V-I_2|\le C_K\eta M^2$. Absorb
$C\eta\sum(\Delta a_2)^2$ at small step and use the charge bound
above. This gives
\[
 I_{2,\rm end}-I_{2,l}+\tfrac18\sum(\Delta a_2)^2
                      \le C_K\eta M^2 .                       \tag{10}
\]
Together with (4) and (7) on any remaining same-sign piece, this
proves (9). Only an upper bound on the *change* in imbalance is
used. A large initial imbalance of unit 2 has not been included
in the error. Units can of course be exchanged in (8)–(10).

## 2. Two compactness estimates on the large-readout scale

Fix $K\ge3$. Call a finite segment admissible at scale $M$ when
\[
                    M/2\le A\le K M,\qquad Z\le K M           \tag{11}
\]
on all its states. Write $R=\sum_{i:\exists j,\ z_{ji}>0}\beta_i$.
The following estimates are uniform as $\eta\downarrow0$ and
$M\to\infty$, in the sense of a common upper bound on $\eta$
and lower bound on $M$. No changes of step are made on a trajectory.

### 2.1. Small hinge stays small

For every $\delta>0$ there exist such bounds ensuring that on an
admissible segment
\[
       E_M({\rm start})\le\delta/4
                \quad\Longrightarrow\quad \max E_M\le\delta.  \tag{12}
\]
Suppose there are counterexamples with $\eta\to0$, $M\to\infty$.
On each segment consider the normalized state
\[
      \theta=((a_j/M)_{j=1,2},((u_j-u_{j,\rm start})/M)_{j=1,2}).
\]
For subsegments the hidden origins may be reset to their first
state. By (4) and (11), $\|\Delta\theta\|\le C_K\eta R$, and
$|\Delta E_M|\le C_K\eta$. Also
\[
     \Delta(A^2/M^2)\le
          -2\eta E_M+2\eta/(eM^2)+2K^2\eta^2 .               \tag{13}
\]
Take the first crossing of $\delta$ from below and the last
preceding state with $E_M\le\delta/2$. Between these endpoints,
including the first for sufficiently late counterexamples,
$E_M\ge\delta/3$. The duration in steps times $\eta$ is bounded
above by (13) and the range in (11), and bounded below by the
one-step hinge Lipschitz bound. Extract a limiting duration in
$(0,\infty)$.

Interpolate $\theta$ linearly on this subsegment using time
increments $\eta$, rescaling the time interval linearly to the
limiting duration. The speeds are bounded and the rescaling
factor tends to one. Take a uniformly convergent subsequence
with Lipschitz limit again denoted $\theta$. For each $j,i$
extract the limit of $u_{j,\rm start}\cdot x_i/M$ in
$[-\infty,K]$, denoted $\gamma_{ji}$. With normalized readouts
$\alpha_j$ and hidden displacements $v_j$ in $\theta$, the
limiting margins are
\[
        m_i^*(\theta)=y_i\sum_j\alpha_j
                       [\gamma_{ji}+v_j\cdot x_i]_+ ,
\]
with an identically zero term for $\gamma_{ji}=-\infty$.
The margins divided by $M^2$ converge uniformly to these values.
A gate with limiting initial value $-\infty$ stays off throughout
these bounded duration windows. The other limiting initial
values need no uniform lower bound.

Here are details of the limiting velocity argument, also used
below. Mark each step by its pre-step mask $\mathcal M$.
For each $i,\mathcal M$, take weak limits of the functions
$\beta_i\mathbf1_{\{\text{mask}=\mathcal M\}}$ on the time
partition. One can omit inputs inactive for both units since
their masked gradients vanish. Extract uniform limits of the
primitives and then differentiate, using the boundedness of these
functions. This yields convergence against interval indicators
and hence against all integrable functions by approximation.
Denote the nonnegative limiting coefficients by $b_{i,\mathcal M}$.
In these coordinates the update divided by its time length is
exactly the sum of the masked gradients of the normalized margins
with these pre-limit weights, up to the time rescaling.
The masked gradients converge uniformly to the corresponding
branch gradients of $m_i^*$ for each mask that omits all gates
with initial limit $-\infty$, since the states converge uniformly
and the mesh vanishes. Other masks are eventually unused.
Masks violating a strict limiting gate sign
have zero weight almost everywhere there, by considering compact
subintervals of that strict region. Consequently
\[
     \dot\theta=\sum_{i,\mathcal M} b_{i,\mathcal M}
                         \nabla m^*_{i,\mathcal M}(\theta),
     \qquad
     \|\dot\theta\|^2=\sum_{i,\mathcal M} b_{i,\mathcal M}
                         \frac{d}{dt} m_i^*(\theta(t))
            \quad\text{a.e.}                                 \tag{14}
\]
For the second identity each tying preactivation has derivative
zero almost everywhere on its zero set, by absolute continuity.
Thus the product of every occupied branch gradient with
$\dot\theta$ equals the derivative of the actual rectified margin.
The same level-set fact applies to each zero margin.

On a strictly negative limiting margin the coefficients sum over
masks to $\omega_i$, and on a strictly positive one to zero, by
the logistic formula and $M\to\infty$. Hence
\[
       \frac{d}{dt}\sum_i\omega_i[-m_i^*(\theta(t))]_+
                            =-\|\dot\theta\|^2\quad\text{a.e.}
\]
The limiting hinge is absolutely continuous and cannot increase
from $\delta/2$ to $\delta$. This proves (12).

### 2.2. Movement while both readouts are large

There are $\delta_0,\lambda_0>0$ and upper step and lower scale
bounds depending only on $K$ and the data such that on an
admissible segment with $E_M\le\delta_0$ and both
$|a_j|\ge M/4$ throughout, we have
\[
 \left|\,|a_{1,\rm end}|-|a_{1,\rm start}|\,\right|\ge M/32
       \quad\Longrightarrow\quad
       (A_{\rm end}^2-A_{\rm start}^2)/M^2\ge\lambda_0.        \tag{15}
\]
The same holds interchanging the units. To disprove it would
give segments with $\eta\to0$, $M\to\infty$, $\max E_M\to0$,
the indicated movement and upper limit of normalized squared
readout change at most zero. Pass to fixed signs $s_j$ since
individual increments are at most $\eta K M$.

Now use time increments $\eta R$. They are strictly positive by
liveness. The total duration is bounded above by (8) applied to
each unit, and below by the movement and
$\|\Delta\theta\|\le C_K\eta R$. Repeat the compactness argument
with these time increments. Use the weights
$\beta_i/R$ only on examples active for at least one unit, zero
otherwise. They are bounded and sum to one. The two identities
(14) still hold for the new limits, and
$\sum_{i,\mathcal M} b_{i,\mathcal M}=1$ almost everywhere.
Moreover
\[
          \sum_j s_j v\cdot\dot v_j\ge1/4\quad\text{a.e.}       \tag{16}
\]
by the pre-step separator projections and $R_1+R_2\ge R$,
integrated on each subinterval.

All limiting margins are nonnegative by the uniform hinge bound.
Taking just the readout components in the first identity of (14)
gives
\[
       \frac{d}{dt}\sum_j\alpha_j^2
               =2\sum_{i,\mathcal M}b_{i,\mathcal M}m_i^*
               \ge0\quad\text{a.e.}
\]
By the endpoint hypothesis this derivative vanishes almost
everywhere, so only zero margins can carry positive coefficients.
Their derivatives vanish almost everywhere there. The second
identity of (14) gives $\dot\theta=0$ almost everywhere, contrary
to (16). This proves (15). This residual-time argument does not
assume that some active residual is bounded away from zero.

## 3. Controlling the intervals where one readout is smaller

On any admissible segment with $|a_1|\ge M/4$ on pre-steps,
given $\epsilon>0$ we claim that
\[
         (A_{\rm end}^2-A_{\rm start}^2)/M^2\ge-\epsilon       \tag{17}
\]
if $\max E_M\le\delta$ for sufficiently small $\delta>0$ and
$\eta$ is small enough, with constants depending on $K,\epsilon$
and the data. This holds even with arbitrarily many visits of
unit 2 to zero magnitude neighborhoods.

Write $p_j=a_j^2/M^2$. Since every normalized margin is at least
$-\delta/\omega_*$, the exact scalar updates give
\[
 \begin{split}
 \Delta(p_1+p_2)&\ge-C_K\delta\,\eta(R_1+R_2),\\
 \Delta p_1&\ge-C_K(\delta+\nu)\eta R_1
                         \qquad\text{when } |a_2|<2\nu M,\\
 \Delta p_2&\ge-C_K\delta\,\eta R_2-C_K\eta R_1 .
 \end{split}                                                \tag{18}
\]
The second inequality subtracts at most $2K\nu$ from the
normalized margin on any input active for unit 1. For the third,
the term from unit 1 must be subtracted only on shared inputs,
and its absolute normalized size is at most $K^2$. The constants
here are independent of $0<\nu<1/8$.

Select those maximal consecutive runs of pre-step states with
$|a_2|\ge\nu M$ that reach $2\nu M$ in magnitude. On each selected
run the sign is fixed when $\eta K<\nu$ and (7) gives
$\sum\eta R_2\le C_K/\nu$. If the run is followed by a state
below $\nu M$, then from its visit to $2\nu M$ or higher through
its exit, $p_2$ falls by at least $3\nu^2$. The third line of
(18) shows that it uses $\sum\eta R_1\ge c_K\nu^2$ there,
provided $C_K\delta/\nu\le\nu^2$, with $c_K>0$. By (8)
there are at most $1+C_K/\nu^2$ selected runs, including at
most one that does not exit. On them the sum of the first
line of (18) bounds the loss of $p_1+p_2$ by
$C_K\delta(1+\nu^{-3})$.

Outside the selected runs the second line of (18) costs at most
$C_K(\delta+\nu)$ in $p_1$ by (8). Between any two selected runs,
the unselected part starts below $\nu M$ for unit 2 and ends at
or above it, so $p_2$ has nonnegative net change on that part.
The possible initial and final unselected parts each lose at most
$4\nu^2$ in $p_2$, since each starts below $2\nu M$. Therefore
the total loss is at most
\[
           C_K\delta(1+\nu^{-3})+C_K(\delta+\nu)+8\nu^2 .
\]
Choose $\nu$ small, then $\delta$ small, then the upper step bound.
This proves (17) and its symmetric counterpart.

## 4. A uniform estimate throughout a scale

There are $h_K>0$, $C_K'<\infty$ and step and scale bounds such
that on every admissible segment starting with $E_M\le h_K$,
\[
 \begin{split}
 A_{\rm end}^2&\ge A_{\rm start}^2-M^2/4,\\
 I_{j,\rm end}&\le I_{j,\rm start}+C_K'\eta M^2\qquad(j=1,2).
 \end{split}                                                \tag{19}
\]
Moreover an infinite such segment is impossible if both units
reverse infinitely often.

Take $\delta_0,\lambda_0$ from (15) and obtain (17) with
$\epsilon=\min(1/4,\lambda_0/4)$. Take $\delta$ at most both
required hinge thresholds. Equation (12) gives $h_K=\delta/4$
after adjusting the step and scale bounds. Take also $\eta K<1/100$.

Start each piece by choosing the unit with larger magnitude,
say unit 1. It starts at least $M/(2\sqrt2)>M/3$.
Continue until the first state with $|a_1|<M/4$, including the
step into that state, or the end of the given segment. Restart
if any steps remain. Every piece ending by such a drop has a
subsegment where (15) applies. In fact take the first state with
$|a_1|\le 0.28M$ and the last preceding state with
$|a_1|\ge0.32M$. The magnitude stays between $0.27M$ and
$0.33M$ there by the one-step bound, and drops by at least
$0.04M>M/32$. Unit 2 is at least
$\sqrt{1/4-0.33^2}\,M>M/4$. Hence the normalized squared
readout increases by at least $\lambda_0$ on the subsegment.
On the prefix and suffix apply (17) separately. The whole
completed piece therefore gains at least $\lambda_0/2$.
A last incomplete piece loses at most $1/4$.

There are at most $2K^2/\lambda_0$ completed pieces since
$A^2/M^2\le K^2$. This proves the first bound of (19) and,
using (9) on each piece, also the second. If the segment lasts
forever it must have a last incomplete piece with one unit's
magnitude always at least $M/4$, hence never reversing again
at these step sizes. This proves the last assertion.

## 5. Iteration and proof of the theorem

Fix $K_0\ge1$. Choose $K$ so large that
\[
           K>4C_0(K_0+3)+10,\qquad K>4K_0 ,
\]
where $C_0$ is from (6). Use (19) with this $K$, and shrink the
upper step bound so $2C_K'\eta\le1$.
Suppose at some time, reset to zero, we have
\[
         A=M_{\rm in}\ge M_*,\qquad Z\le K_0 M_{\rm in},
                    \qquad E_{M_{\rm in}}\le h_K .            \tag{20}
\]
Here $M_*$ will be large enough for (19) and the estimates below.
Starting with $M=M_{\rm in}$, stop at the first state with
\[
                 A<3M/4,\quad A\ge2M,\quad
                 \text{or}\quad Z\ge K M/2 .                 \tag{21}
\]
The three tests are alternatives. Prior to stopping the segment
is admissible. The endpoint is also admissible, since
$|\Delta A|\le\sqrt2\eta Z$ and $|\Delta Z|\le B^2\eta A$.
Take the upper step bound small enough to have $A\ge M/2$,
$A\le9M/4$ and $Z\le K M$ at this endpoint. A stop must occur
by the infinite-segment assertion. The first alternative is
excluded by (19).

At a doubling stop reset $M$ to the new $A$ and repeat.
We check the active gate bound needed for this induction from
the **original** initial state in (20). On every segment so
far (19) holds on all prefixes. Through the current scale $M$,
the sum of the successive squared scales is at most $2M^2$
by geometric increase. Thus at every state so far, including
the proposed stop,
\[
 I_j\le I_{j,0}+2C_K'\eta M^2,\qquad
 \|u_j\|^2-\|u_{j,0}\|^2
           \le 2C_K'\eta M^2+(9M/4)^2<9M^2 .
\]
Applying (6) from time zero gives
$Z\le C_0(K_0 M_{\rm in}+3M)<K M/4$. This excludes the third
stop and gives ample slack at the next start. In particular we
have not iterated the geometric projection constant $C_0$.

At the doubling step $A$ strictly increased. By (13) just before
that step, $E_M\le 1/(eM^2)+K^2\eta$. Its one-step change is
at most $C_K\eta$, and increasing the normalization scale only
lowers the hinge. Thus at the next start $E_{M_{\rm new}}\le h_K$
by taking $\eta$ small and $M_*$ large. Induction thus shows
that (20) would force infinitely many doublings.

For each infinitely reversing unit the
[same-sign excursion estimate](FORCED-REVERSAL-BUDGET.md#5-the-forcing-estimate)
gives, with a data constant $C_{\rm ex}$,
\[
 \max_{i\le n}N_i^2\le C_{\rm path}
          +C_{\rm ex}\sum_{j=1}^2\max_{i\le n}(I_{j,i})_+.     \tag{22}
\]
Indeed the post-reversal squared norm is at most twice the
post-reversal imbalance. Up to the next reversal the norm is at
most a fixed multiple of that post-reversal norm by the invariant
cone argument. Only the finite initial prefixes before each
first reversal require a trajectory constant.
At a doubling stop $N^2\ge4M^2$, whereas (22) bounds it above
by $C_{\rm path}'+4C_{\rm ex}C_K'\eta M^2$. Choose the step
so $4C_{\rm ex}C_K'\eta<1$. This is impossible along infinitely
many doublings. Therefore (20) never holds.

At every state with $A\ge M_*$ and $Z\le K_0 A$ we now have
$E_A>h_K$. By (13) with $M=A$, for small steps and large $M_*$
this gives $(A')^2\le(1-\eta h_K)A^2$. If the given state were
itself reached by a strict increase of $A$, its preceding state
would have $A_{\rm prev}<A$ and
$Z_{\rm prev}\le(K_0+B^2\eta)A$. Equation (13) with the same
scale $M=A$ uses only the upper bound on the preceding
gate heights, so it gives $E_M({\rm prev})\le1/(eA^2)+K^2\eta$.
The hinge change is at most $C_K\eta$, contradicting $E_A>h_K$
after the same type of step and scale adjustment. This proves
part 1 with $h=h_K$.

### 5.1. Historical maxima

Part 1 applied at strict records gives
\[
       \max_{i\le n} A_i\le
          \max\{A_0,M_*,K_0^{-1}\max_{i\le n} Z_i\}.          \tag{23}
\]
We verify that bounded $A,Z$ imply bounded hidden parameters,
even for a path that might approach directions deep in the
inactive half-spaces. We use this elementary observation for a
single unit. Suppose on a finite segment each displacement lies
in the span of a subset of the fixed inputs, and the inner products
with every input of this subset are bounded in absolute value
by $D$ at both endpoints of that step. Then total displacement
between the segment endpoints has norm at most $C D$, with a
data constant.

Induct on the dimension of the span $V$ of all used subsets in
the segment. Dimension zero is immediate. Read the subsets in
time order, adding linearly independent inputs as they occur
until a basis of $V$ has been selected. Before the step introducing
any selected input, the preceding prefix has smaller dimension.
By induction its displacement is bounded by $C' D$. Hence the
inner product of the starting vector with each selected input
has magnitude at most $(1+B C')D$. Its projection to $V$ is
therefore bounded by a fixed multiple of $D$ since the set of
possible bases is finite. Reverse the order of steps to get the
same bound on the ending projection. The displacement is in $V$,
proving the observation.

Use the active inputs at each pre-step state for the subset.
We can take $D=\sup Z+B^2\eta\sup A$ by (4). Thus if $Z$ were
bounded, (23) and the observation would bound $N$. Unbounded
$N$ implies that the historical maximum of $Z$ tends to infinity,
so (23) gives (2).

### 5.2. Instantaneous comparison with the parameter norm

It suffices to take $0<\epsilon\le1/4$. Use part 1 with
$K_0=2B/\epsilon$ and the corresponding $h,M_*$. Consider the
region $A\ge M_*$, $A/N\ge\epsilon$. There $Z\le BN\le K_0 A$,
so $A^2$ decreases by the fixed fraction in (1).
An entrance by increasing $A$ is impossible by part 1.
On any other proposed entrance, $A\ge A'\ge M_*$ and
$A/N<\epsilon$. But $N'\ge(1-\eta B)N$ gives
$A/N\ge(1-\eta B)\epsilon\ge\epsilon/2$, so (1) applies already
before the step. Write $I=I_1+I_2=N^2-2A^2$.
At this previous state
\[
             I\ge(1-2\epsilon^2)N^2,\qquad
             \Delta I\ge-\eta^2B^2N^2
\]
by (4) and $|g_j|\le B\|u_j\|$. For sufficiently small steps,
\[
     I\Delta A^2-A^2\Delta I
       \le A^2 N^2[-(1-2\epsilon^2)\eta h+\eta^2 B^2]<0 .
\]
This says $(A'/N')^2<(A/N)^2$, excluding entrance. Any initial
stay in the region ends in finite time by geometric decrease of
$A^2$. This proves (3).

## 6. Dependence on the step

The compactness estimates (12) and (15) give common bounds by
contradiction with sequences $\eta\to0$ and $M\to\infty$. First
fix $K_0$ and hence $K$. In (19) choose the gain in (15), then the
allowed loss in (17), its auxiliary $\nu$, and the small hinge
threshold from (12). Take the step small enough for those
estimates, the independent forcing and cone bounds and the final
absorptions in Section 5. Take the lower scale bound large enough
for all the same estimates. The choices are independent of the
initialization and of all reversal times. They do not cover a
ratio threshold $K_0$ increasing arbitrarily fast as the step
shrinks. The argument does not exclude two unbounded reversing
units with readouts small relative to the active gates.

An independent AI audit checked the actual residual identities,
the change of imbalance on a finite segment, the hinge limits
and the iteration across scales. Run
`python -B verify_o8_two_reversers.py` for 2,400 numerical
logistic steps, exact span bounds and the selected-run accounting
on 335,916 finite magnitude words. Compactness and the asymptotic
claims are analytic and are not tested by these examples.
