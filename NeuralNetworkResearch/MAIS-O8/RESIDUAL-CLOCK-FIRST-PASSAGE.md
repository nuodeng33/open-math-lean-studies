# O8 — a first-passage bound without an upper gate scale

Use the original simultaneous positive-diversity logistic update,
$L\ge4$, with two training survivors and nonzero finite-time
readouts. The following estimate concerns two **infinitely
reversing** units. Its main finite-segment lemma requires neither
reversals nor any comparison between the largest training gate
and the readouts.

Use the notation of
[the large-readout argument](TWO-REVERSERS-LARGE-READOUTS.md).
In particular, $x_i=(1,p_i,c_i)$, $y_i=\operatorname{sgn}(c_i-p_i)$,
$v=(0,-1,1)$, $B=2L+1$, $\|x_i\|\le B$, $y_iv\cdot x_i\ge1$.
The weights are positive with sum one and minimum $\omega_*>0$.
Write $a=(a_1,a_2)$ for the readouts, $A=\|a\|$,
$z_{ji}=[u_j\cdot x_i]_+$ and $Z=\max_{j,i} z_{ji}$.
For margins $m_i=y_i\sum_j a_j z_{ji}$ use the actual residuals
$\beta_i=\omega_i/(1+\exp m_i)$ and define
\[
 \begin{split}
 R_j&=\sum_{i:z_{ji}>0}\beta_i,\qquad
 R=\sum_{i:\exists j,\ z_{ji}>0}\beta_i,\qquad
 V=\frac{a_1^2 R_1+a_2^2 R_2}{A^2R},\\
 \Delta a_j&=\eta\sum_i y_i\beta_i z_{ji},\qquad
 \Delta u_j=\eta a_j\sum_{i:z_{ji}>0}y_i\beta_i x_i .
 \end{split}                                                  \tag{1}
\]
Here $R>0$ and $0<V\le1$. Fix any $0<\rho<1/4$. If $V<\rho$,
the smaller readout magnitude is less than $\sqrt\rho A$ and
the larger unit covers residual mass at most $2\rho R$. Thus
more than $(1-2\rho)R$ comes from examples activated **only**
by the smaller unit. This follows from $R_1+R_2\ge R$ and the
larger squared readout being at least $A^2/2$.

**Theorem.** There are $C<\infty$ and $\eta_0>0$ depending only
on the data and $\rho$. For $0<\eta<\eta_0$ and finite horizons
$n$, put
\[
       N^2=A^2+\|u_1\|^2+\|u_2\|^2,\qquad
       \mathcal C_n=\sum_{\substack{k<n\\ V_k<\rho}} A_k^2 R_k .
\]
For two infinitely reversing units, with a finite trajectory
constant $C_{\rm init}$ independent of $n$,
\[
       \max_{k\le n}N_k^2
       +\sum_{k<n}\left(\|\Delta a_k\|^2+
                              \sum_j\|\Delta u_{j,k}\|^2\right)
                      \le C_{\rm init}+C\eta^2\mathcal C_n .   \tag{2}
\]
In particular, at the first passage to $Z\ge U$ the right side
must be at least $U^2/B^2$. If $\mathcal C_\infty<\infty$,
the parameters converge to a balanced zero-readout endpoint.
This includes eventual $V\ge\rho$ even when the active residuals
are arbitrarily small. Two sufficient tail conditions, each
separately, are $\min_j |a_j|\ge\sqrt\rho A$, or that every
example active in the smaller unit is active in the larger one.
No residual charge from $V\ge\rho$
occurs in (2), even when $Z/A$ is arbitrarily large.
The case of unbounded $\mathcal C_n$ remains open.

The new point is a time-averaged inequality for the readout
updates at a scale $M$. It handles arbitrarily steep logistic
changes when the training gates are much larger than $M$.
At fixed hidden positions it uses convexity in the readouts.
The hidden contribution is recovered from the variation of
rectified gates **between** times, where their initial heights
cancel. The related [averaged loss estimate](AVERAGED-LOSS-WITHOUT-A-CAP.md)
uses a different time average. Here the lower bound on coverage
is relative to the residual on the union of active inputs. We
give the details, including the two time scales.

## 1. A two-time inequality

Normalize a segment at $M>0$, writing
\[
 r=a/M,\quad w_j=(u_j-u_{j,\rm start})/M,\quad
 b_{ji}=z_{ji}/M,\quad b_i=(b_{1i},b_{2i}),\quad
 E=\sum_i\omega_i[-m_i/M^2]_+ .
\]
Use $k,s,t$ for state indices. Unless indicated all left-indexed
sums on a segment $[s,t)$ are over steps $s\le k<t$.
Throughout Sections 1–3 suppose
\[
                  1/2\le\|r\|\le5                           \tag{3}
\]
on the states under consideration. Write
$q_{s,t}=\sum_{s\le k<t}\|\Delta r_k\|^2$ and
$\tau_{s,t}=\sum_{s\le k<t}\eta R_k$. Constants below are
independent of $Z,M,\eta$ and the time horizon.

The residual identity
$0\le\sum_i\beta_i m_i+M^2 E\le1/e$ holds since each error
is $\omega_i |m_i|/(1+e^{|m_i|})$. Hence
\[
 \|r_t\|^2-\|r_s\|^2
       \le -2\sum_{s\le k<t}\eta E_k
                   +2\eta(t-s)/(eM^2)+q_{s,t}.                \tag{4}
\]
For the two-time comparison define
\[
 J_{s,t}=\sum_{s\le k<t}\eta\sum_i \beta_{i,k}y_i\,
                        r_s\cdot(b_{i,k}-b_{i,s}) .            \tag{5}
\]
If the input is inactive for both units at $k$ its first gate
vector is zero, but the second may be nonzero. Include **all**
examples in (5). Then
\[
 \frac12\|r_t-r_s\|^2+\sum_{s\le k<t}\eta E_k+J_{s,t}
 \le \eta(t-s)(E_s+1/(eM^2))+q_{s,t}/2 .                     \tag{6}
\]
Indeed telescope the squared distance from $r_s$, using
$r_k\cdot\Delta r_k=\eta\sum_i\beta_{i,k}m_{i,k}/M^2$.
In $r_s\cdot\Delta r_k$, subtract the gate change in (5).
The remaining sum is at least $-\eta E_s$ per step since
$0\le\beta_{i,k}\le\omega_i$ and
$y_i r_s\cdot b_{i,s}=m_{i,s}/M^2$. This proves (6).
Each gate changes by at most $C\eta R_k$ in normalized units,
so $|J_{s,t}|\le C(\eta(t-s))^2$.

For use on the residual clock, let $\widetilde J_{s,t}$ have
the same formula as (5), restricted at step $k$ to examples
active in at least one unit. The corresponding residual weights
then sum to $R_k$. Thus
\[
 \begin{split}
 |\widetilde J_{s,t}|&\le C\tau_{s,t}^2,\\
 r_s\cdot(r_t-r_s)&\ge
      \widetilde J_{s,t}-(E_s/\omega_*)\tau_{s,t}.             \tag{7}
 \end{split}
\]
The second bound uses $y_i r_s\cdot b_{i,s}\ge-E_s/\omega_*$
individually and the exact readout update. It does not require
a bound on the absolute gates.

## 2. A bounded window in ordinary step time

Consider a sequence of segments with
$\eta\to0$, $M\to\infty$, (3), $E_0\to0$ and
$q_{0,n}\to0$, of durations $\eta n\to T\in(0,\infty)$.
Time is reset to zero on each segment. We prove
\[
       \sum_{k<n}\eta E_k\longrightarrow0,\qquad
       \max_{k\le n}\|w_{j,k}\|\longrightarrow0 \quad(j=1,2).
                                                               \tag{8}
\]
In fact all limit hidden paths are constant. Neither
$\|\Delta r_k\|/\eta$ nor $E_k$ is assumed bounded.

### 2.1. Compactness of the cumulative hinge

Interpolate $r,w$ and $F_t=\sum_{k<t}\eta E_k$ linearly with
time increments $\eta$. The $w_j$ are uniformly Lipschitz.
By (4), $F_n$ is bounded. For $u=\eta(t-s)$, (6) gives
\[
 \tfrac12\|r_t-r_s\|^2+F_t-F_s
 \le u E_s+C u^2+o(1)                                      \tag{9}
\]
uniformly over the segment. This supplies equicontinuity even
with very large instantaneous $E_s$.

Indeed fix small $h>0$ and $0\le\eta(t-s)\le h$. If
$\eta s\le\sqrt h$ use (9) from time zero to $s$ and $t$.
Otherwise choose $j<s$ with $h\le\eta(s-j)\le\sqrt h$
minimizing $\eta(s-j)E_j$. For sufficiently small $\eta$,
\[
 \eta(s-j)E_j
    \le \frac{F_n}{\sum_{i:\ h\le\eta(s-i)\le\sqrt h}1/(s-i)}
    \le \frac{C}{\log(1/h)} .
\]
The denominator lower bound follows from the harmonic sum
at fixed $h$. Apply (9) from $j$ to $s$ and $t$, using
$\eta(t-j)\le2\eta(s-j)$. The resulting modulus vanishes
as $h\downarrow0$ after the upper limit over segments.
The same holds on the linear interpolants. By subsequences
obtain uniform limits on $[0,T]$, still written $r,w,F$.
One may extend shorter paths constantly and truncate longer
ones at $T$ since the endpoint discrepancies vanish by this
modulus. In particular $F$ is continuous and nondecreasing.
Using (9) from zero gives $F(t)\le C t^2$.

### 2.2. The sign of the averaged hidden term

Pass to limits $\gamma_{ji}\in[-\infty,\infty]$ of the signed
initial preactivations $u_{j,0}\cdot x_i/M$. Then
$b_{ji,k}-b_{ji,0}$ converges uniformly on this window to
\[
 B_{ji}(t)=\psi_{\gamma_{ji}}(x_i\cdot w_j(t)),\qquad
 \psi_\gamma(d)=[\gamma+d]_+-[\gamma]_+
\]
for finite $\gamma$, with $\psi_{+\infty}(d)=d$ and
$\psi_{-\infty}(d)=0$. This follows by boundedness of the
hidden displacements and shrinking mesh. Write $B_i$ for the
two entries together.

Extract weak limits of the step functions $\beta_{i,k}$ and
$\beta_{i,k}\mathbf1_{\{z_{ji,k}>0\}}$, denoted by
$\lambda_i(t),\lambda_{ji}(t)$. These are bounded nonnegative
functions. For instance take uniform limits of their primitives
and then differentiate, giving convergence against interval
indicators and hence all integrable tests. Uniform convergence
of $r$ and (1) give
\[
         \dot w_j=r_j\sum_i y_i\lambda_{ji}x_i
                         \quad\text{a.e.}                     \tag{10}
\]
Here $r_j$ denotes the corresponding component of the normalized
readout. At strict positive preactivations in the translated
coordinates $\gamma_{ji}+x_i\cdot w_j(t)$,
$\lambda_{ji}=\lambda_i$ almost everywhere. At strict negatives
$\lambda_{ji}=0$. This follows on compact subintervals of each
strict region, including infinite offsets. At ties
$x_i\cdot\dot w_j=0$ almost everywhere there, by the level-set
derivative property. Thus
\[
            \sum_i \lambda_i y_i\, r\cdot\dot B_i
                          =\sum_j\|\dot w_j\|^2
                             \quad\text{a.e.}                 \tag{11}
\]

For fixed continuum times $s<t$ the limit of (5) on grid
approximants is
\[
 J(s,t)=\int_s^t\sum_i\lambda_i(y)y_i\,
                       r(s)\cdot(B_i(y)-B_i(s))\,dy .
\]
Convergence also holds uniformly over the endpoint pairs by
compactness. For any converging pairs the bounded test factors
change by $o(1)$ in the integral from moving the endpoints,
using uniform continuity of $r,B_i$. The actual weights need
only converge weakly. At almost every $s$, differentiability
of the $B_i$ and the Lebesgue point property of the $\lambda_i$
give
\[
       \lim_{h\downarrow0} 2J(s,s+h)/h^2
                      =\sum_j\|\dot w_j(s)\|^2 .              \tag{12}
\]
The quotients are uniformly bounded by the gate Lipschitz bound.

### 2.3. Averaging the starting time

Drop the nonnegative squared distance on the left in (6).
Take starting indices $s$ on the time grid, average with weights
$\eta\phi(\eta s)$ for a smooth nonnegative test function
$\phi$ compactly supported in $(0,T)$, and use forward windows
of length $\lfloor h/\eta\rfloor$ steps. Here $h>0$ is fixed
small enough to stay inside the limiting interval. In the
limit, now writing $s$ for continuum time, we get
\[
  \int\phi(s)\big(F(s+h)-F(s)+J(s,s+h)\big)\,ds
                               \le h\int\phi\,dF .             \tag{13}
\]
Indeed the cumulative hinge converges uniformly, so the measures
with masses $\eta E_s$ at grid times converge against smooth
tests by summation by parts. The remaining errors in (6)
are uniformly $o(1)$ and the other integrands converge as
just shown.

By interchanging the integrals,
\[
 \int\phi(s)(F(s+h)-F(s))\,ds
 =\int\left(h\phi(t)-\tfrac12 h^2\phi'(t)+O_\phi(h^3)\right)dF(t).
\]
Subtract the right side of (13), divide by $h^2/2$ and use
(12) with bounded convergence. This gives
\[
          -\int\phi'\,dF+\int\phi\sum_j\|\dot w_j\|^2\,ds\le0 .
\]
In particular the continuous $F$ is concave, since its
distributional second derivative is nonpositive (or convolve
on interior subintervals and pass to the uniform limit).
But $F(0)=0$, $0\le F(t)\le C t^2$. Concavity forces $F=0$.
The same inequality forces $\dot w_j=0$ a.e. This proves (8)
by subsequences. The argument has accommodated even instantaneous
hinge spikes, which need not be small just because a readout
increment is small.

## 3. Finite high-readout segments on the residual clock

We next consider segments still satisfying (3), this time with
\[
  \eta\to0,\quad M\to\infty,\quad E_0\to0,\quad q_{0,n}\to0,
  \quad \tau_{0,n}\le2,\quad
              \sum_{k<n:\ V_k<\rho}\eta R_k\to0 .             \tag{14}
\]
Two conclusions will be used.

* Every subsegment has change of squared readout norm in normalized
  units bounded below by $-o(1)$ uniformly.
* If also $\tau_{0,n}\ge1$, the change of normalized squared norm
  over the whole segment has strictly positive lower limit.
  Every subinterval of residual length $1/3$ contains a state
  with $E=0$ for sufficiently late members of the sequence.

### 3.1. Intervals with positive hinge

A step with $E>0$ has some negative margin, and that example
is active for the union, so $R\ge\omega_*/2$. Take any maximal
consecutive run of such pre-step states. Its ordinary duration
(count times $\eta$) is bounded above by $4/\omega_*$. Prepend
the immediately preceding step if the run does not start at
time zero. This new segment has initial hinge tending to zero.
If some such runs had ordinary duration bounded away from zero,
take a subsequence with a positive limiting duration. Section 2
implies that all its normalized hidden displacements tend to zero.
This is impossible. Indeed by (1)
\[
  \sum_j r_{j,k}\,v\cdot\Delta w_{j,k}
     \ge \eta R_k\,\|r_k\|^2 V_k .                           \tag{15}
\]
On the run the right side sums to a strictly positive lower
bound by (3),(14) and the lower bound on $R$. The left side
tends to zero in sum, since the normalized readouts converge
uniformly by Section 2.1 and the bounded hidden velocities
converge weakly to zero. The extra first step has bounded
velocities and vanishing duration. Consequently the longest
positive-hinge run has ordinary duration $o(1)$.

In particular every state $s$ has an earlier or equal state
$b(s)$, either zero or of zero hinge, with
$\eta(s-b(s))=o(1)$ uniformly. Take the latest such state.
Then $E_{b(s)}\le E_0$, and
\[
        \big|\,\|r_s\|^2-\|r_{b(s)}\|^2\,\big|=o(1),
                    \qquad \|r_s-r_{b(s)}\|=o(1) .             \tag{16}
\]
Use (4) for the upper bound, and (7) together with
$\tau_{b(s),s}=o(1)$ for the lower bound and the squared
distance. These states with small hinge are dense in residual
time up to $o(1)$. The mesh is at most $\eta$, so every
subinterval of length $1/3$ has an actual zero hinge for
sufficiently late members, even if $E_0$ is merely small.

### 3.2. Radial growth

For $s\le t$ use (7) starting at $b(s)$, then (16), to obtain
\[
  \|r_t\|^2-\|r_s\|^2\ge\|r_t-r_s\|^2-C\tau_{s,t}^2-o(1)        \tag{17}
\]
uniformly. Partition any subsegment into at most $1+2/h$
pieces of residual lengths at most $h+\eta$ by stopping at
the first crossing of $h$ each time. At fixed $h>0$ apply
(17), sum and then let $h\downarrow0$. This proves the
uniform $-o(1)$ lower bound on all radial changes.

If the second conclusion on strict gain failed, pass to a
subsequence of residual durations converging to $T\in[1,2]$
with full radial change tending to zero. Hence the normalized
readout norm is asymptotically constant on the whole segment
by the subsegment conclusion. By (17) the readout interpolants
on the clock with increments $\eta R_k$ are equicontinuous in
the limit and every limiting path is Lipschitz. The normalized
hidden paths are uniformly Lipschitz in this clock by (1).

Extract uniform and weak limits as in Section 2.2 but now use
step weights $\beta_{i,k}/R_k$ on examples active for at least
one unit and zero on the others. These weights are bounded and
sum to one. The masked weights are obtained by multiplying
them by each unit's active indicator. Equations (10)–(12)
hold with this choice, since on a strict positive gate the
input belongs to the active union. The integral $J(s,t)$ now
comes from $\widetilde J$ in (7). In (7) start at $b(s)$
for the approximating start index, which tends to the same
residual time. Passing to the limit gives for all $s<t$
\[
           0\ge r(s)\cdot(r(t)-r(s))\ge J(s,t) ,
\]
where the first inequality follows from constant norm.
By (12) every limiting hidden velocity vanishes almost
everywhere. But in this time parametrization (15) yields
$\sum_j r_j v\cdot\dot w_j\ge\rho/4$ almost everywhere, by
(14) and integration on subintervals. This contradiction
proves the second conclusion. No constancy of readout signs
on the segment has been assumed.

### 3.3. The high-readout estimate for arbitrary duration

There are data constants $M_0\ge1$, $\delta>0$, $C<\infty$
and an upper step bound such that any finite segment with
\[
   M\ge M_0,\quad M/2\le A\le5M,\qquad
   \sum Q_k\le\delta M^2,\qquad
   Q_k=\|\Delta a_k\|^2+\eta A_k^2 R_k\mathbf1_{\{V_k<\rho\}}
                                                               \tag{18}
\]
has $\sum\eta R_k\le C$. Moreover a segment starting at $A=M$
cannot reach $A\ge2M$ and subsequently fall by $M/2$ or more
from that higher value. Here both endpoints satisfy the stated
range for $A$.

To prove this, Sections 3.1–3.2 give positive thresholds
$\eta_*,E_*,\delta_*,\lambda_*$ and a lower bound on $M$
such that when $\eta<\eta_*$, $E_{\rm start}\le E_*$ and
$\sum Q\le\delta_* M^2$ on a segment satisfying (3) with
residual duration at most two, all its subsegments lose at
most $1/8$ in normalized squared radius. If the duration is
at least one, it gains at least $\lambda_*$ in that radius
and has a zero hinge in every residual interval of length $1/3$.
Indeed failure of common thresholds would give a sequence
(14), since the bad residual duration is bounded by
$4\sum Q/M^2$. We use a single sufficiently small $\delta$
below these thresholds.

Until the first state with $E\le E_*$, (4) gives total
upward change from any starting state at most $\delta$ in
normalized squared radius, and bounds the ordinary duration
by $(25+\delta)/E_*$ after increasing the lower scale bound.
This uses $2/(eM^2)\le E_*$. On the remainder begin with
small hinge. Whenever at least two residual units remain,
consider the prefix ending at the first crossing of $3/2$,
whose duration is at most two. It contains a state with
zero hinge between residual times $1$ and $3/2$. Restart from that
zero. Each completed segment gains at least $\lambda_*$,
so their count is bounded by $25/\lambda_*$. The final
remainder of duration less than two loses at most $1/8$ on
any subsegment. On the whole small-hinge part a subsegment
can lose at most $1/4$, allowing two partial pieces. This
proves the duration bound and forbids the specified rise and
fall: the rise cannot end during the initial part if $\delta<1$,
and the subsequent drop would lose at least $7/4$ in normalized
squared radius.

## 4. Low readouts with arbitrary gate heights

Here $H=4M_0$ is fixed. Let $G$ be the joint improvement
$\log 2-\sum_i\omega_i\log(1+\exp(-m_i))$, and use
\[
  g=(g_1,g_2),\quad g_j=\sum_i y_i\beta_i z_{ji},\quad
  I=\sum_j\|u_j\|^2-A^2,\quad
  \Delta I=\sum_j\|\Delta u_j\|^2-\eta^2\|g\|^2 .
\]
Let $c(a)$ be the Euclidean projection on the closed ball of
radius $H$ in readout space. With constants chosen below put
\[
 P=\max_{\|b\|\le H}\left(G(b,u)-\frac{\lambda}{2}\|b-c(a)\|^2\right),
 \qquad
 \mathcal U=I-K\eta\big(P+\mu\|c(a)\|^2\big).
\]
In particular $-\lambda H^2/2\le P\le\log 2$ even off this ball.
All one-step and block statements in Section 4 require $A\le H$
at both ends of each step.

### 4.1. The joint envelope

Let $J=G(a,u')-G(a,u)$ with the old readouts fixed. For any
fixed $K\ge1,\mu>0$ one can choose fixed $\lambda$ large enough
and then the step small enough for
\[
 \begin{split}
 (\mathcal U-\mathcal U')/\eta^2
    &\ge \tfrac34\|g\|^2-2B^2 A^2R^2+K J/\eta+2K\mu\,a\cdot g,\\
 |J|&\le B^2\eta A^2R .
 \end{split}                                                 \tag{19}
\]
For the details, $\|\Delta u\|\le B\eta A R$ in the joint norm.
At the maximizing $\hat b$, write $h=\hat b-a$. Variation towards
$a$ gives $g(\hat b)\cdot h\ge\lambda\|h\|^2$ for the readout
gradient with hidden vectors fixed. Concavity gives
$\|h\|\le\|g\|/\lambda$, $g\cdot h\ge0$. The logistic derivative
bound and monotonicity imply
\[
 4\sum_i\frac{|\beta_i(\hat b)-\beta_i(a)|^2}{\omega_i}
 \le (g-g(\hat b))\cdot h\le\|g\|^2/\lambda .
\]
Here each summand is bounded by the individual product of the
absolute residual change and the absolute logit change.
Consequently the sum of absolute residual differences is at
most $\|g\|/(2\sqrt\lambda)$. Along the hidden step this
increases by at most $HB\|\Delta u\|/2$. On every smooth
piece, the two hidden gradients differ in norm by at most
\[
        B\|h\|+HB\big(\|g\|/(2\sqrt\lambda)
                                      +HB\|\Delta u\|/2\big).
\]
The directional derivative from a gate identically zero
vanishes. Integrating, then evaluating the next envelope at
the old maximizer, gives the same errors as in
[the fixed-penalty estimate](FORCED-REVERSAL-BUDGET.md#51-a-fixed-penalty-gives-a-stronger-forcing-coefficient).
Explicitly after scaling in (19) the two hidden errors cost at
most
$KB^2(1+H/2)A R\|g\|/\sqrt\lambda+KH^2B^4\eta A^2R^2/2$
for $\lambda\ge1$. The scalar penalty loss is at most
$K\lambda\eta\|g\|^2/2$. Use Young's inequality with
$\lambda\ge4 K^2 B^2(1+H/2)^2$,
$K\lambda\eta\le1/4$ and $KH^2B^2\eta\le1$. These errors
fit in $\|g\|^2/4+B^2 A^2 R^2$. This proves (19).

Put $\ell=\omega_*/2$, $r_*=\omega_* /(1+e)$,
$p_0=\rho/(8B)$, $g_0=r_*^2\rho^2/16$ and $J_0=2B^2+1$.
Choose $d>0$ small, then $K$ large and $\mu=d/\sqrt K$ so
\[
       K(g_0-4d^2/\ell)>J_0,\qquad
                 2K\mu p_0/H^2>J_0 .                         \tag{20}
\]
Choose $\lambda$ as above. Since $a\cdot g<0$ requires some
negative margin, hence $R\ge\ell$, we have
\[
 2K\mu(a\cdot g)_-\le\tfrac14\|g\|^2+
                           (4K^2\mu^2/\ell)A^2R .
\]
In particular
\[
       (\mathcal U-\mathcal U')/\eta^2
                         \ge\tfrac12\|g\|^2-C A^2R .          \tag{21}
\]

### 4.2. A complete residual block

There exist a fixed integer $T\ge1$, $C_*>0$ and positive step
threshold such that when $T\le S=\sum R\le T+1$ on a low
segment,
\[
 \frac{\mathcal U_{\rm start}-\mathcal U_{\rm end}}{\eta^2}
  \ge \sum\left(\|g\|^2/4+A^2R^2-C_* A^2R\mathbf1_{\{V<\rho\}}\right).
                                                               \tag{22}
\]
Choose $C_*>8(J_0+KB^2+4K^2\mu^2/\ell)$.
If the assertion fails we can take violating blocks with
$T\to\infty,\eta T\to0$. Put $M=\max A$ over pre-step states.
We have $0<M\le H$. Failure gives
\[
  \tfrac12\sum\|g\|^2+K\sum J/\eta+2K\mu\sum a\cdot g
    + C_*\sum A^2 R\mathbf1_{\{V<\rho\}}
                  < J_0 M^2 S .                             \tag{23}
\]
Using (19) and the negative-part bound above,
\[
 \sum\big(\|g\|^2+|a\cdot g|\big)\le C M^2 S,\qquad
 \sum A^2R\mathbf1_{\{V<\rho\}}\le M^2 S/8 .
\]
The squared-norm telescope gives $A/M\to1$ uniformly, including
the endpoint. Hence
$\sum R\mathbf1_{\{V<\rho\}}/S\le1/4$ eventually.

We also have uniform convergence of the **vector** $a/M$ to a
fixed unit vector $\bar a$ after a subsequence. Indeed before
the first light step ($R<r_*$) the number of steps is at most
$S/r_*$. Cauchy–Schwarz gives total readout variation $O(\eta M S)$
there. If a light step exists, take its index $s$. Every margin
there is nonnegative: active margins exceed one and the others
are zero. Since $\sum\|\Delta u\|\le B\eta M S$,
\[
             a_s\cdot(a_t-a_s)\ge -C M^2(\eta S)^2
                            \qquad(t\ge s)
\]
by the active-union comparison (7), whose derivation only uses
the upper bound on the normalized readouts. Together with the
squared-norm estimate this gives $\|a_t-a_s\|=o(M)$.
This argument allows arbitrarily many light steps with very
small residuals.

### 4.3. Freezing the residuals off a negligible set of steps

There is a sequence $K_n\to\infty$ along the violating blocks
such that $K_n\max_{k,l}\|a_k-a_l\|/M\to0$ and
$K_n\eta S\to0$. Within each block call a step regular if
$\|g_k\|\le K_n M$. There are $O(S/K_n^2)=o(S)$ exceptional
steps by (23), also negligible in residual time. At any two
regular steps $k,l$,
\[
 \begin{split}
 4\sum_i|\beta_{i,k}-\beta_{i,l}|^2/\omega_i
 &\le \sum_i y_i(\beta_{i,k}-\beta_{i,l})
                         (f_{i,l}-f_{i,k})\\
 &\le \|a_l-a_k\|\big(\|g_k\|+\|g_l\|\big)+C\eta M^2 S
                       =o(1),                               \tag{24}
 \end{split}
\]
where $f_i=\sum_j a_j z_{ji}$. To see the second bound separate
the four products. The terms on the same steps give
$-a_k\cdot g_k-a_l\cdot g_l$.
In the cross terms replace each gate vector by its value at
the step of the residual, at cost at most $C\eta M^2 S$
by the hidden variation and bounded total weights. The remaining
sum is $(a_l-a_k)\cdot(g_k-g_l)$. The factor $M^2$ is bounded
since $M\le H$. No estimate of the form $Z\|a_l-a_k\|=o(1)$
has been used.

Thus along a subsequence, on regular steps all residuals
converge uniformly to fixed values $b_i^*\in[0,\omega_i]$.
There is at least one regular step per block since the number
of steps is at least $S$. The same convergence holds along
each regular hidden segment at the old readouts, by the sigmoid
Lipschitz bound and $\|\Delta u\|\le B\eta M R$.

### 4.4. Limiting gain on the block

Use residual time lengths $R_k/S$ and interpolate
$w_j=(u_j-u_{j,\rm start})/(\eta M S)$ on $[0,1]$.
The joint speed is bounded by $B$. Extract a uniform limit $w$
and initial preactivation limits $\gamma_{ji}$ in the extended
reals in these new units. Use the corresponding translated
rectifier changes $B_{ji}(t)$ of Section 2.2 with this new
$w$. Integrating the actual hidden steps at the old readouts
gives
\[
       \frac{\sum J}{\eta M^2 S}
        \longrightarrow \mathcal F(1)-\mathcal F(0),\qquad
       \mathcal F(t)=\sum_{j,i}\bar a_j y_i b_i^* B_{ji}(t).
                                                               \tag{25}
\]
Indeed on regular steps freeze the coefficients at uniform
error $o(M)$ and use total hidden length at most $B\eta M S$.
On exceptional steps the error is bounded by $CM$ times length,
and their total length is $o(\eta M S)$. The frozen rectifier
changes telescope.

The projection argument is included because individual limiting
residuals may vanish. Mark each pre-step mask $\mathcal M$
of both units and whether the step is light or heavy.
Take weak limits of their indicators and the same indicators
times the bounded velocity by the primitive argument of
Section 2.2. At almost every time the proportions sum to one
and the corresponding vector fields sum to $\dot w$. Let
$p(t)$ be the total light proportion. For a mask set
\[
   r_{\mathcal M}=\sum_{i:\exists j,\ (j,i)\in\mathcal M} b_i^*,
   \qquad
   h_{\mathcal M,j}=\bar a_j\!\sum_{i:(j,i)\in\mathcal M} y_i b_i^* x_i .
\]
For $r_{\mathcal M}>0$ the velocity field of either category
equals its proportion times $h_{\mathcal M}/r_{\mathcal M}$
by uniform convergence on regular steps. A mask with
$r_{\mathcal M}<r_*$ has zero limiting heavy proportion.
Here the exceptional steps have vanishing total time, and a
zero-residual mask needs only the general speed bound.

As in (11), occupied masks agree on strict signs, and each
tying normal annihilates the velocity in its hidden block
almost everywhere on the tie set. Project orthogonally onto
the subspace perpendicular to all these block normals.
The projection $h_*$ of every occupied $h_{\mathcal M}$ is
the same, $\dot w$ lies in this subspace, and
$\mathcal F'=h_*\cdot\dot w$. If $h_*\ne0$ all occupied
$r_{\mathcal M}$ are positive, so $\dot w$ is $h_*$
times a weighted average of their reciprocals, at least one.
If $h_*=0$ the gain derivative vanishes. Thus
\[
      \mathcal F'\ge\|h_*\|^2,\qquad
               \|\dot w\|\le\|h_*\|/r_*+B p(t) \quad\text{a.e.}
\]
By the normalized version of (15),
\[
 \sum_j\bar a_j\,v\cdot(w_j(1)-w_j(0))
 \ \ge\ \liminf \frac{\sum_k A_k^2 R_k V_k}{M^2 S}
 \ \ge\ 3\rho/4 .
\]
Replacing $a_k/M$ by $\bar a$ costs $o(1)$ by uniform convergence
and bounded speed. The joint test vector $(\bar a_j v)_j$
has norm $\sqrt2$, so $\int\|\dot w\|\ge3\rho/(4\sqrt2)$.
If $\int p\le p_0$, we get
$\int\|h_*\|\ge r_*(3\rho/(4\sqrt2)-Bp_0)\ge r_*\rho/4$.
Hence the gain in (25) is always nonnegative and in this case
at least $g_0$.

### 4.5. Finishing the block contradiction

Pass to a limit of the light fraction $\int p$ as above.
If $\int p=0$, use
$2K\mu a\cdot g\ge-\|g\|^2/4-4Kd^2 A^2R/\ell$
whenever $a\cdot g<0$ and use the trivial nonnegative sign
otherwise. Dividing (23) by $M^2S$, the lower limit of its
left side is at least $Kg_0-4Kd^2/\ell>J_0$.

If $\int p>0$, some regular light step occurs in each sufficiently
late block. Each example active for the union at **all** pre-step
states of such a block has residual at most $r_*$ at that light
step. By (24) its residual on every regular step of the same
block is at most $r_*+o(1)$, so its margin is positive there
since $r_*<\omega_*/2$. Any other example has
both gates zero somewhere on the block, so its absolute logit
everywhere on that block is at most $C\eta M^2 S$. Thus on regular
steps
\[
           a\cdot g\ge R\mathbf1_{\{R<r_*\}}-C\eta M^2S R .
\]
For the light steps use directly that each active margin exceeds
one. The negative contribution on exceptional steps has total
at most $M\sqrt{o(S)\sum\|g\|^2}=o(M^2 S)$. Consequently
$\liminf\sum a\cdot g/(M^2 S)\ge(\int p)/H^2$.
If $\int p\le p_0$ the limiting hidden gain contradicts
(23) by (20). Otherwise the light contribution alone does.
This proves (22).

## 5. Charging the high pieces and closing the bound

Fix an arbitrary finite horizon of steps $[0,n)$. Mark the
maximal consecutive runs of pre-step states with $A\ge M_0$
that reach $H=4M_0$, including their entering step from
$A<M_0$ if present. If the endpoint has $A_n\ge H$ and the
last step is unmarked, mark that step separately. Unmarked
steps have both endpoints at most $H$. Let $\mathcal H$ be
the marked steps and $N_H$ the number of marked intervals.
With $A_{\max}=\max_{k\le n}A_k$, we have
\[
  M_0^2 N_H+\eta^{-1}\sum_{\mathcal H}\sum_j\|\Delta u_j\|^2
       \le C\left(1+A_{\max}^2+\sum_{\mathcal H}Q_k\right).   \tag{26}
\]
We give details since this horizon need not end at a reversal.

In each selected run, omit its entering step temporarily.
Start a band at the current magnitude $M\ge M_0$, stopping
just after the first step exiting $[M/2,2M]$, reaching cumulative
$Q$ at least $\delta' M^2$, or ending the run.
Choose $0<\delta'<\min(1/16,\delta/10)$ for (18).
A band reaching its budget is called expensive even when it
also exits. All others are cheap. The segment before the final
step satisfies (18), hence has $\sum\eta R\le C$.
The last step adds at most $\eta$. Therefore each band costs
at most $C\eta M^2$ in squared hidden increments by (1).

A cheap nonterminal band exits either down to less than $M/2$
or up to some $M'\in(2M,(2+\sqrt{\delta'})M]$.
A cheap upward exit cannot be followed by a cheap downward
exit. Indeed the combined states, including the last endpoint,
are in $[M/2,5M]$ since the last endpoint of the second band
is at least $(1/2-\sqrt{\delta'})M'$. Their combined budget
is at most $\delta'(1+(2+\sqrt{\delta'})^2)M^2<\delta M^2$,
so (18) forbids this rise and drop.

In a maximal string of cheap bands, the successive starts first
decrease geometrically and then increase geometrically. Their
squares sum to at most twice the sum of the endpoint squares.
After an expensive band of scale $M$ the next starting square
is at most $8M^2+2\|\Delta a_{\rm last}\|^2$, paid by that
expensive budget. A last cheap band's starting square is paid
by the next expensive band if it exits upward, or by the first
scale of the string if it exits downward. A cheap string ending
at the low boundary could not contain an upward exit, since
then the last start would exceed $2M_0$ and force a downward
exit. A string truncated by the horizon can use $A_{\max}^2$
for the last scale once.

For the first band scale $M$ in each run, if entered from below
$M_0$ with $M\ge3M_0/2$, the entering step pays at least $M^2/9$
in $\|\Delta a\|^2$. Otherwise an entrance with $M<3M_0/2$
followed by a return below $M_0$ must include an expensive band.
Without one, reaching $4M_0$ would require an upward exit that
could not end cheaply. The first scale is then paid by that
expensive band. Initial and horizon-truncated runs can use
$A_{\max}^2$ for their first scales. These charges have bounded
multiplicity. The entering steps themselves cost at most
$B^2\eta^2M_0^2$ each in squared hidden increments. The possible
extra last step costs at most $B^2\eta^2 H^2$. Every run has
at least one scale of size $M_0$ or larger. This proves (26).

On the unmarked pieces start successive complete blocks at
the first cumulative $R$ crossing of $T$, so (22) applies.
Use (21) on the possible final remainder of each piece, with
$\sum R<T$. Since $\sum_j\|\Delta u_j\|^2\le B^2\eta^2 A^2R^2$,
the total increase of $\mathcal U$ on the unmarked steps is at
most
\[
 -\sum_{k\notin\mathcal H}\left(
       \|\Delta a_k\|^2/4+B^{-2}\sum_j\|\Delta u_{j,k}\|^2\right)
     +C\eta^2\big(\mathcal C_n+H^2 T(N_H+1)\big).
\]
The restriction $k<n$ is implicit. The additional negative
hidden term on a remainder fits the same remainder bound.

On each marked interval compare $\mathcal U-I$ directly at
both endpoints. Its absolute value is uniformly $O(\eta)$ by
the clipped envelope bounds. Use the exact imbalance identity
there and (26), allowing another copy of the hidden cost to
move to the left. Since $\sum Q=\sum\|\Delta a\|^2+\eta\mathcal C_n$,
after absorbing $C\eta\sum\|\Delta a\|^2$ for sufficiently small
steps we obtain for some $c_1>0$
\[
       I_n+c_1\sum_{k<n}
            \left(\|\Delta a_k\|^2+\sum_j\|\Delta u_{j,k}\|^2\right)
           \le C_{\rm init}+C\eta A_{\max}^2+C\eta^2\mathcal C_n .
                                                               \tag{27}
\]
The data constants in these estimates include the fixed $T$
and the other choices above. To this point no reversal or
sign condition has been used beyond the nonzero readouts.

Each individual imbalance $I_j=\|u_j\|^2-a_j^2$ is at least
$\min(0,I_{j,0})$ for $\eta B<1$ by the exact update.
For two infinitely reversing units the same-sign excursion
bound [(22) of the large-readout proof](TWO-REVERSERS-LARGE-READOUTS.md#5-iteration-and-proof-of-the-theorem)
therefore gives
\[
              \max_{k\le n}N_k^2
                 \le C_{\rm init}+C\max_{k\le n}(I_k)_+ .
\]
Apply (27) on all prefixes and absorb $C\eta A_{\max}^2$
using $A_{\max}^2\le\max N_k^2$ after one more decrease of
the step bound. Apply (27) again at the horizon using the
lower bound on $I$. This proves (2).

The argument for (2) also works for any fixed number of survivors
**all** of which reverse infinitely often. Replace the sums over
two rows by sums over the survivors, retaining $R$ as the active
union and $V=\sum_j a_j^2R_j/(A^2R)$. In particular (15) is
unchanged, joint Lipschitz bounds use Cauchy–Schwarz over rows,
and the joint separator test vector in Section 4.4 still has
norm $\sqrt2$. The historical bound sums the individual excursion
estimates over this fixed number of units before choosing the step.
The description by a larger and a smaller unit is specific to two.

If $\mathcal C_\infty<\infty$ then $N$ is bounded. Hence all
residuals have a strictly positive trajectory-dependent lower
bound. The nonempty masks and the separator give
$\|\Delta u_j\|\ge\eta |a_j| R_j/\sqrt2$.
Square summability in (2) gives $\sum A_k^2<\infty$.
[The cluster-point argument for square sums](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
then gives convergence and balance. This conclusion gives no
nullity assertion about basins of the balanced endpoints.

## 6. Order of constants

Fix $\rho$ and the data. Section 3 gives fixed positive
thresholds and a fixed lower scale $M_0$ by compactness.
Next use $H=4M_0$ to choose the constants in Section 4 and
the residual block length $T$. Then take the step sufficiently
small for the preceding arguments, (26)–(27) and the final
excursion absorption. These choices are independent of
initialization, negative depths, positive gate heights and
time. The two compactness arguments give no explicit numerical
step threshold. The obstruction left in (2) is repeated large
residual on examples exclusive to the much smaller readout,
relative to the active residual of the whole network.

An independent AI review checked the two-time comparison,
the cumulative hinge limit and renewal on the residual clock.
Run `python -B verify_o8_residual_clock.py` for 25,200
finite windows including simultaneous logistic updates.
These checks do not validate the compactness or long-time
claims by execution.
