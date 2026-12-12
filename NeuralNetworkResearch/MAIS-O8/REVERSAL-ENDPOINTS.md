# O8 — convergence and a curvature bound for infinitely reversing readouts

This proof note concerns logistic training with **one live neuron**. It uses
the actual simultaneous step, including the stipulated derivative zero at
a zero gate. It does not require convergence of masks, descent at every
step, or almost-sure avoidance of a limiting gate tie.

## Result

Fix an integer \(L\ge4\) and \(0<\varepsilon\le1\). There exists
\(\eta_0=\eta_0(L,\varepsilon)>0\) such that for every
\(0<\eta<\eta_0\) the following holds. Suppose only one neuron is
train-live at time zero, all its finite-time readouts are nonzero, and its
readout changes sign infinitely often. Then
\[
 (a_k,u_k)\longrightarrow(0,u_\infty),\qquad
 \sum_{k\ge0}a_k^2<\infty,\qquad
 \sum_i\omega_i y_i [u_\infty\cdot x_i]_+=0,
\]
\[
 \frac{\eta}{4}\sum_i\omega_i[u_\infty\cdot x_i]_+^2
 \ \ge\ \frac12,\qquad
 \|u_\infty\|^2\le \|u_0\|^2+1.                         \tag{1}
\]
The same deterministic statement applies on resetting time to any
one-live tail, with the norm bound measured from that reset. In
particular infinitely many sign changes force bounded parameters
and a vanishing readout on such a tail. The proof does not apply
to several interacting live units.

At width one with independent \(N(0,\sigma^2)\) coordinates, put
\(B=2L+1\) and let \(E\) denote eventual constancy of the strict
readout sign. For every \(\sigma>0\),
\[
 \Pr(E^c)\le
 \Pr\{\chi^2_3\ge 1/(\eta B^2\sigma^2)\}
 \le 2^{3/2}\exp[-1/(4\eta B^2\sigma^2)].               \tag{2}
\]
At \(L=4\), for **every** positive diversity, write \(P_{\rm fr}\)
for the probability of finite training death with a positive frozen
probe. Combining (2) with
[the eventual-sign verdict, Theorem 2](ALL-DIVERSITY-ORIGIN-MASKS.md)
gives the unconditional bounds
\[
 P_{\rm fr}\le\liminf_k q_\varepsilon(k)
 \le\limsup_k q_\varepsilon(k)\le P_{\rm fr}+\Pr(E^c).
                                                               \tag{3}
\]
The parameters \(m=1,\sigma,L,\eta\) are suppressed in \(q_\varepsilon\).
These bounds leave open whether the two limits agree at a fixed
positive step. Neither the compactness thresholds below nor the
infinite union defining \(P_{\rm fr}\) are evaluated numerically.

## 1. Setup and notation

The inputs are \(x_i=(1,p_i,c_i)\), \(0\le p_i\le L\),
\(1\le c_i\le L\), \(p_i\ne c_i\). The labels and weights are
\[
 y_i=\operatorname{sign}(c_i-p_i),\qquad
 \omega_i=(1-\varepsilon)\mathbf1_{\{c_i=L\}}/L+\varepsilon/L^2.
\]
There are \(N=L^2\) inputs and the weights sum to one. Set
\[
 v=(0,-1,1),\quad
 \ell=\tfrac12\min_i\omega_i,\quad r=\min_i\omega_i/(1+e).
\]
We use \(\|x_i\|\le B\), \(\|v\|=\sqrt2\), and
\(y_i v\cdot x_i\ge1\). Any train-dead neuron remains frozen and
has zero training output, regardless of its probe gate. For the one
remaining unit define
\[
 \begin{split}
 G(a,u)&=\log 2-\sum_i\omega_i\log(1+e^{-y_i a[z_i]_+}),
       \qquad z_i=u\cdot x_i,\\
 \beta_i&=\omega_i/(1+e^{y_i a[z_i]_+}),\quad
 R=\sum_{z_i>0}\beta_i,\quad h=\sum_{z_i>0}\beta_i y_i x_i,
 \quad g=u\cdot h,\\
 A&=|a|,\qquad s=\operatorname{sign}a,\qquad I=\|u\|^2-a^2 .
 \end{split}
\]
Thus \(g=\partial_aG\) and the prescribed hidden ascent direction
is \(ah\). The update and elementary estimates are
\[
 a'=a+\eta g,\qquad u'=u+\eta ah,\qquad
 \|h\|\le BR,\qquad v\cdot h\ge R,
\]
\[
 I'-I=\eta^2(A^2\|h\|^2-g^2),\qquad
 I'\ge(1-\eta^2\|h\|^2)I.                              \tag{4}
\]
An input is called correct for the current sign if \(y_i=s\) and
wrong otherwise. An active wrong input gives \(R\ge\ell\).
For \(A>0\) the correct contribution to \(sg\) is at most \(1/A\),
by \(t/(1+e^t)\le1\) for \(t\ge0\). Put
\(W=\max_{y_i\ne s}[z_i]_+\). Then
\[
 sg\le 1/A-\ell W.                                    \tag{5}
\]
A sign reversal requires an active wrong input. Infinite reversals
preclude training death. At a strict reversal the pre-step state has
\(A\le\eta B\|u\|\), so for \(\eta B<1\), (4) gives \(I\ge0\)
from that time onward.

All sums over a segment of steps \([j,k)\) use the pre-step states
\(j,\ldots,k-1\). Its final state is \(k\). In every use of a
fixed-sign segment, the pre-step signs must agree. The final update
can in principle reverse the sign.

## 2. A large readout with small wrong gates keeps its sign

We first give a displacement estimate with constants independent of
the starting hidden vector. Suppose \(M/2\le A\le M\) on a
fixed-sign segment, \(W_{\rm start}\le wM\), and \(b>0\). Put
\[
 D=\sum\eta A R,\qquad
 D_b=\sum\eta A\sum_{y_i=s,\ z_i>bM}\beta_i,\qquad
 K_1=4B^2,\quad C=\sum_{j=1}^{N+1}K_1^j.
\]
Then
\[
 D\le C\big[(b+w+\eta)M+D_b\big].                      \tag{6}
\]

Indeed the displacement \(d=u_{\rm end}-u_{\rm start}\) satisfies
\(\|d\|\ge D/\sqrt2\), by projection on \(sv\). Every prefix
displacement has norm at most \(BD\). Telescope the squared distance
from \(u_{\rm start}\). In its linear term, each active wrong input
contributes the factor \(z_i({\rm start})-z_i\le wM\).
Call the first activation of a correct input originally off an
appearance. Let \(D_{\rm prev}\) be the sum \(D\) up to, excluding,
the latest appearance step in the segment, or zero if none occurs.
Each correct input ever active on the segment started with
\(z_i({\rm start})\ge-B^2D_{\rm prev}\) by the prefix bound.
For a correct gate at most \(bM\), its linear factor
\(z_i-z_i({\rm start})\) is therefore at most
\(bM+B^2D_{\rm prev}\). For larger correct gates use \(B^2D\).
The squared-step correction is at most \(\eta B^2 M D\). Hence
\[
 D^2/2\le 2[(b+w)M+B^2D_{\rm prev}]D+2B^2D D_b+\eta B^2 M D.
\]
For \(D>0\) this gives
\(D\le K_1[(b+w+\eta)M+D_b+D_{\rm prev}]\).
Iterate on the prefix defining \(D_{\rm prev}\). Its last
appearance is strictly earlier, even if several inputs first
appeared simultaneously. There are at most \(N\) such steps, proving
(6), also immediate for \(D=0\).

For the next estimates set
\[
 \delta=1/(48 C),\qquad U=1+2B^2 C,\qquad
 b=\rho=\delta/(4U),\qquad c=\ell\rho/2.
\]
Take \(M_0\ge1\) so large that
\[
 e^{-b M_0^2/2}\le\ell/(2C),\qquad
 2/(\ell M_0^2)\le\rho/2.
\]
Use
\[
 0<\eta\le\min\{1,\rho/(2B^2),\delta/[4U(1+B^2)]\}.     \tag{7}
\]
Consider a segment as in (6), now with \(M\ge M_0\) and
\(W_{\rm start}\le\rho M\). At the start of each uninterrupted
wrong-active stretch, \(W\le(\rho+B^2\eta)M\). This follows at
an entry from the one-step bound \(|\Delta z_i|\le\eta B^2 M\).
On each prefix of the stretch,
\(D_b\le e^{-bM^2/2}D/\ell\), so (6) implies
\(D\le2C[b+\rho+(1+B^2)\eta]M\). Using the displacement bound from
the start of the stretch gives, at every pre-step state of the
whole segment,
\[
 W\le U[b+\rho+(1+B^2)\eta]M\le\delta M .
\]
Now apply (6) to the whole segment with threshold \(1\) in place
of \(b\). The correct gates above \(M\) contribute at least \(D_1\)
to the signed readout change, and the wrong contributions cost at
most \(2\delta D\). Consequently
\[
 s(a_{\rm end}-a_{\rm start})
 \ge D_1-2\delta D\ge D_1-2\delta C[(1+\rho+\eta)M+D_1]
 \ge -M/8.                                            \tag{8}
\]

**Large-readout lemma.** If \(A_0\ge M_0\) and
\(W_0\le\rho A_0\), the readout keeps its initial sign and
\(sa_k\ge A_0/2\) forever.

Otherwise take the first state violating the signed lower bound,
and choose a largest readout magnitude \(M\) strictly before it.
Take the first occurrence of that peak. If it occurs after time
zero, the preceding signed increment is nonnegative. By (5),
the wrong gates just before the peak are at most
\(2/(\ell A_0)\), so at the peak \(W\le 2/(\ell A_0)+\eta B^2M
\le\rho M\). For a peak at zero the bound is given. Starting at
the peak, stop at the first state with signed readout below \(M/2\),
which exists by the proposed violation. Inequality (8) contradicts
this decrease.

On an infinitely reversing trajectory every state with \(A\ge M_0\)
therefore satisfies
\[
 W>\rho A,\qquad sg\le-c A.                            \tag{9}
\]
Call such states high and the others low. On a run of consecutive
high states of the same sign starting at magnitude \(H_0\), the
magnitudes decrease geometrically with factor at most \(1-c\eta\)
between consecutive states of the run. Thus
\[
 \sum_{\rm run}\eta^2 A^2\|h\|^2\le (B^2/c)\eta H_0^2. \tag{10}
\]
Every entrance to a run after time zero has
\[
 (\Delta a_{\rm entry})^2\ge H_0^2/4.                  \tag{11}
\]
For a reversal this is immediate. For an entrance from a low state
of the same sign, the preceding wrong gate maximum was at least
\(\rho H_0-\eta B^2 A_{\rm prev}\ge\rho H_0/2\).
The signed readout increased, so (5) gives
\(A_{\rm prev}\le2/(\ell\rho H_0)\le H_0/2\).
This also accounts for transitions between two high states with
different signs, which start distinct runs.

## 3. A potential for bounded readouts

We need bounds uniform in all hidden vectors, even when a single
scalar readout step overshoots because the active gates are large.
Use the regularized scalar maximum
\[
 \lambda=\eta^{-1/2},\qquad
 P(a,u)=\max_{b\in\mathbb R}\{G(b,u)-\lambda(b-a)^2/2\},
 \qquad V=I-K\eta(P+\mu a^2).
\]
Here \(b\) is a free scalar. Set
\[
 d=r\sqrt\ell/16,\qquad p_0=1/(4\sqrt2 B),\qquad J_0=2B^2+1.
\]
Choose \(K\ge1\) large enough for
\[
 Kr^2/8>J_0+4d^2K/\ell,\qquad
 2d\sqrt K\,p_0/M_0^2>J_0,\qquad \mu=d/\sqrt K.
                                                               \tag{12}
\]
In (12) the last equality defines \(\mu\).
Such \(K\) exists since \(4d^2/\ell<r^2/8\).
Assume also
\[
 K\sqrt\eta\le1/4,\qquad 8K^2 B^2\eta\le1.             \tag{13}
\]

Taking \(b=0\) and bounding \(G\) by \(\log2\) give
\[
 -\lambda a^2/2\le P(a,u)\le\log 2.                    \tag{14}
\]
Strict concavity of the regularized objective gives a unique
maximizer \(\hat b\). Its stationarity and concavity of \(G\) in
the scalar imply
\[
 (\hat b-a)g\ge0,\qquad |\hat b-a|\le |g|/\lambda .
\]
Write \(J=G(a,u')-G(a,u)\) for the gain holding the old readout
fixed. The derivative in \(b\) of
\(b/(1+\exp(y b z))\) has absolute value at most \(1+1/e<2\).
Along the hidden line segment from \(u\) to \(u'\), this yields a
bound \(2B|\hat b-a|\) on the difference of hidden gradients with
these two scalar readouts. Integrate along the segment, splitting at
finitely many changes of gates. A gate zero throughout contributes
zero to both directional derivatives. In particular
\[
 |J|\le\eta B^2 A^2 R.
\]
Evaluate the new envelope at \(\hat b\). The change of quadratic
penalty contributes
\(\lambda(\hat b-a)\eta g-\lambda\eta^2g^2/2\). We obtain
\[
 P'-P\ge J-2B^2\eta A R |g|/\lambda-\lambda\eta^2g^2/2.
\]
Use (4) and retain \(2K\mu ag\) from the change of the added square,
discarding its nonnegative \(K\mu\eta g^2\) term. The mixed cost is
bounded by
\(2KB^2\sqrt\eta\, A R |g|\le g^2/8+8K^2B^4\eta A^2R^2\).
Consequently
\[
 \frac{V-V'}{\eta^2}\ge
 3g^2/4-2B^2 A^2 R^2+KJ/\eta+2K\mu ag .                \tag{15}
\]
A convenient one-step consequence valid for any value of \(A\) is
\[
 \frac{V-V'}{\eta^2}\ge g^2/2-C_2 A^2 R,\qquad
 C_2=2B^2+KB^2+4K^2\mu^2/\ell .                         \tag{16}
\]
Indeed \(ag<0\) implies \(R\ge\ell\), and
\(2K\mu A|g|\le g^2/4+4K^2\mu^2 A^2\).

### 3.1. Block inequality

There exist an integer \(T\ge1\) and \(\eta_b>0\), depending only
on the data and the constants already chosen, such that, for every
\(0<\eta<\eta_b\) obeying (7), (13), every live segment with
\(A\le M_0\) at all pre-step states and
\(T\le S=\sum R\le T+1\) satisfies
\[
 V_{\rm start}-V_{\rm end}\ge
 \eta^2\sum(g^2/4+A^2 R^2).                             \tag{17}
\]
No assumption on the readout signs within the segment is needed.

Suppose otherwise. There would be bad segments with \(T\to\infty\)
and \(\eta T\to0\), by choosing a sufficiently small violating step
for each integer \(T\). Write \(M=\max A\le M_0\) over the pre-step
states of a bad segment. If \(M=0\), then every hidden step and
\(J\) vanish, and (15) proves (17). We may assume \(M>0\).
Failure and (15) give
\[
 \tfrac12\sum g^2+K\sum J/\eta+2K\mu\sum ag
 <J_0\sum A^2 R^2\le J_0 M^2 S.                         \tag{18}
\]
By the bound on \(|J|\) and the negative-term estimate in (16),
\[
 \tfrac14\sum g^2+2K\mu\sum(ag)_+
 \le (J_0+KB^2+4K^2\mu^2/\ell)M^2 S.
\]
The sum of \((ag)_-\) is also \(O(M^2 S)\), by the same
negative-term estimate. All \(O\)-constants hereafter are fixed
by the data and the displayed choices, independently of the
segments. Since \(|\Delta(a^2)|\le2\eta|ag|+\eta^2g^2\),
\(A/M\to1\) uniformly, including the final state. The bound
\(\max|\Delta a|/M=O(\eta\sqrt S)=o(1)\) then implies a constant
sign on each bad segment. Pass to a subsequence with common sign
\(s\).

### 3.2. The normalized hidden paths and the limiting gain

Divide a time interval of length one into intervals of lengths
\(R_k/S\). On this partition linearly interpolate
\[
 \theta_k=\frac{u_k-u_{\rm start}}{\eta M S}.
\]
The velocity on step \(k\) is \(s(A_k/M)h_k/R_k\), bounded by
\(B\), with \(sv\)-projection at least \(A_k/M\). Uniform
subsequence convergence gives an absolutely continuous path
\(\theta\) with
\[
 sv\cdot\dot\theta\ge1,\qquad
 1/\sqrt2\le\|\dot\theta\|\le B\quad\text{a.e.}           \tag{19}
\]
For the lower bound, integrate the projection inequality on any
fixed interval and take its limit.

Pass to subsequences for each
\(\gamma_i=z_i({\rm start})/(\eta M S)\) in the extended real
line and for each initial residual \(\beta_i({\rm start})\) in
\([0,\omega_i]\). Denote their limits by \(\bar\gamma_i,b_i\).
The residual factors on the entire segment converge uniformly to
\(b_i\), including evaluation along each hidden step with its old
readout. Indeed the change of hidden gates at fixed readout costs
at most \(B^2\eta M^2 S/4=o(1)\) in a sigmoid by its Lipschitz
bound. At a fixed gate, variations in the same-sign readout cost
at most \(e^{-1}|\Delta\log A|\), using
\(|t|e^{|t|}/(1+e^{|t|})^2\le1/e\). The uniform ratio bound
\(A/M\to1\) applies even if the initial hidden coordinates diverge.

Define
\[
 \psi_\gamma(q)=[\gamma+q]_+-[\gamma]_+
\]
for finite \(\gamma\), with \(\psi_{+\infty}(q)=q\) and
\(\psi_{-\infty}(q)=0\). Put
\[
 F(\theta)=\sum_i s y_i b_i\,\psi_{\bar\gamma_i}(x_i\cdot\theta).
\]
Then
\[
 \frac{\sum J}{\eta M^2 S}\ \longrightarrow\
 F(\theta(1))-F(\theta(0)).                             \tag{20}
\]
To see this, integrate each \(J\) along its hidden step. Replace the
readout by \(sM\) and all residual factors by \(b_i\). The error
divided by \(\eta M^2 S\) is \(o(1)\), since the total hidden path
length is at most \(B\eta M S\) and the coefficient errors are
uniformly \(o(M)\). The resulting changes of ReLUs telescope, and
the shifted ReLU differences converge uniformly on the bounded
normalized paths. This argument only approximates the factors,
leaving the actual gates unchanged during the integration.

### 3.3. A lower bound for the limiting gain, including vanishing residuals

On each time subinterval mark the pre-step mask \(\mathcal M\)
and whether \(R<r\) (a light step). Pass to weak limits of these
finitely many joint indicator functions, obtaining measurable
nonnegative proportions summing to one almost everywhere. One
justification is to take uniform subsequence limits of the primitives
of all the indicators and then differentiate. The primitives are
1-Lipschitz. This also gives weak convergence against every
integrable test function by approximation with step functions.
Take limits the same way for each indicator multiplied by the
bounded normalized velocity. Those limiting vector fields have
norm at most \(B\) times the corresponding limiting proportion,
and sum to \(\dot\theta\). Write \(p(t)\) for the total limiting
light proportion.

At almost every \(t\) define the strict and tied sets by the signs
of \(\bar\gamma_i+x_i\cdot\theta(t)\), with the natural convention
for infinite offsets. Every mask of positive limiting proportion
contains all strict positives and excludes all strict negatives.
Indeed this holds eventually on each compact subinterval of a
strict sign region by uniform convergence and vanishing mesh.
For a tied input \(x_i\cdot\dot\theta(t)=0\) almost everywhere on
its tie set, by the level-set derivative property of absolutely
continuous functions. Let \(\Pi\) be the orthogonal projection
onto the common perpendicular space of the tied inputs at \(t\).
With
\[
 w=\Pi\sum_{i\ {\rm strict\ positive}}s y_i b_i x_i
\]
we have \(\Pi\dot\theta=\dot\theta\) and
\((F\circ\theta)'=w\cdot\dot\theta\). For any occupied mask,
\[
 h_{\mathcal M}=\sum_{i\in\mathcal M}s y_i b_i x_i,\qquad
 r_{\mathcal M}=\sum_{i\in\mathcal M} b_i,\qquad
 \Pi h_{\mathcal M}=w.
\]
When \(r_{\mathcal M}>0\), uniform residual convergence implies that
the limiting velocity field for this mask and either light/heavy
category is its proportion times \(h_{\mathcal M}/r_{\mathcal M}\).
When \(r_{\mathcal M}=0\), the mask can occur in the limit only as
light, and we use just the bound \(B\) on its normalized velocity.

If \(w\ne0\), all occupied \(r_{\mathcal M}>0\), and the projected
velocities average to \(w\) times an average of reciprocals at
least one. If \(w=0\), the gain derivative is zero. For the upper
bound on speed, all heavy proportions have \(r_{\mathcal M}\ge r\)
and all light contributions have speed at most \(B\). Hence
\[
 (F\circ\theta)'\ge\|w\|^2,\qquad
 1/\sqrt2\le\|\dot\theta\|\le\|w\|/r+B p(t)
 \quad\text{a.e.}                                      \tag{21}
\]
In particular the gain in (20) is nonnegative. When
\(\int_0^1 p\le p_0\), (21) and Cauchy–Schwarz give a gain of at
least \(r^2/8\).

### 3.4. Contradiction for the bad segments

Pass to a subsequence of one of the following two types.

* **Some wrong gate is active at every step of the segment with
  the same index throughout.** Here \(R\ge\ell>r\) throughout
  and \(p=0\). The inequality
  \(2K\mu ag\ge-g^2/4-4d^2 K A^2\) costs at most
  \(4d^2K\) per step after division by \(M^2\), before time
  normalization. Since the step count is at most \(S/\ell\),
  the corresponding total normalized cost is at most
  \(4d^2K/\ell=Kr^2/64\).
  The left side of (18) divided by \(M^2 S\) has lower limit
  at least \(Kr^2/8-4d^2K/\ell>J_0\).

* **Each wrong gate is off at least once on the segment.**
  Each active wrong gate has magnitude at most \(B^2\eta M S\).
  Thus its aggregate negative contribution to \(\sum ag/(M^2 S)\)
  is \(O(\eta S)=o(1)\). At a light step each active input is
  correct and has \(Az_i>1\), by the definition of \(r\).
  Such a step contributes \(ag\ge R\). It follows that
  \(\liminf\sum ag/(M^2 S)\ge\int p/M_0^2\). If
  \(\int p\le p_0\), (20)–(21) contradict (18) by the first
  inequality in (12). Otherwise the light contribution alone
  contradicts (18) by its second inequality.

This proves (17). The use of the residual-based time partition
accounts for arbitrarily many steps at very small residuals.

## 4. Combining the high and low estimates

Fix \(T,\eta_b\) as in (17). In addition to (7), (13),
\(\eta<\eta_b\) and \(\eta B<1\), require
\[
 \begin{split}
 \frac{B^2}{c}\eta+\eta^2 B^2+
 K\eta\big(\log2/M_0^2+\mu\big)+K\sqrt\eta/2+
 C_2\eta^2 T&\le1/8,\\
 K\sqrt\eta\, M_0^2/2&\le1.
 \end{split}                                           \tag{22}
\]
These restrictions are compatible since all constants are fixed.

Suppose the trajectory reverses infinitely often. No terminal
infinite stretch consisting entirely of high states can occur.
Indeed every same-sign high run in it would be finite. Summing (4)
through any finite list of full successive runs, keep (10) for all
runs and (11) for every entrance after the first. The result for
\(I\) at the state just after the last run is bounded above by its
initial value plus \((B^2/c)\eta H_{\rm first}^2\), less at least
\(H_0^2/8\) per subsequent run, where \(H_0\) is that run's starting
magnitude. Each entrance is counted at its preceding step. Since
each \(H_0\ge M_0\), this contradicts \(I\ge0\) on the tail.

There is therefore a first low state. If the initial state is high,
the same sum over that finite initial high stretch shows that the
first low state's \(I\) is at most
\[
 \|u_0\|^2-a_0^2+(B^2/c)\eta a_0^2\le\|u_0\|^2 .
\]
Its \(V\) is then at most \(\|u_0\|^2+1\) by (14), (22).
If the initial state is low, (14), (13) give
\(V_0\le\|u_0\|^2-a_0^2+K\sqrt\eta\,a_0^2/2\le\|u_0\|^2\).

For each consecutive stretch of low states, first consider the steps
with **both** states low. Starting at its first state form successive
complete blocks by stopping at the first crossing of cumulative \(R\)
at least \(T\). Each has \(T\le S\le T+1\), so (17) applies.
Any remaining finite prefix up to the last low state has
\(\sum R<T\). By (16) its possible increase of \(V\) is at most
\(C_2\eta^2 M_0^2 T\).

If the next state is high, include the low-to-high step and all
following high steps through the first return to a low state. Let
\(H_j\) denote the starting magnitudes of the successive same-sign
high runs in this stretch. By (4), (10), (11),
\[
 \Delta I\le\eta^2 B^2 M_0^2+
      [(B^2/c)\eta-1/4]\sum_j H_j^2 .
\]
Both endpoints are low, so (14) gives
\[
 \Delta V\le\Delta I+
 K\eta\big(\log2+\mu M_0^2+\lambda M_0^2/2\big).
\]
After adding the preceding incomplete low prefix, (22) and
\(\sum_j H_j^2\ge M_0^2\) show a decrease of at least
\(\sum_j H_j^2/8\). This grouping only uses envelope bounds at
the two low endpoints.

At all low states,
\(V\ge\|u\|^2-M_0^2-K\eta(\log2+\mu M_0^2)\).
Complete blocks and the groups just described have nonnegative
decrease. Infinitely many high entrances would violate this lower
bound. On the eventual low tail the sum of \(R\) diverges because
each reversal requires \(R\ge\ell\). There are therefore infinitely
many complete blocks covering that tail. Their boundary states have
\(V\le\|u_0\|^2+1\), so the hidden vectors there are bounded.
The displacement within each block is at most \(\eta B M_0(T+1)\).
Thus the whole trajectory is bounded and by (17),
\[
 \sum_k (g_k^2+A_k^2 R_k^2)<\infty.
\]
Every state is live, and bounded parameters bound all residual
factors below by a strictly positive trajectory-dependent constant.
Consequently \(\sum_k a_k^2<\infty\) and \(a_k,g_k\to0\).

## 5. Convergence without stabilization of masks

Set
\[
 H(u)=\tfrac12\sum_i\omega_i y_i[u\cdot x_i]_+ .
\]
Since \(u_k\) is bounded and \(a_k\to0\), we have
\(g_k-H(u_k)\to0\). All cluster points therefore satisfy \(H=0\).
The hidden increments tend to zero.

Choose a cluster point \(u_*\) with the fewest training ties.
In a sufficiently small closed ball centered at \(u_*\), the
strictly active and strictly inactive gates there retain their
strict signs. Every cluster point in the ball has all the same
ties as \(u_*\), by minimality. Let \(\mathcal T\) and \(\mathcal A\)
be the tied and strictly active index sets at \(u_*\). Put
\[
 S_*=\left\{w:\ w\cdot x_i=0\ (i\in\mathcal T),\quad
 w\cdot\sum_{i\in\mathcal A}\omega_i y_i x_i=0\right\}.
\]
Every cluster point in the ball belongs to this subspace. For any
step starting in the ball the projection of \(h_k\) onto \(S_*\)
is \(O(|a_k|)\). In fact the tied-feature terms project to zero,
and on \(\mathcal A\) the residuals differ from \(\omega_i/2\)
by \(O(|a_k|)\) uniformly by boundedness. Thus the projected hidden
increments of steps starting there are absolutely summable, by
\(\sum a_k^2<\infty\).

If there were arbitrarily late exits from a smaller concentric
ball after visits tending to \(u_*\), take the first exit on each
such excursion. The vanishing increments yield a cluster point on
the smaller sphere. Its projection onto \(S_*\) equals that of
\(u_*\) by summability. Both points belong to \(S_*\), an
impossibility. Applying this at arbitrarily small radii proves
\(u_k\to u_\infty=u_*\).

At the limit \(G(0,u_\infty)=0\) and \(H(u_\infty)=0\), so the
maximizing scalar in \(P(0,u_\infty)\) is zero by concavity.
Furthermore
\[
 G(a,u)\le P(a,u)\le G(a,u)+g^2/(2\lambda)
\]
by the tangent inequality for the scalar concave function. Thus
\(P(a_k,u_k)\to0\) and \(V_k\to\|u_\infty\|^2\). The bound on \(V\)
at complete block boundaries gives the norm bound in (1).

## 6. Infinite reversals need a large limiting scalar curvature

We need a fixed-sign estimate for the piecewise-linear function
\(H\). The estimate applies to any live segment with constant strict
pre-step sign \(s\), irrespective of what follows. There exist
\(\delta_h>0\) and an integer \(T_h\ge1\), depending only on the
data, such that whenever all \(|a_k|[z_i(k)]_+\le\delta_h\) on this
segment,
\[
 s(H(u_{\rm end})-H(u_{\rm start}))
 \ge c_h\eta\sum A-C_h\eta\max A,\qquad
 c_h=\ell^2/16,\qquad C_h=(B^2+c_h)T_h.                  \tag{23}
\]

First consider segments with \(\sum A/\max A\ge T_h\). For some
\(\delta_h,T_h\), these satisfy (23) without its second term.
Otherwise one could take a sequence with maximum active logit
magnitude tending to zero and \(\sum A/\max A\to\infty\) on
which the normalized gain is below \(c_h\). Normalize displacement
by \(\eta\sum A\), and interpolate with interval lengths
\(A_k/\sum A\). The velocities are \(s h_k\), uniformly bounded
by \(B\), and all residual factors converge uniformly to
\(\omega_i/2\). Their signed separator projections are eventually
at least \(\ell/2\), by liveness. As in Section 3.2, extract a
uniform limiting path \(\theta\) with speed at least
\(\ell/(2\sqrt2)\), and limiting initial offsets in the extended
reals, now scaled by \(\eta\sum A\). The normalized signed change
of \(H\) is exactly the change of a shifted ReLU sum with
coefficients \(s y_i\omega_i/2\), converging to the corresponding
limiting change. As in Section 3.3 the occupied limiting gradients
have common projection \(w\) tangent to all ties. Here velocities
equal those gradients directly. Their average is \(\dot\theta\),
itself tangent, so \(w=\dot\theta\) almost everywhere. The limiting
gain is the integral of \(\|\dot\theta\|^2\), at least
\(\ell^2/8\), a contradiction. On shorter segments use that \(H\)
is \(B\)-Lipschitz and \(\|\Delta u\|\le\eta B A\). This gives
(23) with the stated \(C_h\).

For the trajectory of Section 5 the hypothesis on logits is now
automatic on a tail. Write the scalar step exactly as
\[
 a_{k+1}=(1-Q_k)a_k+\eta H(u_k),\qquad
 Q_k=\eta\sum_i\omega_i[z_i(k)]_+^2
 \int_0^1\frac{\exp(t y_i a_k[z_i(k)]_+)}
 {(1+\exp(t y_i a_k[z_i(k)]_+))^2}\,dt.
\]
This follows by the fundamental theorem of calculus in the scalar.
Thus \(Q_k\ge0\) and
\(Q_k\to Q_\infty=\eta\sum_i\omega_i[u_\infty\cdot x_i]_+^2/4\).
Suppose \(Q_\infty<1/2\). On a tail \(Q_k\le3/4\).
Set
\[
 C_3=C_h/c_h,\qquad C_4=C_h+B^2 C_3.
\]
Require
\[
 \eta^2 B^2\le1/4,\qquad
 C_h^2\eta^4+2C_4(C_3+1)\eta^2<1.                       \tag{24}
\]

Take a complete excursion on that tail, with fixed sign \(s\) on
the states \(n,\ldots,m\), and opposite sign at \(n-1,m+1\).
Put \(M=\max_{n\le k\le m}A_k\). The step into the excursion gives
\[
 sH(u_n)\ge
 [A_n+(1-Q_{n-1})A_{n-1}]/\eta-\eta B^2 A_{n-1}
 \ge A_n/\eta>0.
\]
At the last pre-reversal state \(sH(u_m)<0\). This already excludes
\(n=m\). Apply (23) to steps \(n,\ldots,m-1\). It gives
\[
 \sum_{k=n}^{m-1}A_k\le C_3 M,\qquad
 sH(u_n)\le C_h\eta M,\qquad
 \max_{n\le k\le m}sH(u_k)\le C_4\eta M.
\]
The last inequality uses the Lipschitz bound along the segment.
Hence \(A_n\le C_h\eta^2 M\) and every positive magnitude increment
through state \(m\) is at most \(C_4\eta^2 M\). Summing the positive
increments of \(A^2\) up to a maximizing state gives
\[
 M^2\le C_h^2\eta^4M^2+
 2C_4\eta^2M\sum_{k=n}^{m-1}A_{k+1}
 \le [C_h^2\eta^4+2C_4(C_3+1)\eta^2]M^2 .
\]
This contradicts (24). Thus \(Q_\infty\ge1/2\), proving (1).

## 7. Quantifiers and probability

Fix the data first. Choose the constants of Section 2, then those
of Section 3, then \(T,\eta_b\) of (17) and
\(\delta_h,T_h\) of (23). Choose \(\eta_0>0\) so that every
\(0<\eta<\eta_0\) satisfies (7), (13), (22), (24),
\(\eta B<1\), \(\eta<\eta_b\), and
\(\eta\le1/(512 B^3)\). The last restriction includes the step
range for the external eventual-sign verdict used in (3). Only
the two compactness estimates are nonquantitative. None of these
choices depends on the initialization or on \(\sigma\).

For completeness, finite-time zero readouts and gate ties are null
under the Gaussian initialization. On each fixed-mask chamber the
extension of one step is real analytic, replacing a selected gate
by its linear form and an unselected gate by zero. Along
\(a=t,\ u=t v\), all selected signed margins grow at least as
\(t^2\). The Hessian of the extended loss tends to zero, so the
update Jacobian determinant tends to one. Its zero set is null by
analyticity. Off that set the local inverse function theorem and
a countable cover preserve absolute continuity. The finite family
of chambers and their null boundaries therefore preserve absolute
continuity at each finite step by induction. The countable union
of the zero-readout and gate events is null.

From (1), \(2/(\eta B^2)\le\|u_\infty\|^2\le\|u_0\|^2+1\).
In particular \(\|u_0\|^2\ge1/(\eta B^2)\) since \(\eta B^2\le1\).
At width one the ratio \(\|u_0\|^2/\sigma^2\) has the chi-square
law with three degrees of freedom. Markov's inequality applied to
its exponential at parameter \(1/4\) proves (2). On \(E\) the
restricted positive-probe probability tends to \(P_{\rm fr}\)
at length four by the linked theorem. At every time the remaining
probability is between zero and \(\Pr(E^c)\), proving (3).
A finite-death event has a nonzero constant readout almost surely,
so there is no omitted death contribution on the complement of \(E\).

A one-live tail reached after training a wider network need not
have a Gaussian state at the reset. The probability bound (2) is
for the initial width-one Gaussian law. The unresolved case for
that law consists of convergent, infinitely reversing trajectories
with large limiting scalar curvature. The argument establishes no
positive mass or zero mass for this case.
