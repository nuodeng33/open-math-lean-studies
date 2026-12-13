# O8 — expansion between trajectories at a dominant gate scale

Work at width two, \(L\ge4\), positive diversity and a fixed
\(\eta>0\). The step need not tend to zero. The inputs are
\(x_i=(1,p_i,c_i)\) with \(0\le p_i\le L,\ 1\le c_i\le L\),
\(p_i\ne c_i\), and \(y_i=\operatorname{sgn}(c_i-p_i)\).
There are \(L^2\) inputs with positive weights \(\omega_i\)
summing to one. Write \(B=2L+1\) and \(v=(0,-1,1)\), so
\[
 \|x_i\|\le B,\qquad 1\le x_i\cdot x_q\le B^2,\qquad
 y_i v\cdot x_i\ge1 .
\]
Use the actual simultaneous dynamics at the parameter vector
\(\theta=((a_r,u_r))_{r=1,2}\). Set
\[
 \begin{aligned}
 U_{ri}&=u_r\cdot x_i,\quad z_{ri}=[U_{ri}]_+,\quad Z_r=\max_i z_{ri},
    \quad m_i=y_i\sum_r a_r z_{ri},\\
 \beta_i&=\frac{\omega_i}{1+\exp(m_i)},\qquad
 H_i=\beta_i(1-\beta_i/\omega_i),\\
 g_r&=\sum_i y_i\beta_i z_{ri},\qquad
 h_r=\sum_{i:U_{ri}>0}y_i\beta_i x_i,\qquad
 R_r=\sum_{i:U_{ri}>0}\beta_i,\\
 a_r'&=a_r+\eta g_r,\qquad u_r'=u_r+\eta a_r h_r .
 \end{aligned}
\]
The norm is Euclidean. We use an absolutely continuous initial
law, in particular the original Gaussian law. We may exclude
finite gate ties and zero readouts by
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md#1-actual-update-and-initialization-regularity).

## 1. Two null events

Choose a fixed row \(l\), and let \(j=3-l\). Define
\[
 K=K(\theta)=\max_i H_i z_{li},\qquad
 C_0=16B,\qquad \epsilon=\frac{1}{512 C_0}.
\]
Here \(\epsilon\) is a comparison tolerance, separate from
the positive diversity parameter. We test whether
\[
 |g_l|+|a_l|+
 \left(\sum_i\beta_i\left(
     [z_{ji}-\epsilon z_{li}]_+^2+
           a_j^2\mathbf1_{\{U_{ji}>0\}}\right)\right)^{1/2}
                                      \le\epsilon K.          \tag{A}
\]

**Theorem 1.** There is a finite threshold \(K_0=K_0(L,\eta)\)
such that the event of satisfying (A) and \(K\ge K_0\) at
every sufficiently late vertex has probability zero. The
readouts can change sign and the masks can change arbitrarily.
The distinguished readout coordinate \(l\) is fixed on this
tail. Section 3 also gives a finite-length fiber estimate.

The argument extends the tangent calculation in
[balance expansion](BALANCE-EXPANSION.md#1-curvature-from-the-exclusive-mistake)
to differences of two states. No common bound on their
logits, activation heights or ratio of \(K\)'s is imposed.
Section 4 relates (A) to that calculation.

**Theorem 2.** Write \(P=Z_l\). With probability one, if
the readout of row \(l\) changes sign infinitely often,
the trajectory cannot satisfy
\[
 \begin{gathered}
 P\longrightarrow\infty,\qquad
 |a_l|+|a_j|+Z_j=O(P^{1-\sigma}),\qquad
 |a_j| Z_j\le C+h\log P,\\
                  0\le 2h<\sigma\le1 .                      \tag{B}
 \end{gathered}
\]
The constants may depend on the trajectory. This includes
the range \(3h<\sigma\). For bounded \(|a_j|Z_j\) it also
suffices that \(|a_l|+|a_j|+Z_j=o(P)\). In particular
bounded readouts and a bounded partner activation maximum
preclude \(Z_l\to\infty\) almost surely on this reversal
event, for any fixed step. Neither theorem imposes fixed
training masks. The proof of Theorem 2 uses the next
reversal, however late, and does not assume the partner
also reverses.

## 2. Comparing two states

Use superscripts \(0,1\) for two pre-step states with the
same activation bits at all training inputs. A bar denotes
their arithmetic mean and \(\Delta\) in this section denotes
state 1 minus state 0. Write \(\theta_\perp\) for the other
seven coordinates besides \(a_l\). Suppose both states
satisfy (A) with \(K>0\), and
\[
    \|\Delta\theta_\perp\|\le|\Delta a_l|=d .
\]
If \(d=0\) the states coincide. Otherwise exchange them if
necessary so \(\Delta a_l=d>0\). Set
\(K_*=\max(K^0,K^1)\), where \(K^r=K(\theta^r)\).
By (A), \(d\le2\epsilon K_*\). Use \(b_{ri}\) for
the common activity bit for row \(r\) at input \(i\).
In particular \(\Delta z_{ri}=b_{ri} x_i\cdot\Delta u_r\).

Define
\[
 D_i=[\bar z_{ji}-\epsilon\bar z_{li}]_+
              +B(|\bar a_l|+b_{ji}|\bar a_j|).
\]
The exact product difference formula gives
\[
 \left|y_i\Delta m_i-d\bar z_{li}\right|
       \le d(\epsilon\bar z_{li}+D_i),\qquad
 \left(\sum_i(\beta_i^0+\beta_i^1)D_i^2\right)^{1/2}
       \le C_0\epsilon K_* .                                 \tag{1}
\]
For the second inequality, evaluate the formula for \(D_i\)
at one endpoint in place of the means. Its weighted norm
with that endpoint's \(\beta\)'s is at most
\((1+2B)\epsilon K_*\) by (A) and \(\sum_i\beta_i\le1\).
Replacing those endpoint values by the means changes the
formula pointwise by at most \(2Bd\), using the rectifier
Lipschitz bound. This costs at most \(4B\epsilon K_*\)
in that weighted norm. Combine the two norms in squares
to obtain (1).

### A large curvature term survives the secant

For each input put \(T_i=y_i(\beta_i^0-\beta_i^1)\bar z_{li}\).
The sign of \(y_i(\beta_i^0-\beta_i^1)\) is the sign
of \(y_i\Delta m_i\). Thus \(T_i<0\) requires
\(\bar z_{li}\le2D_i\). By (1) and Cauchy–Schwarz,
\[
     \sum_i[-T_i]_+\le 2\sqrt2 C_0\epsilon K_* .
\]
Moreover
\[
 g_l^0-g_l^1=\sum_i T_i-\sum_i y_i\bar\beta_i\Delta z_{li}.
\]
The last sum has absolute value at most \(Bd\), while
each endpoint gradient is at most \(\epsilon K_*\)
in absolute value. In particular
\[
                         \sum_i[T_i]_+\le4C_0\epsilon K_* .   \tag{2}
\]

Choose an endpoint \(*\) and input \(i_*\) attaining
\(K_*=H_{i_*}^* z_{li_*}^*\). In the next estimates
suppress this input index and write \(z^*=z_{li_*}^*\).
Since \(H^*\le\beta^*\le1\), we have \(z^*\ge K_*\).
Consequently
\[
 \bar z_l\ge z^*/2,\qquad
 D\le C_0\epsilon K_*/\sqrt{\beta^*}
     \le C_0\epsilon z^* .
\]
Equation (1) gives \(y\Delta m\ge d\bar z_l/2>0\)
since \((1+2C_0)\epsilon<1/2\).

For the scalar logistic function, \(H(m)=-\beta'(m)>0\)
and \(|(\log H)'|\le1\). Integrate along the margin
interval for a length \(\min(1,|\Delta m|)\) starting
at the chosen endpoint. With \(\mathrm e=\exp(1)\),
\[
  T_{i_*}=\bar z_l|\beta^0-\beta^1|
      \ge \frac{K_*}{2\mathrm e}\min(1,|\Delta m|).
\]
By (2), \(\min(1,|\Delta m|)\le8\mathrm e C_0\epsilon<1\).
Thus the whole margin interval at this input has length
less than one. In particular the opposite endpoint has
curvature at least \(H^*/\mathrm e\) and height at least
\(z^*-Bd\ge(1-2B\epsilon)z^*\). We have proved, even
when the maximizing input differs between endpoints,
\[
       \min(K^0,K^1)\ge (1-2B\epsilon)K_*/\mathrm e .          \tag{3}
\]

### The full update difference

Let \(\kappa_i=(\beta_i^0-\beta_i^1)/\Delta m_i\)
when \(\Delta m_i\ne0\), and take \(\kappa_i=H_i^0\)
otherwise. These are positive and at most
\(\beta_i^0+\beta_i^1\), by \(H_i\le\beta_i\) and
monotonicity. At \(i_*\) we have
\(\kappa_{i_*}\ge H_{i_*}^*/\mathrm e\). Hence
\[
 \Lambda=\sum_i\kappa_i\bar z_{li}^2
       \ge \frac{H_{i_*}^*(z^*)^2}{4\mathrm e}
       \ge \frac{K_*^2}{4\mathrm e}.                          \tag{4}
\]
The last step uses \(H_{i_*}^*\le1\).

Within the common mask, view \(m_i\) as its bilinear
extension and let \(q_i=\nabla m_i(\bar\theta)\).
Then \(\Delta m_i=q_i\cdot\Delta\theta\) exactly.
Writing the simultaneous update as
\(\theta'=\theta+\eta\sum_i\beta_i\nabla m_i(\theta)\)
and taking the difference yields
\[
   \Delta\theta'=(I-\eta G+\eta J)\Delta\theta,\quad
   G=\sum_i\kappa_i q_iq_i^\top,\quad
   J=\sum_i\bar\beta_i\nabla^2 m_i,\quad \|J\|\le B .          \tag{5}
\]
The Hessian of one bilinear margin has separate
readout-hidden blocks for each row, each of norm at
most \(B\). This proves the bound on \(J\).

The distinguished diagonal entry of \(G\) is \(\Lambda\).
We have \(\|(q_i)_\perp\|\le\epsilon\bar z_{li}+D_i\).
Using (1), (4) and the triangle inequality in the
\(\kappa\)-weighted norm,
\[
 \sqrt{\operatorname{tr}G_{\perp\perp}}
    \le \epsilon\sqrt\Lambda+C_0\epsilon K_*
    \le \Gamma\sqrt\Lambda,\qquad
       \Gamma=(1+2\sqrt{\mathrm e}C_0)\epsilon<1/64 .
\]
Thus \(\|G_{\perp\perp}\|\le\Gamma^2\Lambda\) and
\(\|G_{l\perp}\|\le\Gamma\Lambda\) by positivity.
If \(\eta\Lambda\ge8(1+2\eta B)\), (5) gives
\[
 \begin{aligned}
 \Delta a_l'&\le(1+2\eta B-\eta(1-\Gamma)\Lambda)d
                                      \le-\eta\Lambda d/2,\\
 \|\Delta\theta_\perp'\|
       &\le(1+2\eta B+\eta(\Gamma+\Gamma^2)\Lambda)d
                                      \le\eta\Lambda d/4 .
 \end{aligned}                                                \tag{6}
\]
In particular the difference remains in the cone with
the same distinguished coordinate. The initial exchange
of endpoints can be made anew at every step.

## 3. A finite mask word and the null event

There are at most \(D_{\rm mask}=2^{2L^2}\) masks. Choose
\(K_0\) so large that
\[
       \eta K_0^2/(4\mathrm e)\ge8D_{\rm mask}(1+2\eta B),
       \qquad \lambda=\eta K_0^2/(8\mathrm e).
\]
For each fixed word of \(n\) pre-step masks consider the
states in a ball of radius \(D\) whose trajectories obey
that word and satisfy the two tests at those \(n\)
pre-steps. Fix the initial seven complementary coordinates.
Any pair of remaining initial scalars has difference in
the cone, so (4) and (6) imply expansion by at least
\(\lambda^n\) through the \(n\) updates. The two states
at time \(n\) have norms at most \(D(1+\eta B)^n\)
because \(\|\theta'-\theta\|\le\eta B\|\theta\|\).
Hence the initial fiber has diameter at most
\[
                        2D((1+\eta B)/\lambda)^n .
\]
The union over the words has fiber length at most
\(2D(D_{\rm mask}(1+\eta B)/\lambda)^n\), tending to
zero. This argument does not require that a fiber be
connected. All finite tests are Borel, so Fubini gives
Lebesgue measure zero for satisfaction forever in the
initial ball. Take a countable union over integer radii,
then use absolute continuity at each finite reset time
and a countable union over reset times and the two choices
of \(l\). This proves Theorem 1.

## 4. Relation to the exclusive-error regime

As an application of the test itself, consider the
[exclusive height and gradient conditions](EXCLUSIVE-HEIGHT-TEST.md).
Write \(A=\|(a_j,a_l)\|\), \(b=|a_l|\le |a_j|\),
\(\mathcal E=\sum_i\omega_i[-m_i]_+\),
\(z^-=\max_{m_i<0}z_{li}\), and use
\(V=(a_j^2R_j+a_l^2R_l)/(A^2 R)\), where \(R\)
is the residual on the union of active inputs.
Consider a sequence with \(A\to\infty,\ V\to0\),
\(0<\mathcal E,\ z^->\delta A,\ |g_l|^2\le D_g\mathcal E\)
for fixed \(\delta,D_g>0\). Assume nonzero readouts.
Then \(b/A\le\sqrt V\) and \(R_j\le2V\). Eventually
every input active on \(j\) has strictly positive
margin, since a violation would give \(R_j\ge\omega_*/2\)
where \(\omega_*=\min_i\omega_i\). Thus every error
is exclusive to \(l\) and \(\mathcal E\le b z^-\).

We get \(|g_l|=o(z^-)\). The maximizing error contributes
at least \(\omega_* z^-/2\) against the sign of \(a_l\)
to its oriented derivative. Hence the matching inputs
of row \(l\) contribute at least \(\omega_* z^-/4\)
in total. They all have positive margin when active,
so \(H_i\ge\beta_i/2\) on those uses. By finiteness
\(K\ge\omega_* z^-/(8L^2)\). On inputs active at \(j\),
\[
       |a_j| z_{ji}\le m_i+b z_{li}.
\]
Since \(b/|a_j|\to0\), the positive excess in (A)
is at most \(m_i/|a_j|\) there eventually and is zero
elsewhere. The sum of \(\beta_i m_i^2\) over the former
set is bounded by the exponential tail on positive
margins. Also \(|a_j|\sqrt{R_j}=o(A)\).
These estimates show that the left side of (A) is
\(o(K)\). Thus sufficiently late members satisfy the
test. The finite-word estimate applies to consecutive
uses with the same \(l\). This comparison alone does
not control returns separated by arbitrary other steps.

## 5. A sign run allowing new correct activations

We give a displacement bound for the use of Theorem 1 in
Theorem 2. This adapts the
[near-line argument](CORRECT-ONLY-LARGE-ROW.md#2-initially-negative-correct-inputs)
and the [fixed-mask sign-run calculation](RECIPROCAL-HEIGHTS.md#1-every-remaining-part-of-a-sign-run).
In this section time differences are actual updates,
and the row subscript \(l\) is suppressed. Write \(P\)
for the maximum height at the starting vertex and
\(W=\max_{y_i=-s}z_i\) there for its wrong maximum,
where \(s\) is the starting readout sign.

Consider a sequence of starting vertices with \(P\to\infty\)
and \(W=o(P)\). Suppose each has a future reversal, and
on the path the readout obeys \(|a|=o(Z_l)\) uniformly
as time goes to infinity with \(Z_l\to\infty\).
In the power case of (B) write \(H=C'(2P)^{1-\sigma}\)
with a sufficiently large fixed \(C'\). In the general
little-oh case use \(H=o(P)\) bounding the readout at
all later vertices with \(P/2\le Z_l\le2P\), for
example \(2P\) times the supremum of \(|a|/Z_l\) on
the remaining tail. Then up to and including the
step to the next reversed state,
\[
         V_*=\sum_k\eta|a_k|R_{l,k}\le C_{L,\eta}(W+H).
                                                               \tag{7}
\]
The sum uses the pre-steps, all with sign \(s\).

### Stopping and a correct-only prefix

Temporarily stop on reaching \(V_*\ge\delta_0 P\)
or on the first opposite sign, whichever comes first,
including the update into the stopping vertex. Here
\(\delta_0>0\) will be a sufficiently small fixed
grid constant. The displacement on any prefix has
norm at most \(B\) times the accumulated sum. Every
pre-step height maximum thus stays within \(B^2\delta_0P\)
of \(P\). For \(2B^2\delta_0<1/2\), all pre-step
magnitudes are at most \(H\). The overshoot in the sum
is at most \(\eta H=o(P)\). For sufficiently late
starts the stopped sum is at most \(2\delta_0P\), so
the last vertex also has height maximum between
\(P/2\) and \(2P\), and readout magnitude at most \(H\).

If initially no wrong gate is active, take the prefix
up to the first vertex with such an activation or the
stopping vertex. On each pre-step of this prefix all
active inputs are correct. All preactivations are
nondecreasing and the oriented readout is nondecreasing.
Put \(d_{ik}=\eta|a_k|\beta_{i,k}\mathbf1_{\{U_{i,k}>0\}}\).
At each use of input \(i\), its height is at least
the sum of its earlier \(d_{iq}\) on this prefix, by
positivity of inner products from its first use.
If \(V_0=\sum_{i,k}d_{ik}\) on this prefix, then
\[
 V_0^2/L^2\le\sum_i(\sum_k d_{ik})^2
     \le 2\sum_{i,k}d_{ik}z_{i,k}+\sum_{i,k}d_{ik}^2
     \le H^2+\eta H V_0 .
\]
The last inequality uses the telescope of readout
squares. Hence \(V_0\le C_{L,\eta}H\).
If there are remaining steps, reset the start of the
calculation at the first active wrong gate. Its new
wrong maximum is at most \(B^2\eta H\) because every
wrong gate was off just before. If a wrong input was
already active at the original start, take no prefix.
In either case the remaining calculation starts with
some wrong activation, its wrong maximum \(W_0\) at
most \(W+B^2\eta H\), and hidden norm at least \(P/(2B)\).

### The adverse initial projections

On the remaining segment call its start \(0\), end \(n\)
and total movement sum \(V\le2\delta_0 P\). Use the
same \(d_{ik}\) on these steps, and define
\[
 E=\sum_{i,k}d_{ik}[s y_i U_{i,0}]_+,\qquad
 F=\sum_{i,k}d_{ik}[-s y_i U_{i,0}]_+ .
\]
We claim for a fixed sufficiently large \(J>B^2\) and
sufficiently small \(\delta_0\) that
\[
                     F\le C_L(W_0 V+E/J).                    \tag{8}
\]
Here \(C_L\) is independent of the choices \(J,\delta_0\).
If \(V=0\) there is nothing to bound. If \(W_0>JV\),
every initially negative correct gate used later had
depth at most \(B^2V<W_0\) by the displacement bound.
Thus \(F\le W_0 V\). Now assume \(W_0\le JV\).

Call a point near if \(|U_{i,0}|\le JV\). On every
prefix \(|U_{i,k}-U_{i,0}|\le B^2 V\).
In particular points with \(U_{i,0}<-JV\) cannot
activate, however large the initial negative depth.
The near points lie on a common line in the \((p,c)\)
plane if there are at least two. Otherwise three
linearly independent input vectors from this finite
grid would imply \(\|u_0\|\le C'_L JV\), impossible
when \(2 C'_L J\delta_0<1/(2B)\). Here one may take
\(C'_L\) to be \(\sqrt3\) times the maximum inverse
operator norm over all grid basis matrices with inputs
as rows.

Take an active wrong point \(k_*\) at the reset,
necessarily near. The wrong terms in \(F\) cost
at most \(W_0V\), including any wrong openings since
initially nonpositive wrong preactivations have zero
adverse part. For the correct terms only near points
initially negative and used later matter.

* If a near correct point \(x\) is initially active,
  write each near correct point \(z=k_*+t(x-k_*)\)
  in input coordinates. The coefficient \(t\) is
  positive since the affine functional \(s(c-p)\)
  is negative at \(k_*\) and positive at \(x,z\).
  All these coefficients are bounded by a grid
  constant. Consequently
  \(U_{z,0}=(1-t)U_{k_*,0}+tU_{x,0}\ge-C_L W_0\).
* If no near correct point is initially active, use
  the first near correct point \(x\) to activate at
  a pre-step, if any. Every earlier active correct
  point had initial preactivation greater than \(JV\).
  Its total coefficient mass, summed over all such
  earlier uses, is at most \(E/(JV)\). Wrong updates
  only decrease the evaluation at \(x\), and thus
  \(|U_{x,0}|\le B^2 E/(JV)\). Collinearity with
  \(k_*,x\) bounds the absolute initial evaluation of
  every near correct point by
  \(C_L(W_0+B^2 E/(JV))\). Simultaneous first
  openings are allowed. If no such \(x\) exists,
  the adverse correct sum is zero.

Multiplying these bounds by the used masses proves (8).
In particular the argument accounts
for correct gates opening after any number of earlier
changes of mask.

### Removing the stop

Write \(D=u_n-u_0\). Its projection on \(sv\) is at
least \(V\), so \(\|D\|^2\ge V^2/2\). Also
\(u_0\cdot D=E-F\) and
\(\sum_k\|u_{k+1}-u_k\|^2\le B^2\eta H V\).
For each step the change of \(\|u\|^2-a^2\) equals
\(\|u'-u\|^2-(a'-a)^2\). Telescoping gives
\[
   2E+V^2/2\le H^2+2F+B^2\eta H V .
\]
Choose \(J\) large enough to absorb \(2C_L E/J\)
into the left side, then choose \(\delta_0\) as above.
Solving the resulting quadratic inequality gives
\(V\le C_{L,\eta}(W_0+H)\). Together with the possible
prefix the stopped sum is \(O(W+H)=o(P)\). This precludes
the movement stop, even if it coincides with the
reversal. The assumed future reversal therefore supplies
the endpoint and (7) follows.

## 6. Proof of Theorem 2

At any late vertex write \(s=\operatorname{sgn}(a_l)\),
\(P=Z_l\) and \(W=\max_{y_i=-s}z_{li}\). Use either (B)
or its bounded-logit little-oh variant. In the latter
case take \(h=0\) below. Since
\(|Z_l'-P|\le B^2\eta |a_l|=o(P)\), the readout update
implies
\[
 |g_l|=O(P^{1-\sigma})=o(P^{1-2h})
 \quad\text{or respectively}\quad |g_l|=o(P).                \tag{9}
\]
The constants may depend on the fixed step.

First,
\[
                          W\ge c P^{1-h}                     \tag{10}
\]
for some path constant \(c>0\) at all late times.
Otherwise take a sequence with \(W=o(P^{1-h})\).
Its largest activation is on a matching input.
In (7) the cap \(H\) is \(o(P^{1-h})\) in either case.
Thus every preactivation of row \(l\) changes by
\(o(P^{1-h})\) through the first opposite-sign vertex.
At that vertex the old maximizing input has height
at least \(P/2\) and now has the wrong label for
the readout. The partner logit has magnitude at most
\(C+h\log(2P)\), since the new maximum is between
\(P/2\) and \(2P\). The signed margin is bounded above
by that same quantity. Thus its residual is at least
\(c' P^{-h}\) for a path constant \(c'>0\). All now
matching heights are at most \(W+o(P^{1-h})=o(P^{1-h})\).
It follows that the oriented readout derivative at
this opposite-sign vertex is at most
\(-c'P^{1-h}/2+o(P^{1-h})\), contradicting (9).
This proves (10).

At the current vertex take a wrong maximizer \(i\)
of height \(W\). Its residual is at least \(c'P^{-h}\)
again. If \(\beta_i\le\omega_i/2\), then \(H_i\ge\beta_i/2\)
and \(K\ge c''P^{1-2h}\) by (10). Otherwise the
wrong terms of the oriented derivative have magnitude
at least \(\omega_* W/2\). Equation (9) forces
the matching terms together to contribute at least
\(\omega_* W/4\). At every such matching input the
margin is at least \(-C-h\log P\), hence
\(H_q/\beta_q=1/(1+\exp(-m_q))\ge c' P^{-h}\).
By finiteness we again have
\[
                          K\ge c''P^{1-2h}.                  \tag{11}
\]
This split saves one power of \(P^h\) compared with
using the weakest residual bound twice.

The left side of (A) is at most
\(|g_l|+|a_l|+Z_j+|a_j|=o(P^{1-2h})\) by (9) and
the hypotheses. Thus (A) holds on a tail and \(K\to\infty\).
Theorem 1 applies with its single fixed tolerance and
threshold. No union over the possibly path-dependent
exponents or implied constants is needed.

The argument leaves open unbounded paths that return
to small activation maxima, as well as comparable
large rows and cancellations outside the stated test.
It does not establish convergence for every pair of
infinitely reversing readouts.
