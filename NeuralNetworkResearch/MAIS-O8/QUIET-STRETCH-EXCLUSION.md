# O8 — exclusion of a bounded reversing survivor beside unbounded units of one sign

**Theorem.** Fix finite width, \(L\ge4\), \(0<\varepsilon\le1\),
and an absolutely continuous initial law. For every sufficiently small
fixed positive step, the following event has measure zero.

* After removing training-dead units, precisely one survivor has
  bounded parameters. Its readout changes sign infinitely often.
* At least one other unit survives. All these other survivors are
  unbounded in parameter norm, and eventually all have the same
  fixed strict readout sign.

With \(B=2L+1\) and \(C_W\) defined in Section 2, a sufficient
step restriction is
\[
 0<\eta\le \min\{1/(512B^3),\ 1/[16L(2L+3)C_W]\}.
\]
The constants are conservative. In particular
the bound on the parameters of the bounded survivor need not be
specified before choosing the step. At width two this excludes a
bounded infinitely reversing unit coexisting with an unbounded
sign-stable unit. It leaves other cases open, including an unbounded
reversing unit, several interacting bounded survivors, and unbounded
units of both signs.

The proof first shows that every unbounded unit eventually has a
large positive gate on **every** example of its own label. Steps
when any such unit activates the other label are sparse. Between
these steps a bounded reversing survivor must have a persistent
source of expansion and can make few mask changes. We also control
the cost of pulling the resulting volume bound back through earlier
steps, including those close to singularities.

## 1. Orienting the model

Use \(x_{pc}=(1,p,c)\), \(0\le p\le L,\ 1\le c\le L,\ p\ne c\),
\(y_{pc}=\operatorname{sgn}(c-p)\), and
\(\omega_{pc}=(1-\varepsilon)\mathbf1_{\{c=L\}}/L+\varepsilon/L^2\).
Training death is absorbing, so we may reset on a tail after the
last death and ignore the dead units. All deterministic arguments
below take place on trajectories of the specified type, excluding
finite-time gate ties and zero readouts. We justify the measure
reduction in Section 8.

If the eventual common sign is negative, negate **all** readouts
and labels, and exchange the two nonconstant coordinates both in
each input and in each hidden vector. The transformed logits are
the negatives of the old ones, and the signed margins, weights,
gate values and update equations are preserved in the transformed
coordinates. The new grid is
\(1\le p\le L,\ 0\le c\le L,\ p\ne c\), and the new label is again
\(\operatorname{sgn}(c-p)\). The weights stay attached to their
examples, so the top weight need not be a function of the new \(c\).
In this orientation a correct example has \(p\ge1,\ c>p\).
A wrong example has \(p\ge1,\ 0\le c<p\), including \(c=0\).
In the original orientation the correct examples may have \(p=0\),
and wrong ones have \(c\ge1\). In both grids, set
\[
 \mathcal R=\{i:c_i>p_i\},\qquad
 \mathcal W=\{i:p_i>c_i\},\qquad
 B=2L+1,\quad N=L^2,\quad \omega_*=\min_i\omega_i>0 .
\]
The words correct and wrong refer to the positive sign of the
unbounded subnetwork in this orientation. Both grids contain
\(x_{21}\) and \(x_{L,L-1}\) in \(\mathcal W\), and
\(1\le x_i\cdot x_j\le B^2\) for all inputs.

Let \(\mathcal U\) be the nonempty set of unbounded units, and
write \(f=f_{\mathcal U}+f_o\) for their total output plus the
bounded unit's output. Define the actual residuals
\(\beta_i=\omega_i/(1+\exp(y_i f(x_i)))\). For a generic unit of
readout \(a\) and hidden vector \(u\), with \(z_i=u\cdot x_i\),
the simultaneous update is
\[
 g=\sum_{z_i>0}\beta_i y_i x_i,\qquad
 a'=a+\eta u\cdot g,\qquad u'=u+\eta a g.               \tag{1}
\]
Take \(\eta\le1/(512 B^3)\). For a unit in \(\mathcal U\), denote
its positive readout by \(A\) and put \(t=u_2-u_1\). By
[entry into the sign-lock cone](SIGN-LOCK-AND-ACTIVE-RESIDUAL.md)
with the [improved bounds](BOUNDED-OFFSETS-AND-DIAGONAL.md),
on a common tail
\[
 t\to\infty,\qquad t/2\le A\le M t,\quad M=3B/2,\qquad
 \|u\|\le Bt,\qquad |u_0|\le 5t/4 .
\]
The last inequality also follows from \(|\Delta u_0|\le\Delta t\).
Writing \(R=\sum_{z_i>0}\beta_i\) for this unit,
\[
 \eta A R\le\Delta t
 =\eta A\sum_{z_i>0}|c_i-p_i|\beta_i\le L\eta A R,\qquad
 \|\Delta u\|\le B\eta A R.                             \tag{2}
\]

Call a pre-step time a **pulse** if some unit of \(\mathcal U\) has
a strictly positive gate on an example in \(\mathcal W\), including
consecutive times when that gate stays on. Call it **quiet** otherwise.
The
[bounded-offset estimate, Theorem 2](BOUNDED-OFFSETS-AND-DIAGONAL.md)
gives, counting time from a fixed tail start,
\[
 \begin{split}
 \|\theta_k\|^2&=O(\log^2(k+2)),\\
 \#\{\text{pulses before }K\}&=O(\log\log(K+e^e)).
 \end{split}                                           \tag{3}
\]
Here \(\theta\) denotes all surviving parameters. Indeed the theorem
bounds the squared norm of \(\mathcal U\) and the cumulative actual
residual on its covered examples. The remaining unit is bounded.
For every \(i\in\mathcal W\), \(f_{\mathcal U}(x_i)\ge0\), and the
bounded offset gives \(\beta_i\ge b_*>0\) with a trajectory-dependent
constant. Every pulse therefore consumes at least \(b_*\) of that
residual sum. These arguments work unchanged after the coordinate
permutation, since (2) and the signed radial identity are unchanged.
In particular there are arbitrarily late quiet steps.

## 2. A uniform bound on the wrong gates

Fix one unit in \(\mathcal U\). Put
\(W=\max_{i\in\mathcal W}[z_i]_+\). We prove, on a tail,
\[
 W\le \xi t,\qquad \xi=C_W\eta,                          \tag{4}
\]
with a constant depending only on the data. We give the estimate
explicitly since the bounded offset has no prescribed size.

Fix a segment of steps with \(t\le T\) at every pre-step state,
and \(W\le wT\) initially. Define
\[
 D=\sum\eta A R,\qquad
 D_b=\sum\eta A\sum_{\substack{i\in\mathcal R\\z_i>bT}}\beta_i ,
 \quad K_1=4+4B^2+2MB^2,\qquad C_1=\sum_{j=1}^{N+1}K_1^j .
\]
For any \(b>0\),
\[
 D\le C_1[(w+b+\eta)T+D_b].                             \tag{5}
\]
This is a displacement estimate of the type used in
[the one-live proof, Section 2](REVERSAL-ENDPOINTS.md). It only
uses the upper readout bound \(A\le MT\). To check it, the
displacement from the initial hidden vector has norm at most
\(BD\) on every prefix and at least \(D/\sqrt2\) at the end by
(2). In the squared-displacement telescope an active wrong input
has linear factor \(z_i({\rm start})-z_i\le wT\). Let \(D_0\)
be the residual sum in \(D\) strictly before the latest first
appearance of a correct input initially off on this segment, or
zero if none. Every correct input used on the segment then had
initial gate at least \(-B^2D_0\). For such an input with current
gate at most \(bT\) the linear factor is at most \(bT+B^2D_0\).
For a larger correct gate use \(B^2D\). The quadratic correction
is at most \(\eta M B^2TD\). Thus
\[
 D^2/2\le 2[(w+b)T+B^2D_0]D+2B^2D D_b+\eta M B^2TD.
\]
Divide when \(D>0\) to bound \(D\) by
\(K_1[(w+b+\eta)T+D_b+D_0]\). Apply the same inequality to the
prefix defining \(D_0\), with the same \(T\). Its latest first
appearance is strictly earlier. Iterating at most \(N\) times
proves (5).

Consider a maximal consecutive stretch of states with
\(W\ge\eta t\). It cannot extend forever by (3). At its entrance
\[
 W\le C_0\eta t,\qquad C_0=1+MB^2
\]
by the preceding step and (2). We need only stretches entering
sufficiently late. Take any state on one of them, set \(T\) equal
to its \(t\), and apply (5) from the entrance up to this state
with \(b=\eta,\ w=C_0\eta\). At every pre-step state on this
segment a wrong gate of size at least \(\eta t\) gives a wrong
logit at least \(\eta t^2/2-\sup|f_o|\), so \(R\ge\omega_*/2\)
eventually. On the other hand, the total correct residual at
gates above \(\eta T\) is at most
\(\exp(\sup|f_o|-\eta t T/2)\), since every other unbounded
contribution is nonnegative. For the fixed positive step, on
all sufficiently late stretches this gives \(D_b\le D/(2C_1)\).
It follows that \(D\le2C_1(C_0+2)\eta T\). The prefix gate
displacement bound proves (4) with
\[
              C_W=C_0+2B^2C_1(C_0+2).
\]
Outside such stretches (4) is immediate. In what follows require
also \(\xi\le1/[16L(2L+3)]\). This choice is independent of
the unknown offset bound.

## 3. Every correct gate is eventually large

Use the normalized quantities \(b=u_0/t,\ r=u_1/t\), so
\(z_{pc}/t=b+c+(p+c)r\). By (2) all gate changes, \(\Delta t\),
and the absolute changes of \(u_0-u_2\) and \(u_0+t/2\) are
at most \(\xi t\) on the tail. Indeed \(C_W\ge1+MB^2\).

### Upper intercept bound

Put \(D=u_0-u_2\). Its change is
\[
 \Delta D=\eta A\sum_{z_i>0}\beta_i y_i(1-c_i).
\]
Correct inputs have \(c_i\ge1\) and contribute nonpositively.
A wrong input with \(c_i=0\) contributes negatively, and one with
\(c_i=1\) contributes zero. Thus \(D\) can increase only at a wrong
activation with \(c\ge2\). At such a step \(b+c>0\) and
\[
 r>-\frac{b+c}{p+c}\ge-\frac12-\frac{b-1/2}{2c+1}.
\]
Since \(z_{21}/t\le\xi\), this gives
\((1-3/(2c+1))(b-1/2)<\xi\), so \(b-1/2\le5\xi/2\).
Also
\[
 D/t=b-1-r<(1+1/(2c+1))(b-1/2)\le3\xi.
\]
The next \(D\) is at most \(4\xi t\). Between such steps it
cannot increase. As \(t\to\infty\), this gives \(D\le5\xi t\)
on a tail, including if such steps cease. The identity
\(4(b-1/2)=(z_{21}+3D)/t\) now gives \(b\le1/2+4\xi\).

### Lower intercept bound

Put \(Y=u_0+t/2,\ X=x_{L,L-1}\). In the region
\(Y<-2L\xi t\), an active wrong input forces
\[
 r+1/2>\frac{1-Y/t}{p+c},
 \qquad
 z_X/t>(1-Y/t)\big[(2L-1)/(p+c)-1\big].
\]
In particular a wrong input other than \(X\), with
\(p+c\le2L-2\), would contradict (4). This reasoning also covers
wrong inputs with \(c=0\), since \(p\ge1\) for them.

In this region \(F=Y-z_X/\|X\|^2\) is nondecreasing. A correct
input contributes the coefficient
\(1+(c-p)/2-X\cdot x_{pc}/\|X\|^2\ge1/2\) in units \(\eta A\beta_i\),
since \(X\cdot x_{pc}\le\|X\|^2\) for every input. The only
possible wrong input \(X\) contributes \(-1/2+1=1/2\).
In particular \(\Delta F\ge\Delta t/(2L)\).
The trajectory cannot stay in this low region forever. Otherwise
\(F\to+\infty\), excluding further activations of \(X\) since
\(Y<0\). With only correct gates active \(Y\) is nondecreasing,
which contradicts \(Y<-2L\xi t\) as \(t\to\infty\).

At each subsequent entrance \(Y\ge-(2L+1)\xi t\), hence
\(F\ge-(2L+2)\xi t\) by (4). This latter bound persists while
in the region. At a step there with \(X\) active,
\(Y\ge F\), and \(Y\) can fall by at most \(\xi t\) on the step.
At any other step in the region \(Y\) cannot decrease. Thus
\[
                 -1/2-(2L+3)\xi\le b\le1/2+4\xi        \tag{6}
\]
eventually.

### Coverage

Whenever a wrong gate is active,
\(r+1/2>(1/2-b)/(p+c)\) for that gate. For \(b\le1/2\)
every correct \(z_i/t\) is therefore at least
\[
 b+1/2+(1/2-b)/(2L)\ge 1/(2L)-(2L+3)\xi .
\]
For \(b>1/2\) the bound is at least \(1-8L\xi\).
In particular each correct gate exceeds \(t/(4L)\) at such a
step and exceeds \(t'/(8L)\) immediately afterwards by the
one-step bounds. On a step with only correct activations every
gate increases by at least \(\Delta t/L\), by (2) and positivity
of the input products. There must be arbitrarily late wrong
activations of this unit, since otherwise \(t\to\infty\)
would force every gate to tend to positive infinity. We have
proved on a common tail for all units \(j\in\mathcal U\)
\[
       u_j\cdot x_i\ge t_j/(8L)\quad(i\in\mathcal R),
       \qquad
       f_{\mathcal U}(x_i)\ge\sum_{j\in\mathcal U}t_j^2/(16L)
            \quad(i\in\mathcal R).                       \tag{7}
\]
This deterministic coverage argument allows any bounded training
offset in the sign and growth hypotheses of Sections 1–3.

## 4. The bounded reversing unit

Write \(a,u,z_i=u\cdot x_i\) for this unit. Let
\(P_k=\sum_{i\in\mathcal R}\beta_i\to0\) by (7), and recall
\(\beta_i\ge b_*>0\) on \(\mathcal W\).
If any wrong gate of the bounded unit is active, (1) implies
on a late tail
\[
             -B^2\le g\cdot x_i\le -c,\qquad
             c=b_*/2,\quad\text{for every training input }i .
                                                               \tag{8}
\]
Indeed the positive terms have total product at most \(B^2P_k\),
and one negative term alone contributes at most \(-b_*\).

In fact a bounded unit reversing infinitely often has at least one
wrong gate active at **every** sufficiently late step. To prove this,
suppose all are off at a late step. If \(a<0\), all gates are
nonincreasing so long as it stays negative with only correct inputs
active. Thus it either does not reverse again or reaches a positive
readout with all wrong gates still off.

If \(a>0\) and every wrong gate is off, \(a'\ge a\) and every newly
active wrong gate has size at most \(\eta B^2 aP_k\) at the next
state. If one turns on, at that following step all gates decrease
by at least \(\eta c a'\) by (8), turning all wrong gates off
again. The readout can lose at most \(\eta^2B^2 aP_k\) on that
following step, so it stays positive. These inequalities hold
whenever \(B^2P_k<c\) and \(\eta^2 B^2 P_k<1\), as we may
assume on the tail. Repeating this one- or two-step argument
precludes all future sign reversals.

Let \(W_k^o=\max_{i\in\mathcal W}[z_i]_+\), now strictly positive.
By (8), throughout a negative-readout excursion it increases by
at least \(\eta c|a_k|\) per step. Throughout a positive excursion
it decreases by at least that amount, because some wrong gate
still has positive value at the next step. If \(m\) is the final
index of a negative excursion, the reversal there gives
\[
 0<-a_m<a_{m+1}-a_m\le\eta(C_o P_m-b_* W_m^o),
 \qquad C_o=\sup_{k,i}\big|u_k\cdot x_i\big|<\infty .
\]
In particular \(W_m^o\to0,\ a_m\to0\) along those final indices,
and \(W_{m+1}^o\le W_m^o+\eta B^2|a_m|\to0\).
The monotonicity on successive excursions gives \(W_k^o\to0\)
over all steps. Since
\(\eta c|a_k|\le |W_{k+1}^o-W_k^o|\), we conclude
\[
                     a_k\to0,\qquad W_k^o\to0.           \tag{9}
\]

## 5. Few sign and mask changes between pulses

Define on every late state
\[
 b_k=\sum_{i\in\mathcal R}
    \frac{\omega_i[z_i]_+}{1+\exp(f_{\mathcal U}(x_i))}
           -\frac12\sum_{i\in\mathcal W}\omega_i[z_i]_+.
\]
At a quiet step the unbounded units have zero output on
\(\mathcal W\). The exact scalar update then has the form
\[
        a_{k+1}=(1-\eta\lambda_k)a_k+\eta b_k,
          \qquad\lambda_k\ge0,\quad\lambda_k\to0          \tag{10}
\]
along quiet steps. Indeed, integrating the scalar sigmoid derivative
from zero bounded-unit readout to \(a_k\) gives a sum of
\(\omega_i[z_i]_+^2\) times nonnegative averaged sigmoid derivative
magnitudes. For \(i\in\mathcal W\) the gate factor tends to zero
by (9). For \(i\in\mathcal R\) the gate is bounded and the derivative
tends uniformly to zero on the integration segment by (7).

At such a step each unit in \(\mathcal U\) updates using only
correct inputs, so its correct logits increase weakly. We have
\[
              b_{k+1}=b_k+\eta c_k a_k-D_k,
        \qquad 0<c'\le c_k\le B^2,\qquad D_k\ge0.        \tag{11}
\]
First hold the coefficients in \(b_k\) fixed and change only the
gates of the bounded unit. Each rectified gate change divided by
\(\eta a_k\) lies between \(-B^2\) and zero by (8). At least one
wrong input stays active across the step because these gate motions
are all in the same direction and the wrong mask is nonempty at
both ends. Its quotient is at most \(-c\).
Hence the quotient for the wrong part of \(b_k\) is at least
\(\omega_* c/2\). The correct part costs at most
\(B^2\sum_{i\in\mathcal R}\omega_i/(1+\exp(f_{\mathcal U}(x_i)))\to0\).
This gives \(c'=\omega_* c/4\) eventually. Now update the
coefficients. The nonnegative gates and the increase of the
correct logits of \(\mathcal U\) give the term \(-D_k\).

If a quiet step changes \(a\) from positive to negative, (10)
implies \(b_k<-(1-\eta\lambda_k)a_k/\eta\). By (11),
\(b_{k+1}<0\), since \(1-\eta\lambda_k-\eta^2 B^2>0\) eventually.
As long as the subsequent steps are quiet, (10)–(11) keep both
\(a,b\) negative. Thus a consecutive interval of quiet steps
has at most two readout sign changes. On each of at most three
same-sign pieces all bounded-unit gates move in the same direction
by (8). Each gate changes sign at most once per piece. The
unbounded masks are fixed on the quiet pre-step states by (7).
There are at most \(C(1+n)^{3N+3}\) possibilities for the full
mask word of \(n\) consecutive late quiet steps, by choosing
initial masks, cut times, and at most one change time per gate
per piece. This upper bound includes steps at either end of
the interval.

## 6. Expansion on each prescribed quiet word

We now work in the space of surviving parameters, of dimension
\(D\). Localize the bounded unit's norm by a fixed constant \(C_o'\).
At quiet pre-step states use
\[
 |a|\le e,\quad W^o\le e,\quad
 t_j\ge T_0,\quad t_j/2\le A_j\le M t_j,\quad
 \|u_j\|\le B t_j,\quad u_j\cdot x_i\ge t_j/(8L)
 \quad(j\in\mathcal U,\ i\in\mathcal R).
                                                               \tag{12}
\]
Here \(e\) can be taken as small and \(T_0\) as large as required
by delaying the tail, by (7), (9). Take two such states with the
same strict training mask. The entire straight segment between them
has that mask and satisfies (12) and the bounded-unit norm bound.
In particular all inequalities in (12) are convex constraints.

Use difference coordinates \(\alpha=\Delta a,\ b=-\Delta u\)
for the bounded unit and \(w\) for all other parameter differences.
Here \(b\) is a vector, separate from the scalar \(b_k\) in
Section 5. Define
\[
 G=\tfrac12\sum_{\substack{i\in\mathcal W\\z_i>0}}\omega_i x_i,
 \qquad d_0=\omega_*/2 .
\]
Then \(\|G\|\le B,\ \|G\|\ge d_0\) and
\(x_i\cdot G\ge d_0\) for every \(i\in\mathcal W\), by the
nonempty wrong mask and positive inner products. In these
coordinates the difference of the two images equals
\[
 (\alpha+\eta G\cdot b,\quad b+\eta\alpha G,\quad w)
                +E(\alpha,b,w),\qquad \|E\|\le\eta\epsilon_0 ,
                                                               \tag{13}
\]
where \(E\) is a linear operator and \(\epsilon_0\) can be made
arbitrarily small uniformly by (12).

To justify this, on a fixed mask the logit \(f_i\) is quadratic,
with Hessian of operator norm at most \(B\) since each neuron
block has this bound. The derivative of the update is
\[
 I+\eta\sum_i\left[
 y_i\beta_i\nabla^2 f_i-
 \frac{\omega_i\exp(y_i f_i)}{(1+\exp(y_i f_i))^2}
      \nabla f_i\nabla f_i^\top\right].                 \tag{14}
\]
For a correct input (7) holds throughout the segment by (12).
Its contribution to the sum is bounded by a constant times
\((1+\sum_j t_j^2)\exp(-\sum_j t_j^2/(16L))\), with the bounded
logit offset included in the constant. For a wrong input all
unbounded gates are off, and the only possible active logit is
\(a z_i\) with \(|a|,|z_i|\le e\) when active. Its gradient is
\(O(e)\), and the residual tends uniformly to \(\omega_i/2\).
The remaining mixed derivative gives precisely the displayed
linear part of (13) after the coordinate sign change. Integrate
along the segment to get (13). In particular, decreasing
\(\epsilon_0\) if needed, the image difference has norm at least
half the old norm, since \(\eta(B+\epsilon_0)<1/2\).

For an expanding direction set
\[
 \ell=d_0/(2B),\qquad m_0=\eta d_0/4,
 \qquad M_0>1,\quad M_0^2\ell d_0>2B .
\]
Use the cone
\[
 \alpha>0,\quad m_0\alpha\le\|b\|\le M_0\alpha,\qquad
 \|w\|\le\alpha,\qquad x_i\cdot b\ge\ell\|b\|
                              \quad(i\in\mathcal W).
\]
For the linear part of (13),
\(G\cdot b\ge\ell d_0\|b\|\). The readout difference grows by
a factor at least \(1+\eta\ell d_0 m_0\), giving strict slack
also in the \(w\) bound. The angular inequalities gain at least
\(\eta(d_0-\ell B)\alpha\) of slack. Projection along the old \(b\)
gives \(\|b'\|\ge\|b\|+\eta\ell d_0\alpha\).
Consequently the lower norm-ratio constraint has slack at least
\(\eta(\ell d_0-m_0^2 B)\alpha>0\), using
\(1-m_0\eta B>0\). The upper constraint has slack at least
\[
             \min(M_0-\eta B,\ \eta(M_0^2\ell d_0-B))\alpha>0
\]
by minimizing the affine bound in \(\|b\|/\alpha\) over
\([0,M_0]\). A starting difference \((\alpha,0,0)\) with
\(\alpha>0\) enters the strict cone after one step of the linear
part, by the same bounds on \(G\). All of these strict inequalities
persist for sufficiently small \(\epsilon_0\), by compactness after
setting \(\alpha=1\). We can retain expansion by a fixed factor
\(\Gamma=1+\eta\ell d_0 m_0/2>1\) once inside, and a factor of at
least \(1/2\) on the first step.

Thus on a fixed quiet word of length \(n\), slice the initial
states by all coordinates except \(a\). Any two points of a slice
following that word and satisfying the localization at each pre-step
state have final readouts differing by at least
\(\Gamma^{n-1}/2\) times their initial difference. If the final
readout is bounded by \(C_o'\) in absolute value, each such slice
has length at most \(4C_o'\Gamma^{1-n}\). For initial states of
norm at most \(R\ge1\), Fubini and the word bound of Section 5 give
an initial volume at most
\[
            C R^{D-1}(1+n)^{3N+3}\Gamma^{-n}.           \tag{15}
\]
The bound on the final readout does not require the state after
the last step to be quiet.

## 7. Pullback across pulses

A prior step can be close to singular. We use a volume estimate
that is uniform over a whole ball and does not require a fixed
lower bound on the actual pulse Jacobians.

**Lemma.** For the analytic extension \(F\) of any one training
mask, there are \(C<\infty,\ 0<\gamma<1\), uniform over the finite
list of masks, such that for \(R\ge1\) and a measurable set \(E\)
of finite volume,
\[
 \operatorname{vol}\{x:\|x\|\le R,\ F(x)\in E\}
       \le \exp(C(1+R^2))\operatorname{vol}(E)^\gamma . \tag{16}
\]
It suffices throughout to prove bounds for Borel sets and use
outer approximation.

**Proof.** Write \(f_i(x)=x^\top H_i x/2\) for the masked logit,
where \(H_i\) is symmetric with norm at most \(B\).
Along a ray \(x=\sqrt z\,\theta,\ \|\theta\|=1\), each signed
logit is \(m_i z\), \(|m_i|\le B/2\).
By (14) the determinant of the derivative multiplied by
\[
                  \prod_{i=1}^N(1+\exp(m_i z))^{2D}
\]
is an exponential polynomial \(P_\theta(z)\). Indeed the Hessian
term has one logistic denominator, and the gradient outer product
is \(z(H_i\theta)(H_i\theta)^\top\). The resulting polynomial
coefficients have degree at most \(D\) in \(z\), with uniformly
bounded coefficients. All possible frequencies are of the form
\(\sum_i b_i m_i,\ b_i\in\{0,\ldots,2D\}\). The number of terms
and the frequency bounds depend only on the fixed data and width.
At \(x=0\), (14) differs from the identity by operator norm at
most \(\eta B/2\). In particular \(|P_\theta(0)|\) has a uniform
positive lower bound.

For explicit uniformity, let \(m\) be the order of the differential
operator
\[
 \prod_{(b_i)\in\{0,\ldots,2D\}^{N}}
 \left(\frac{d}{dz}-\sum_i b_i m_i\right)^{D+1}.
\]
This monic operator annihilates \(P_\theta\), with coefficients
bounded independently of the direction, even when frequencies
coincide. Its first-order companion system for the derivatives
of orders zero through \(m-1\) has bounded matrix norm. By the
inverse matrix exponential bound, at each \(0\le z\le R^2\)
at least one of those derivatives has absolute value at least
\(\exp(-C(1+R^2))\). Every derivative through order \(m\) is at
most \(\exp(C(1+R^2))\) in absolute value, by the finite expression
or the same system and bounded initial data. Here and below \(C\)
can increase from one bound to the next. Partition \([0,R^2]\)
into at most \(\exp(C(1+R^2))\) intervals short enough that on each
one some derivative of order \(j<m\) has a common lower bound
\(\exp(-C(1+R^2))\) in absolute value. This follows by selecting
the derivative at a left endpoint and using the next derivative
bound.

On an interval where \(|P_\theta^{(j)}|\ge c>0\), \(j\ge1\),
the set with \(|P_\theta|\le e\) has length at most
\(C_j(e/c)^{1/j}\). Indeed from a set of positive length \(a\)
one can choose \(j+1\) points separated by \(a/(4j)\), by deleting
intervals of that radius around each chosen point. The explicit
divided difference is then bounded by \(C_j e/a^j\), whereas the
mean-value formula gives a lower bound \(c/j!\).
For \(j=0\) the set is empty if \(e<c\). For larger \(e\) use the
interval length. Restoring the cleared denominators, bounded by
\(\exp(C(1+R^2))\), and integrating in polar coordinates gives
\[
 \operatorname{vol}\{\|x\|\le R,\ |\det DF(x)|\le\sigma\}
       \le \exp(C(1+R^2))\sigma^{1/m},
                    \qquad 0<\sigma\le1 .               \tag{17}
\]
The radial integration factor in \(z\) is \(z^{D/2-1}/2\),
bounded by a polynomial in \(R\) since \(D\ge2\). In applying the
derivative estimate one can assume the restored numerator threshold
is below the derivative lower bound, since otherwise the trivial
volume bound is absorbed by increasing \(C\).

On the ball there is a polynomial bound \(P_R\ge1\) on both
\(\|DF\|\) and its Lipschitz constant, from bounded logistic
derivatives and quadratic logits. Where \(|\det DF|>\sigma\),
the smallest singular value exceeds \(\sigma/P_R^{D-1}\).
Partition the ball into intersections with cubes of diameter at
most \(\sigma/(2P_R^D)\), using at most
\(\exp(C(1+R^2))\sigma^{-D}\) cubes. In every cube meeting the
good set, compare the derivative to that at a single good point.
Integration along straight segments inside the convex intersection
gives injectivity throughout it. By change of variables the
preimage volume on its good part is at most
\(\sigma^{-1}\operatorname{vol}(E)\). This counts possible
multiplicity across cubes. Add (17) and take
\(\sigma=\operatorname{vol}(E)^{1/(2(D+1))}\) for volume strictly
between zero and one. This proves (16) with
\(\gamma=1/(2m(D+1))\). For zero volume take \(\sigma\downarrow0\)
and for volume at least one use the ball bound. This proves the lemma.

For a quiet step on a prescribed mask satisfying the restrictions
of Section 6, we instead have
\[
 \operatorname{vol}\{\text{allowed }x:F(x)\in E\}
       \le 2^D\operatorname{vol}(E).                    \tag{18}
\]
The image difference bound following (14) gives an inverse with
Lipschitz constant two on its image. The volume inequality follows
by the Lipschitz bound for \(D\)-dimensional Hausdorff measure.
This argument does not require convexity of the set of all
trajectories satisfying the future restrictions.

## 8. Localization and long quiet intervals

Choose a fixed tail start and surviving set, an orientation, and
integer upper bounds for the constants in (3), the norm of the
bounded unit, and any required finite initial offset in the time
index. Use (12) on every quiet step, with \(e,T_0\) chosen for
the bounded-unit norm bound and fixed step. Require the persistent
wrong activation of Section 4 and the word restriction of Section 5
on this tail. Every trajectory in the event belongs to one of
countably many such localizations: the eventual bounds and the
constants exist by the preceding arguments, and increasing the
integer tail start is allowed. We count time anew from that start.
All states up to time \(K\) lie in a ball of radius
\(R_K=C\log(K+2)\ge1\), and there are at most
\(C\log\log(K+e^e)\) pulses before \(K\). The constants and
\(\Gamma>1,\gamma>0\) can now be fixed for the localization.

Fix integers \(K<T\) and require the steps \([K,T)\) to be quiet.
At time \(K\), (15) bounds the permitted volume by
\[
        V_K^*= C R_K^{D-1}(1+T-K)^{3N+3}\Gamma^{-(T-K)} .
\]
Consider a prescribed mask word before \(K\), with \(p\) pulses.
Pull back through its steps using (16) on pulses and (18) at the
other times. All pulse constants may use radius \(R_K\). Since
the exponents are at most one and the multiplicative upper
constants at least one, the volume at time zero for this word
is at most
\[
       \exp(CK(1+R_K^2)) (V_K^*)^{\gamma^p}.             \tag{19}
\]
This follows by induction, including if an intermediate upper
bound exceeds one. The number of all possible earlier mask words
is at most \(\exp(CK)\), absorbed by increasing \(C\) in (19).
When \(V_K^*<1\) we can use the lower bound
\[
      \gamma^p\ge (\log(K+e^e))^{-C'}
\]
from (3), for a fixed \(C'\). This is the reason sparse pulses
suffice even though individual pulse maps may be nearly singular.

For an integer \(n\) large, take \(J=\lfloor\sqrt n\rfloor\) and
cut \([2^{n/2},2^n]\) at
\(\lfloor 2^{n/2+jn/(2J)}\rfloor,\ 0\le j\le J\).
The resulting disjoint half-open step intervals outnumber the
\(O(\log n)\) pulses by (3). At least one such interval \([K,T)\)
is quiet. For every one of the intervals,
\[
         T/K\ge\exp(c\sqrt n),\qquad R_K=O(n)
\]
with a fixed \(c>0\) for large \(n\). Thus
\(\log V_K^*\le-(T-K)\log(\Gamma)/2\) eventually, uniformly over
the intervals. The logarithm of the bound after summing earlier
words is at most
\[
                C K n^2-c'(T-K)n^{-C'}
\]
for some \(c'>0\). It tends to minus infinity fast enough that
even summing the volumes over \(J\) intervals tends to zero.
The event lies in that union for every sufficiently large \(n\),
which proves zero Lebesgue measure at the reset time.

Finally the law at each finite reset time is absolutely continuous
by [finite-time regularity](ZERO-DIVERSITY-FINITE-DECISION.md).
One can also see this directly here from (17), applied before
removing any units, and the nullity of the chamber boundaries.
For each fixed surviving set, projecting to the survivor coordinates
preserves absolute continuity. The discarded units have no training
output in the future. No independence or uniform density estimate
at random late times is needed. The sign and coordinate change
is invertible and measure preserving. Taking the countable union
over all localizations proves the theorem.

## Scope of verification

The displacement, sign, volume and time-interval estimates above
are classical arguments. No probability of an unrestricted
width-two verdict is computed here. The proof specifically uses
one bounded survivor for the scalar system (10)–(11) and for the
single expanding direction in (13). It supplies no corresponding
claim for several bounded reversing units or a reversing unit with
unbounded norm.
