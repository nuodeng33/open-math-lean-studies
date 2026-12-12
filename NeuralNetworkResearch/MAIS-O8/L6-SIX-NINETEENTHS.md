# O8 — the five ties at length six and diversity \(6/19\)

**Theorem.** At \(L=6,\ \varepsilon=6/19\), width one and any
sufficiently small fixed positive step satisfying the
[endpoint](REVERSAL-ENDPOINTS.md) and
[alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md) hypotheses,
the event of infinitely many readout reversals and convergence
to \((0,u_*)\) on the ray
\[
                         u_*=\rho(-4,1,0),\qquad \rho>0
\]
has measure zero under every absolutely continuous initial law.

The probe gate at this ray is strictly negative, so its exclusion
serves a different purpose from determining the eventual probe
sign. It removes this direction from the reversing part of the
nontermination event of [the finite activity test](FINITE-ACTIVITY-TESTS.md).
This is a local result, without a claim about all other endpoints.

## 1. Finite data

As in [the mixed-fan proof](L56-MIXED-FANS.md), use the original
logistic iteration and discard the null sets for the endpoint and
alternation results, finite-time zero readouts and finite gate ties.
The signs alternate on the remaining tail. Write
\(x_{pc}=(1,p,c)\), \(0\le p\le6,\ 1\le c\le6,\ p\ne c\),
\(y_{pc}=\operatorname{sgn}(c-p)\). Put \(s=\varepsilon/(2L^2)=1/228\).
The half-weights are \(s w_{pc}\), where \(w_{pc}=14\) for \(c=6\)
and one otherwise.

The strict active set at the limit has \(p=5,6\).
The tied inputs \(x_c=x_{4c}\) in order have
\(c=1,2,3,5,6\) with respective mask bits \(1,2,4,8,16\).
Use
\[
 Z=x_1\cdot u,\qquad W=u_2,\qquad Z_c=Z+(c-1)W,\qquad T=Z_6 .
\]
Each possible nonempty proper mask is a prefix or suffix since
\(Z_c\) is affine in \(c\). The lower masks
\(\mathcal D=\{0,1,3,7,15\}\) have \(T<0\), and the upper masks
\(\mathcal U=\{16,24,28,30,31\}\) have \(T>0\). We use a late
tail on which every strict limiting gate has its final status.

On mask \(m\) let \(h_m=\sum_{\rm active}w_{pc}y_{pc}x_{pc}\).
The strict sum is \(h_0=(5,20,59)\). Add the selected terms from
\(-x_1,-x_2,-x_3,x_5,14x_6\). The last column is the value of
\(-J\) for \(J=Z-5W\), evaluated on \(h_m\).

| \(m\) | \(f_m\) | \(R_m\) | \(Z(h_m)\) | \(Z_2(h_m)\) | \(Z_3(h_m)\) | \(Z_5(h_m)\) | \(T(h_m)\) | \(-J(h_m)\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|0|5|59|144|203|262|380|439|151|
|1|4|58|126|184|242|358|416|164|
|3|3|56|107|163|219|331|387|173|
|7|2|53|87|140|193|299|352|178|
|15|3|58|109|167|225|341|399|181|
|16|19|143|466|609|752|1038|1181|249|
|24|20|148|488|636|784|1080|1228|252|
|28|19|145|468|613|758|1048|1193|257|
|30|18|143|449|592|735|1021|1164|266|
|31|17|142|431|573|715|999|1141|279|

Here \(h_m=(f_m,4f_m,R_m)\). The zero-logit readout gradient is
\[
 H(u)=s h_m\cdot u=s[f_m Z+(R_m-f_m)W]
                   =s[f_m T+(R_m-6f_m)W].
\]
All \(f_m>0,\ R_m>6f_m\). Thus \(H\) is strictly increasing in
each of \(Z,W\) holding the other fixed, also across mask changes.
It is negative at a nonempty proper prefix, which has \(T<0,W<0\),
and positive at a nonempty proper suffix, which has \(T>0,W>0\).
All limiting products \(h_m\cdot h_n\) are positive.

The true hidden step at readout \(a\) obeys
\[
 u'=u+\eta s a h_m-\eta a^2(v+o(1)),\qquad
 v=\tfrac14\sum_{p,c}\omega_{pc}[u_*\cdot x_{pc}]_+ x_{pc}
   =(\rho s/2)(28,150,124).                              \tag{1}
\]
This follows from the sigmoid derivative at zero, with \(\omega_{pc}=2s w_{pc}\).
All tied gates and \(W\) therefore increase on a positive step
and decrease on a negative one, on a sufficiently late tail.

## 2. Ratios and estimates used below

Write \(Q=\tfrac\eta4\sum\omega_{pc}[u_*\cdot x_{pc}]_+^2\),
\(q=Q-1\), \(\kappa=1-q\). The alternation theorem gives
\(1/9216<q<1\). Require \(\eta\le1/(512\cdot13^3)\).
Group the successive readouts into \(A,-C,A_+,-C_+,\ldots\),
with the four magnitudes positive. Let \(m,n\) be the masks
at \(A,-C\), called the start and middle. A plus subscript
denotes the next pair. Then \(m,m_+\subseteq n\) in mask order.
Set \(r=C/A,\ t=A_+/C\). As in
[the oblique triple-tie analysis](L56-OBLIQUE-TRIPLE.md),
the exact scalar step is \(a_{i+1}=-q_i a_i+\eta H(u_i)\) with
\(q_i\to q\). Thus for a positive start at \(i\)
\[
 r=q_i-\eta H(u_i)/A,\qquad t=q_{i+1}+\eta H(u_{i+1})/C.
\]
For \(S_i=|a_{i+1}/a_i|\) at arbitrary late steps,
\[
 S_i(1-q_{i+1}+S_{i+1})=q_i+\delta_i,\qquad
 \delta_i=\eta(H(u_{i+1})-H(u_i))/a_i,\qquad
 |\delta_i|\le13^2\eta^2<10^{-8}.                         \tag{2}
\]
This follows by eliminating \(H\) and using its Lipschitz bound.
The ratios are bounded above and away from zero on each fixed
tail by (2). Hence errors over a bounded number of adjacent steps
are still little-oh when measured in any one of their magnitudes.
For every linear coordinate \(G\) the pair displacements between
starts and between middles, divided respectively by \(\eta s A\)
and \(\eta s C\), are
\[
              G(h_m)-rG(h_n)+o(1),\qquad
              -G(h_n)+tG(h_{m_+})+o(1).                  \tag{3}
\]

We separate two ranges.

* If \(\kappa\ge0.01\), the upper and lower limits \(b,l\) of
  \(S_i\) satisfy \(b(\kappa+l)\le q+10^{-8}\) and
  \(l(\kappa+b)\ge q-10^{-8}\). Subtract and use
  \((x-q)(1+x)=x(\kappa+x)-q\) to get
  \(\limsup|S_i-q|\le10^{-8}(1+2/\kappa)\).
  Thus \(|S_i-q|<0.0001,\ S_i<0.991\) eventually.
* If \(\kappa<0.01\), on pairs with \(r\le0.4\) we have
  \(D=A_+/A>0.985\) and \(r_+<r+10^{-5}\) eventually. Indeed
  (2) gives
  \[
    D=q+\delta_i-\kappa r+o(1),\quad
    D(r_+-r)=r(\delta_{i+1}-\delta_i)-\kappa(D-r^2)+o(1).
                                                               \tag{4}
  \]
  If also \(m=n=m_+\), then both segments stay in that chamber,
  and \(\delta_i,\delta_{i+1}=\eta^2s^2\|h_m\|^2+o(1)\).
  Thus \(r_+<r\) eventually in this case, since \(\kappa>0\)
  is fixed along the trajectory.

One more estimate will be helpful. In the range \(\kappa<0.01\)
a middle 31 entered from \(m\in\mathcal D\) has
\[
                    r>0.989,\qquad t<1.01.                \tag{5}
\]
Indeed \(T_{\rm mid}\le(439+o(1))\eta s A\).
If \(m\ne0\) then \(H(u_i)<0\). If \(m=0\), activation of the
lowest gate requires \(Z_{\rm start}\ge-(144+o(1))\eta s A\);
also \(W_{\rm start}<-Z_{\rm start}/5\).
Hence \(H(u_i)\le 2000\eta s^2 A\) on a late tail.
This gives the first inequality. At the full middle \(Z>0\),
so \(W<T/5\) and \(H=s(17T+40W)\le25sT\).
Using the first inequality gives the second by the scalar step.

## 3. Stabilization of the top gate at the starts

If \(\kappa\ge0.01\), then either \(q\le0.66\) or \(q>0.66\).
In the first case any upper start increases \(T\) across the
pair, since \(1141-0.661\cdot1228>0\). This repeats and contradicts
the zero limit. In the second case upper entry from a lower start
requires \(r\le439/1141+o(1)\), impossible by the ratio bound.
Thus the start class stabilizes.

Suppose \(\kappa<0.01\). A start with both positive ties on
and \(H\ge0\) cannot occur sufficiently late. In fact
\(r\le1-\kappa/2\) and the middle adds at most negative ties.
The displacement between starts is
\[
        \eta s[(A-C)h_m+C(h_m-h_n)]+O(A^2).
\]
The difference \(h_m-h_n\) is a sum of the added negative-label
inputs, possibly empty. Hence \(Z,W,H\) increase strictly,
which preserves these properties and contradicts convergence.
In particular upper starts 24, 28, 30 are impossible. A full
start with \(r\le0.4\) is also impossible by the readout equation.

Consider now a late entry into the upper class from a lower start.
It requires \(r\le439/1141+o(1)<0.385\), hence \(r_+<0.386\)
by (4). The new start must be 16. Whenever a start 16 has
\(r\le0.4\), both \(T\) and \(Z_5\) gain more than
\(600\eta s A\) over the pair, by
\(1181-0.4\cdot1228>600\) and \(1038-0.4\cdot1080>600\).
If its middle is unchanged, then the next start is still 16
and (4) makes the ratio decrease. A forever unchanged sequence
contradicts increase of \(T>0\). At the first enlarged middle,
\(Z_5\) turns on from a deficit at most \(1039\eta s A\).
The next start remains upper and its ratio is below 0.4,
so it must also be 16. Its magnitude is at least \(0.985 A\).
The two consecutive gains exceed \(600(1+0.985)\eta s A\),
forcing \(Z_5>0\) at a start. By (4) the ratio there is still
less than 0.4, which contradicts the preceding exclusions.
There are only two possibly increasing ratio steps in this
argument, each costing less than \(10^{-5}\). This proves
eventual stabilization of the start class in the second range.

## 4. Upper starts

Suppose all late starts belong to \(\mathcal U\). For
\(\kappa\ge0.01\) a start containing both positive ties always
gives the same strict increase as in Section 3, since \(r<0.991\)
without any condition on \(H\). Thus \(m=16\) eventually.
For \(\kappa<0.01\) we need only consider 16 and 31.
Entry from a start 16 to a start 31 would require middle 31.
But \(H>0\) at start 16, \(r\le1-\kappa/2\) eventually, and
\[
                 h_{16}-h_{31}=(2,8,1).
\]
Consequently \(Z,W,H\) increase over that pair, giving positive
\(H\) on entry, impossible by Section 3. Thus either the mask
is fixed at 31 on a tail or \(m=16\) eventually. A fixed mask
already has null basin. Take \(m=16\) below.

All fixed pair words with this start have null basins. For the
four different middles the gradients are independent of \(h_{16}\),
since the ratios \(R_n/Z(h_n)\) for \(n=24,28,30,31\) are all
different from \(143/466\). Apply the fixed-mask and two-step
arguments of [the period-two proof, Section 4](PERIOD-TWO-EXCLUSION.md).
It remains to show stabilization of the middle.

### When \(\kappa\ge0.01\)

If \(n=16,24,28\), all projections on the tied inputs are at
least those of \(h_{16}\). Since \(t<0.991\), every tied gate
decreases strictly between middles, preserving this set of
statuses. The lowest gate would decrease forever from a negative
value. Thus only 30 and 31 are possible. Entry from 30 to 31
at middles requires \(t\ge449/466-o(1)\) by the lowest gate,
whereas a return from 31 to 30 requires \(t\le431/466+o(1)\).
Both cannot recur by the ratio bound. This proves stabilization.

### When \(\kappa<0.01\)

At start 16, \(H>0\) gives \(r\le q_i\) with \(q_i>0.98\)
eventually. From (2),
\[
        t=(q_i+\delta_i)/r-(1-q_{i+1})>0.989
\]
on a late tail. If the middle is 30 or 31, all tied gates
strictly increase to the next middle. Indeed
\(0.989\cdot466>449\) and \(0.989\cdot1181>1164\) suffice
by affinity in \(c\) and the table. The top gate would then
increase forever from a positive value. This excludes both.

To enter 28 from 16 or 24 between middles we must have
\(t<1.001\). To see this, the next pair starts at 16 and activates
both \(Z_3,Z_5\). At that start
\[
 -(752+o(1))\eta s A_+\le Z_3<Z_5<0,\qquad
               0<W\le(376+o(1))\eta s A_+ .
\]
Since \(Z=Z_3-2W\), these bounds imply
\(|H(u_{i+2})|\le 100000\eta s^2 A_+\).
Using \(|\eta(H(u_{i+2})-H(u_{i+1}))|\le13^2\eta^2 C\)
gives \(t\le q+o(1)+13^2\eta^2+100000\eta^2s^2 t<1.001\)
eventually, after moving the small final coefficient to the left.
From middle 24 the \(Z_3\) increment in units \(\eta s C\)
would be \(-784+752t+o(1)<0\), so it cannot activate.
At middle 16, \(W\ge(143-o(1))\eta s A\) since the start is
16. Also \(Z_3<-2W\) since \(Z_5<0\). Its increase before the
next middle is at most \((0.752+o(1))\eta s C\), where \(C<A\).
Again entry is impossible.

Thus either 28 is permanent or only 16 and 24 occur on a tail.
In the latter case use the linear functional
\[
                        G=W-(143/466)Z .
\]
It is positive on starts, where \(W>0>Z\), and annihilates
\(h_{16}\). It is strictly negative on \(h_{24}\) since
\(148/488<143/466\), and on \(v\) since \(124/752<143/466\).
The gradient \(h_{24}\) can occur only on a negative step.
Equation (1) therefore makes \(G\) strictly increasing at each
late step, contradicting its zero limit. This completes the
upper-start proof.

## 5. Lower starts

Take \(m\in\mathcal D\) eventually. At every sufficiently late
middle, \(J=Z-5W\) must be negative. Here is the verification.

* At a middle of type 0 one must have \(H>0\). Otherwise
  \(t\le1-\kappa/2\), the next start is 0 and \(Z,W,H\) all
  decrease strictly between middles by the common mask.
  This would repeat forever. Hence \(W>0\) by the formula for
  \(H\) and \(Z<0\). In particular \(J<0\).
* Every proper upper mask has \(Z<0<W\) and thus \(J<0\).
* At a nonempty proper prefix \(H<0\) and \(t\le1-\kappa/2\).
  Its next start is a subset. The column \(-J(h_m)\) increases
  strictly with inclusion among lower masks. It follows by (3)
  that \(J\) increases strictly to the next middle.
* At a full middle, \(t<1.01\) by (5) in the near-two range and
  by (4)'s preceding spread bound otherwise. Now
  \(279-1.01\cdot181>0\), so \(J\) again strictly increases
  to the next middle.

Thus one late nonnegative value at a middle would produce a
strictly increasing sequence of nonnegative values with limit
zero. This proves the claimed negativity, excluding all nonempty
proper prefix middles.

Suppose \(\kappa\ge0.01\). A middle 0 cannot occur since it is
followed by start 0 and \(t<0.991\) would force a perpetual
decrease of all tied gates from negative values. Thus every
middle is upper. Every upper projection on a tied input exceeds
all lower projections on that input. Therefore all tied gates
decrease strictly between middles by (3). Convergence to zero
forces them all to be positive there. We now have \(n=31\)
on a late tail. If \(q>0.4\), the start-to-start change in
\(T\) in units \(\eta s A\) is bounded above by
\(439-0.3999\cdot1141+o(1)<0\). This is impossible with \(T<0\)
tending to zero.

For \(q\le0.4\) there are at most five words per pair. Since
\(\kappa\ge0.6\), the spread bound in Section 2 gives
\(\limsup |S_i-q|\le10^{-8}(1+2/0.6)<0.001q\).
Choose rational \(0<b<q<d<1\) with all sufficiently late
\(S_i\le d\) and \(5d^6<b^2\). Such choices exist near
\(b=0.99q,\ d=1.01q\), since \(5(0.4)^4(1.01)^6<(0.99)^2\).
On each fixed mask the derivative of the analytic extension
at \((0,u_*)\) has block rows
\((-q,\eta s h_m^\top)\) and \((\eta s h_m,I)\), hence
absolute determinant \(q+\eta^2s^2\|h_m\|^2>b\).
In a small common bounded ball every extension is injective and
has absolute determinant at least \(b\).

Localize to a tail starting at a positive state in such a ball,
staying inside with the stated ratio and word restrictions.
After \(2j\) steps the readout and distance of the hidden vector
to the limiting line are \(O(d^{2j})\), by summing the future
increments bounded by \(13\eta |a_i|\). The constants are uniform
on the localization. The terminal volume is \(O(d^{6j})\) using
the scalar and two transverse coordinates. Each word has inverse
volume cost at most \(b^{-2j}\) by injectivity and change of
variables. Summing over at most \(5^j\) words gives zero volume
in the limit. Countably many balls, rational bounds and tail
times and [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
give the desired nullity.

Finally take \(\kappa<0.01\). If \(m\ne0\) then \(n=31\),
since proper nonempty prefix middles have been excluded and
the lowest gate is on. Entry from \(m=0\) to \(m_+\ne0\)
also requires \(n=31\). This entry needs \(r\le144/431+o(1)\)
by the lowest gate, contrary to (5).
Thus if all late starts are nonempty, \(H<0\) there gives
\(r>0.989\), and \(439-0.989\cdot1141<0\) makes the top gate
strictly decrease between starts from a negative value, impossible.

The remaining possibility has \(m=0\) on a tail. Use
\[
                       G=W-(59/144)Z .
\]
It annihilates \(h_0\), is strictly negative on all upper gradients
by the table, and is negative on \(v\) by \(124/752<59/144\).
The only middle masks are 0 and upper masks. Hence \(G\) strictly
increases at every late step by (1) and tends to zero, forcing
\(G<0\). At any state of type 0 this implies \(W<0\), excluding
middle 0 by the first bullet of this section. At the starts this
also forces \(H<0\), hence \(r>0.989\). Since all middles are now
upper, \(T\) again strictly decreases between starts although
negative and tending to zero. This finishes the theorem.

## 6. Relation to finite termination

On this ray all tied-gate projections are strictly positive on
all masks. Thus on an eventually fixed readout sign with vanishing
logits, every tied gate is eventually strictly monotone, so there
is no recurrent mask. Together with the theorem this excludes this
ray, up to a null set, as a bounded surviving endpoint of either
sign type. Other possible endpoints at the same diversity require
their own checks. The argument gives no quantitative stopping-time
tail bound.
