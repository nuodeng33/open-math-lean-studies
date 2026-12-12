# O8 — the persistent length-five and length-six rays

**Theorem.** Consider the width-one logistic update with any fixed
\(0<\varepsilon\le1\) and sufficiently small fixed \(\eta>0\) as in
[the alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md).
For any absolutely continuous initialization the event of infinitely
many readout reversals and convergence to \((0,u_*)\) on one of
the following rays has measure zero.

| Length | Direction of \(u_*\) | Negative tie \(P\) | Positive tie \(Z\) |
|---|---|---|---|
| \(5,6\) | \((9,-1,-4)\) | \((1,5,1)\) | \((1,1,2)\) |
| \(5\) | \((10,-1,-3)\) | \((1,4,2)\) | \((1,1,3)\) |

Each ray is a positive multiple of its displayed direction. The
argument applies to these directions only. Other multiple ties and
interacting live units are separate questions.

## 1. Local equations and directions

Use the original training data \(x_{pc}=(1,p,c)\),
\(0\le p\le L,\ 1\le c\le L,\ p\ne c\), with
\(y_{pc}=\operatorname{sign}(c-p)\) and
\(\omega_{pc}=(1-\varepsilon)\mathbf1_{\{c=L\}}/L+\varepsilon/L^2\).
Discard the null sets from [the endpoint and convergence proof](REVERSAL-ENDPOINTS.md)
and the alternation theorem, including finite-time gate ties
and readout zeros. We consider the remaining convergent strictly
alternating tails. Negate the readout and the labels together,
so \(b=-a\). This keeps all margins unchanged and makes the
tied input \(P\) positive in the oriented system.

Write \(U=P\cdot u,\ V=Z\cdot u\), and
\(p=\mathbf1_{\{U>0\}},\ z=\mathbf1_{\{V>0\}}\). The mask
\(pz\) records only these two statuses. Strict gates are fixed on
the tail. No active or tied input is on the top row. Set
\(s=\varepsilon/(2L^2)\). The zero-logit oriented gradient and its
readout functional are
\[
 h_{pz}=s[(\alpha+p)P-(\beta+z)Z],\qquad
 H(u)=h_{pz}\cdot u.
\]
Here \((\alpha,\beta)=(2,1)\) for the first direction and
\((5,4)\) for the second. Indeed the strict oriented sums in units
\(s\) are \((1,9,0)\) and \((1,16,-2)\), respectively, obtained
by summing \(-y_{pc}x_{pc}\) over the strict positive gates.

Put
\(D_{pz}=P\cdot h_{pz}/s,\ E_{pz}=Z\cdot h_{pz}/s\)
and \(J(u)=V-3U/5\). The table contains the two slopes and the
value of \(J(h_{pz})/s\) in each case. The decimals are exact.

| \(pz\) | \(D\) first | \(E\) first | \(J/s\) first | \(D\) second | \(E\) second | \(J/s\) second |
|---|---:|---:|---:|---:|---:|---:|
| 00 | 46 | 10 | −17.6 | 61 | 11 | −25.6 |
| 01 | 38 | 4 | −18.8 | 50 | 0 | −30 |
| 10 | 73 | 18 | −25.8 | 82 | 22 | −27.2 |
| 11 | 65 | 12 | −27 | 71 | 11 | −31.6 |

The hidden update at step \(i\) is exactly
\[
 u'=u+\eta b h_{pz}-\eta b^2 v_i,\qquad
 v_i=\sum_j\omega_j[u\cdot x_j]_+d_{ij} x_j,
 \quad
 d_{ij}=\int_0^1
 \frac{\exp(t y_j a [u\cdot x_j]_+)}
      {(1+\exp(t y_j a [u\cdot x_j]_+))^2}\,dt .
\]
In particular \(v_i\) is bounded and has strictly positive
projections on both inputs, by the nonempty strict active set.
A zero \(E_{01}\) gives a strict *decrease* of \(V\) at either sign.
This matters for transitions that pass through the middle row of the
second case.

Write \(B=2L+1\), assume \(\eta\le1/(512B^3)\), and put
\[
 Q=\frac{\eta}{4}\sum_j\omega_j[u_*\cdot x_j]_+^2,\quad
 q=Q-1,\quad \kappa=1-q,\quad
 q_i=\eta\sum_j\omega_j[u\cdot x_j]_+^2d_{ij}-1.
\]
Thus \(q_i\to q\), \(1/(256 L^2)<q<1\), and
\(b'=-q_i b+\eta H(u)\).
Group consecutive positive and negative oriented readouts as
\(A,-C,A_+,-C_+,\ldots\). The positive state is the start,
the negative state the middle, and \(+\) denotes the next pair.
With \(r=C/A,\ t=A_+/C\) and \(i\) a positive start, we have
\[
 r=q_i-\eta H(u_i)/A,\qquad
 t=q_{i+1}+\eta H(u_{i+1})/C.                            \tag{1}
\]
All ratios of successive absolute readouts are bounded above and
away from zero on this tail. For completeness set
\(R_i=|b_{i+1}/b_i|\) at arbitrary times. Eliminating \(H\) gives
\[
 R_i(1-q_{i+1}+R_{i+1})=q_i+\delta_i,\qquad
 \delta_i=\eta(H(u_{i+1})-H(u_i))/b_i,\quad
 |\delta_i|\le\eta^2 B^2<10^{-8}.
\]
The upper bound on \(R_i\) follows from \(\kappa>0\), and then
the positive lower bound follows from \(q>1/(256L^2)\).
If \(l,h\) denote the lower and upper limits of \(R_i\), respectively,
then \(h(\kappa+l)\le q+10^{-8}\) and \(l(\kappa+h)\ge q-10^{-8}\).
Thus \(h-l\le 2\cdot10^{-8}/\kappa\). Since
\((R_i-q)(1+R_i)=R_i(\kappa+R_i)-q\), we obtain
\[
 \limsup_i |R_i-q|\le 10^{-8}+2\cdot10^{-8}/\kappa .      \tag{2}
\]
In particular for \(\kappa\ge0.01\) all late ratios differ
from \(q\) by less than \(0.0001\).

In all the following comparisons, a projected step of magnitude
\(M=|b|\) has its leading signed change in units of \(\eta s M\)
given by the table, with an error \(o(1)\) in those units.
Since \(\eta,s\) are fixed and adjacent magnitudes comparable,
these errors are also \(o(1)\) when normalized using either
magnitude of a pair.

## 2. The \(P\) gate is eventually off at positive starts

At a positive start with \(p=1\), the middle has \(p'=1\) and
\(z'\ge z\) since both relevant slopes are strictly positive.
If \(r\le1-\delta\) with fixed \(\delta>0\), the pair displacement
is
\[
 u_+-u=\eta[(A-C)h_{1z}+Cs(z'-z)Z]+O(A^2).
\]
Both \(U,V\) increase strictly. So does \(H\), since its two
possible slopes on the joining segment are \(h_{10},h_{11}\),
both strictly positive on \(Z\) and having strictly positive
inner products with each other and themselves. Indeed
\(h_{10}=h_{11}+sZ\).

For \(\kappa\ge0.01\), (2) gives the ratio bound at every late
pair, so such a positive \(U\) could never tend to zero. For
\(\kappa<0.01\) the same conclusion applies whenever \(p=1\)
and \(H\ge0\) at a late positive start, because (1) then gives
\(r\le1-\kappa/2\) and the two inequalities persist.
An entry into \(p=1\) between positive starts from \(p=0\)
requires \(p'=1\) at the middle. Indeed the negative step strictly
decreases \(U\). The table then implies
\[
 r\le \max(46/65,61/71)+o(1)<0.87 .
\]
Consequently \(\eta H(u_i)>0.1 A\) for \(\kappa<0.01\).
The change of \(\eta H\) over the pair is at most
\(\eta^2B^2(A+C)\), so the next positive start would have
\(p=1,\ H>0\), already excluded. Thus arbitrarily late entries
are impossible.

If \(p=1\) at all late positive starts in the remaining range,
then \(H<0\) there, forcing \(z=1\). Both gates stay on in the
middle and we have a fixed nonempty mask. Such a convergent
trajectory has a null basin by
[the fixed-mask theorem](ZERO-DIVERSITY-FINITE-DECISION.md).
We henceforth take \(p=0\) at every positive start.

## 3. The middle \(Z\) status stabilizes

A middle of type 00 must have \(H>0\). Otherwise (1) gives
\(t\le1-\kappa/2\), and the next start is still 00. Both gates
and \(H\) decrease strictly between these middles by the common
gradient \(h_{00}\). The same decrease repeats, contradicting the
zero gate limits. Therefore at a 00 middle
\(V<(\alpha/\beta)U<0\), and \(J<0\). At a 10 middle also
\(J<0\), by the signs of the gates alone.

We first exclude any sufficiently late middle with \(J\ge0\).
Such a middle must have \(z=1\). At type 01 one has \(H<0\)
and hence \(t\le1-\kappa/2\). The next start is 00 or 01.
The table gives
\[
 \frac{J(u_{i+3})-J(u_{i+1})}{\eta s C}
   =-J(h_{01})/s+tJ(h_{0z_+})/s+o(1)>0,                \tag{3}
\]
where \(z_+\) is the \(Z\) status of the next start. This uses
both possible next statuses even when \(E_{01}=0\).

At a middle of type 11 the preceding start has \(U<0\).
Consequently \(0<U_{\rm mid}\le(61+o(1))\eta s A\).
Also \(V_{\rm start}\ge-(11+o(1))\eta s A\), since
\(V_{\rm mid}>0\). Hence
\(H_{\rm start}\le(44+o(1))\eta s^2 A\) and
\(H_{\rm mid}\le(366+o(1))\eta s^2 A\).
By (1), \(r\ge q-(44+o(1))\eta^2s^2+o(1)\ge q/2\)
eventually. This gives \(t<1.01\), since
\(q>1/(256L^2)\), \(L\in\{5,6\}\), and
\(732\eta^2s^2/q<0.001\). The analogue of (3) is strictly
positive as well, using \(27>1.01\cdot18.8\) in the first case
and \(31.6>1.01\cdot30\) in the second.
So any middle with \(J\ge0\) would force strictly increasing
nonnegative values at all future middles, contradicting convergence.
In particular type 01, where \(J>0\), no longer occurs.

We show next that a middle with \(z=0\) cannot be followed by
one with \(z=1\). Such a middle has type 00 or 10, the next
start is 00 and the negative step strictly decreases \(V\).
For type 00 the change in \(V\) to the next middle is at most
\(\eta s E_{00}(A_+-C)\), since the quadratic corrections on
each step are negative. But
\[
 A_+-C\le \eta H_{\rm mid}\le\eta s\beta |V_{\rm mid}|.
\]
Thus the change is less than \(|V_{\rm mid}|\) for the stated
steps.

For type 10, entry would require
\(t>E_{10}/E_{00}\ge1.8\), by the same negative corrections.
It also requires \(|V_{\rm mid}|<\eta s E_{00} A_+\).
Since \(U<0\) at the next start,
\(U_{\rm mid}\le(D_{10}+o(1))\eta s C\).
Hence
\[
 t\le q+o(1)+\eta^2s^2\big((\alpha+1)(D_{10}+o(1))
                              +\beta E_{00}t\big)<1.01
\]
eventually, moving the small coefficient of \(t\) to the left.
This is a contradiction.

Thus either \(z=0\) at all late middles or every late middle
is 11. In the former case \(z=0\) at the following starts as
well, so only \(P\) could recur. Its slopes \(D_{00},D_{10}\)
are strictly positive, and \(h_{00},h_{10}\) are independent
since \(\beta>0\) and \(P,Z\) are independent.
[The single-gate theorem and two-period nullity](SINGLE-TIE-AND-PERSISTENT-RAY.md)
give a null basin in this case. Equivalently one may use the
single-tie proofs of [the middle-curvature argument](PERIOD-TWO-EXCLUSION.md)
and [the near-critical argument](LENGTH-FOUR-NEAR-CRITICAL.md).
The additional tied gate is permanently off and those local
proofs use only the two independent gradients and the strict slopes.
Use the same finite small-step restrictions for these slopes.

## 4. All late middles of type 11

There are only two possible pair words, \(00,11\) and \(01,11\).
First suppose \(q\le0.835\). In this case (2) gives
\(\limsup|R_i-q|<0.0015q\), since
\(\kappa\ge0.165,\ q>1/(256\cdot36)\).
Choose rational \(d>q,\ e<q\) with \(e>0\), \(d<1\),
\(\limsup R_i<d\) and \(2d^6<e^2\).
One can start from \(d=1.002q,\ e=0.998q\) and perturb slightly,
using
\[
        2(0.835)^4(1.002)^6<(0.998)^2 .
\]
At the limit the analytic extension of each possible step has
Jacobian
\[
 \begin{pmatrix}
 -q&\eta h_{pz}^\top\\ \eta h_{pz}&I
 \end{pmatrix}.
\]
Its absolute determinant is \(q+\eta^2\|h_{pz}\|^2>e\).
Choose a bounded neighborhood of the limit where each such
extension is injective and has absolute determinant at least \(e\).
This uses continuity, the inverse function theorem and the finite
number of masks. Localize to a tail starting on a positive state
and staying in the neighborhood with every \(R_i\le d\).
The choices can be covered by countably many neighborhoods and
rational bounds, tail times and either of the two rays.

After \(2n\) steps the absolute readout is \(O(d^{2n})\).
So is the hidden distance to the line of limiting vectors, by
summing the subsequent hidden steps using
\(\|\Delta u_i\|\le\eta B |b_i|\).
The constants on this localization are uniform because the initial
neighborhood is bounded. The terminal four-dimensional volume is
therefore \(O(d^{6n})\), using the readout coordinate and the two
hidden coordinates perpendicular to the line. For any prescribed
word of \(n\) pairs, injectivity on that word and change of variables
bound the initial volume by \(O(d^{6n}e^{-2n})\). There are at
most \(2^n\) words, so the union has volume tending to zero.
[Finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
and the countable localization prove nullity.

It remains to consider \(q>0.835\). In the range \(q\ge0.86\)
we have \(r>0.8599\) eventually by (2) if \(\kappa\ge0.01\).
For \(\kappa<0.01\), the 11-middle estimate on \(H_{\rm start}\)
in Section 3 gives \(r>0.989\). In either case the change of
\(U\) between positive starts, in units \(\eta s A\), is at most
\[
 \max(46-65r,61-71r)+o(1)<0.
\]
This is impossible because \(U<0\) at the starts and tends to zero.

Finally take \(0.835<q<0.86\). On a late tail,
\(0.8349<r,t<0.8601\) by (2). In the first direction
\(46-65r<0\) excludes the trajectory as before.
In the second, the pair change in \(U\) divided by \(\eta s A\)
is bounded above by \(61-71r+o(1)<2\).
On every pair starting at 01 it is at most
\(50-71r+o(1)<-9\).
Furthermore \(A_+/A=rt<(0.861)^2\).
If such a start ever occurs late, all subsequent pair changes
together can increase \(U\) by at most
\[
 2\eta s A\,\frac{(0.861)^2}{1-(0.861)^2}<6\eta s A.
\]
They cannot recover the decrease at that pair, contradicting
\(U<0\) and its zero limit. Thus the eventual word is the
repetition of \(00,11\). The gradients of these masks are
independent because \(\alpha\ne\beta\) and \(P,Z\) are independent.
The [two-step null-basin argument](PERIOD-TWO-EXCLUSION.md)
finishes the proof.

The result addresses the specified persistent rays only. It does
not exclude other balanced limit directions or establish the
complete width-one selection law at lengths five or six.
