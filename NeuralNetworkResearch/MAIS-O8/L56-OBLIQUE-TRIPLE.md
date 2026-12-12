# O8 — two oblique triple ties at lengths five and six

**Theorem.** In the original one-neuron simultaneous logistic update,
consider either of the two parameter pairs
\[
 (L,\varepsilon)=(5,100/119),\qquad(6,72/83).
\]
For all sufficiently small fixed positive steps, under any absolutely
continuous initialization, the event of infinitely many readout
reversals and convergence to \((0,u_*)\) with \(u_*\) a positive
multiple of \((-5,2,1)\) is null.

The proof uses a projection at the negative readout states, a short
word count at intermediate curvature and a concave piecewise-linear
function near the upper curvature boundary. It concerns this ray only.
It is an alternative to the S5 and S6 cases of
[the mixed-fan argument](L56-MIXED-FANS.md). We do not use its
conclusions or its bounds on the change of ratios over many pairs.

## 1. Data at the ray

Use the hypotheses and conclusions of
[the reversal endpoint argument](REVERSAL-ENDPOINTS.md) and
[the alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md).
We discard their null sets, including all finite-time gate ties and
zero readouts. The remaining trajectories under consideration
converge and have strictly alternating readouts on a tail.

The tied inputs, with labels \(-,+,+\), are
\[
 X=(1,2,1),\quad Y=(1,1,3),\quad Z=(1,0,5).
\]
Put \(U=X\cdot u,\ V=Y\cdot u,\ W=Z\cdot u\). Then
\(V=(U+W)/2\). Use the mask number
\(\mathbf1_{\{U>0\}}+2\mathbf1_{\{V>0\}}+4\mathbf1_{\{W>0\}}\).
Only \(0,1,3,4,6,7\) are possible. All strict gates have stabilized.
Write \(\mathcal D=\{0,1,3\}\) for \(W<0\) and
\(\mathcal U=\{4,6,7\}\) for \(W>0\).

For \(x_{pc}=(1,p,c)\), \(0\le p\le L,\ 1\le c\le L,\ p\ne c\),
put \(y_{pc}=\operatorname{sgn}(c-p)\),
\(\omega_{pc}=(1-\varepsilon)\mathbf1_{\{c=L\}}/L+\varepsilon/L^2\),
\(s=\varepsilon/(2L^2)\), and \(w_{pc}=\omega_{pc}/(2s)\).
The relative top weights are \(39/20\) and \(23/12\), respectively.
Define
\[
 h_j=s\sum_{\rm active}w_{pc}y_{pc}x_{pc},\qquad
 H(u)=\tfrac12\sum_{p,c}\omega_{pc} y_{pc}[u\cdot x_{pc}]_+
     =h_j\cdot u
\]
on mask \(j\). In units of \(s\), the two vectors for mask zero
are \((2.8,-10.5,35)\) and \((5.5,-21.25,70)\), obtained by
summing over \(2p+c>5\). Both are orthogonal to the limiting ray.
The possible additions are \(-X,Y,w_{0,5}Z\).
Here are the projections \(D_j=X\cdot h_j/s\),
\(E_j=Y\cdot h_j/s\), \(F_j=Z\cdot h_j/s\), with exact decimals.

| \(j\) | \(D_j\), L5 | \(E_j\), L5 | \(F_j\), L5 | \(D_j\), L6 | \(E_j\), L6 | \(F_j\), L6 |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 16.8 | 97.3 | 177.8 | 33 | 194.25 | 355.5 |
| 1 | 10.8 | 91.3 | 171.8 | 27 | 188.25 | 349.5 |
| 3 | 16.8 | 102.3 | 187.8 | 33 | 199.25 | 365.5 |
| 4 | 28.5 | 128.5 | 228.5 | 39 | 210.25 | 381.5 |
| 6 | 34.5 | 139.5 | 244.5 | 45 | 221.25 | 397.5 |
| 7 | 28.5 | 133.5 | 238.5 | 39 | 215.25 | 391.5 |

Each gradient has the representation
\(h_j/s=-\xi_j X+\zeta_j Z\), where
\(0<\xi_j<\zeta_j,\ \xi_j,\zeta_j<20\). Indeed if \(h_j/s=(x,y,z)\),
then \(\xi_j=-y/2,\ \zeta_j=x+\xi_j\) by the limiting orthogonality.
The coordinates of all these gradients have signs \(+,-,+\),
so their pairwise products are positive.

The hidden update at readout \(a\) satisfies
\[
 \Delta u=\eta a h_j-\eta a^2(v+o(1)),\qquad
 v=\tfrac14\sum_{p,c}\omega_{pc}[u_*\cdot x_{pc}]_+x_{pc}.
                                                               \tag{1}
\]
This follows by the sigmoid mean-value formula.
For \(u_*=\rho(-5,2,1)\), \(v/(\rho s/2)\) equals
\((100,368,357)\) or \((200,10207/12,836)\), respectively.
Every tied gate therefore increases at a positive step and decreases
at a negative one. On a step of magnitude \(M=|a|\), its signed
change in units \(\eta s M\) is the corresponding signed entry of
the table plus \(o(1)\).

## 2. Pair equations

Take \(B=2L+1,\ \eta\le1/(512B^3)\) in addition to the cited
small-step assumptions. Write
\[
 Q=\frac{\eta}{4}\sum_{p,c}\omega_{pc}[u_*\cdot x_{pc}]_+^2,
 \qquad q=Q-1,\qquad \kappa=1-q.
\]
By the alternation theorem \(1/(256L^2)<q<1\).
Group consecutive readouts as \(A,-C,A_+,-C_+,\ldots\) with
positive magnitudes. The positive and following negative states
will be called the start and middle, with masks \(m,n\),
respectively. A plus subscript denotes the next pair. Put
\(r=C/A,\ t=A_+/C\).
With masks ordered by inclusion of their active gates, (1) gives
\(m\subseteq n\) and \(m_+\subseteq n\).

Recall \(a_{i+1}=-q_i a_i+\eta H(u_i)\), where \(q_i\to q\)
by the [scalar mean-value identity](REVERSAL-ENDPOINTS.md).
At a positive start indexed by \(i\),
\[
 r=q_i-\eta H(u_i)/A,\qquad
 t=q_{i+1}+\eta H(u_{i+1})/C.                            \tag{2}
\]
On arbitrary steps \(R_i=|a_{i+1}/a_i|\) satisfies
\[
 R_i(1-q_{i+1}+R_{i+1})=q_i+\delta_i,\qquad
 \delta_i=\eta(H(u_{i+1})-H(u_i))/a_i,\qquad
 |\delta_i|\le\eta^2B^2<10^{-8}.                          \tag{3}
\]
This follows by eliminating \(H\) and using its Lipschitz bound.
The ratios are bounded above and away from zero on a fixed late
tail by (3), since \(\kappa>0\) and \(q>1/(256L^2)\). Thus errors
in finitely many adjacent steps remain little-oh when normalized
by any of those magnitudes. If \(l,h\) are the lower and upper
limits of the ratios, then \(h(\kappa+l)\le q+10^{-8}\) and
\(l(\kappa+h)\ge q-10^{-8}\). Subtracting and using
\((R_i-q)(1+R_i)=R_i(\kappa+R_i)-q\) yields
\[
 \limsup_i |R_i-q|\le10^{-8}+2\cdot10^{-8}/\kappa .
                                                               \tag{4}
\]
For \(\kappa\ge0.01\) all sufficiently late ratios differ from
\(q\) by less than \(0.0001\). We do not use such an approximation
for \(\kappa<0.01\).

We will use the following crossing test. For a tied gate
\(G\in\{U,V,W\}\), let \(G_j\) denote its table entry
\(D_j,E_j,F_j\), respectively. Between starts and between middles,
the changes of that gate divided by \(\eta s A\) and \(\eta s C\)
respectively are
\[
 G_m-rG_n+o(1),\qquad -G_n+tG_{m_+}+o(1).
\]
In particular, if a gate off at the current start is on at the
next start, it is on in the middle and \(r\le G_m/G_n+o(1)\).
We only use this ratio test for gates that actually change sign.

An eventually fixed mask, or a period-two mask with independent
gradients, has null basin by [the fixed-mask exclusion](ZERO-DIVERSITY-FINITE-DECISION.md)
and [the two-step exclusion, Section 4](PERIOD-TWO-EXCLUSION.md).
For later use \(h_7\) is independent of each of \(h_0,h_1,h_3,h_4\)
in both lengths. Their ratios \(D_j/F_j\) differ from \(D_7/F_7\)
by the table.

## 3. Restrictions on the starts

First let \(\kappa\ge0.01\), so \(r,t<0.991\) eventually.
Entry from a start in \(\mathcal D\) to one in \(\mathcal U\)
requires a middle in \(\mathcal U\), hence
\(r\le187.8/228.5+o(1)\) or
\(r\le365.5/381.5+o(1)\), respectively. If such entries occur
arbitrarily late, (4) makes all late ratios less than \(0.959\).
In particular \(r<F_4/F_6\) in length six. In length five use
the sharper first bound to obtain \(r<0.824<F_4/F_6\).
Thus after such an entry \(W\) strictly increases across all
subsequent pairs, a contradiction. The start class stabilizes.

If the starts are all in \(\mathcal U\), a start of type 6 or 7
can have only the same middle or type 7. All three projections
of the start gradient are at least those of the middle. Thus
all three gates strictly increase over the pair. This repeats
since the new start is still 6 or 7, a contradiction. So the
starts must all be 4. From middle to middle the negative step
uses a gradient with all projections at least those of \(h_4\),
and the next positive one uses \(h_4\). Every gate strictly
decreases to zero at the middles, so they are all on there.
This gives the excluded period \(4,7\). Hence for this range
we need only consider late starts in \(\mathcal D\).

Now let \(\kappa<0.01\). At any late start of type 6 or 7 with
\(H\ge0\), (2) gives \(r\le1-\kappa/2\). As before all tied
gates increase over the pair. Also \(H\) increases since the
leading displacement is
\(\eta(A-C)h_m+\eta C(h_m-h_n)\), with \(h_m-h_n\)
either zero or \(sX\). Every gradient on the joining segment
has positive dot product with \(h_m\) and with \(X\). This persists
at the following start and contradicts convergence. In type 6,
\(U<0<W\) implies \(H>0\), so this type is excluded at starts.

For entry to start 6 or 7 the middle must itself be 6 or 7, by
containment. We distinguish two cases according to the gate known
to switch on.

* From starts \(0,1,3\), the gate \(W\) becomes positive. In
  particular this is the test for start 3, where \(V\) is already
  positive. In lengths five and six respectively the crossing test
  gives \(r\le187.8/238.5+o(1)\) or \(r\le365.5/391.5+o(1)\).
* From start 4, \(W\) is already positive and \(V\) becomes
  positive. The corresponding bounds are \(r\le128.5/133.5+o(1)\)
  and \(r\le210.25/215.25+o(1)\).

Thus in every case
\[
 r\le \max\{187.8/238.5,\ 365.5/391.5,\
           128.5/133.5,\ 210.25/215.25\}+o(1)<0.978 .
\]
By (2), \(\eta H(u_i)>0.01 A\), and its change across the pair
is bounded by \(\eta^2B^2(A+C)\). The new \(H\) would be positive,
already excluded. Thus the starts are eventually 7, giving a fixed
mask, or eventually among \(0,1,3,4\). In summary, in the remaining
cases we may take
\[
  m\in\mathcal D\quad(\kappa\ge0.01),\qquad
  m\in\mathcal D\cup\{4\}\quad(\kappa<0.01).               \tag{5}
\]

## 4. A projection at the middle states

We claim
\[
              J=U-W/2<0\quad\text{at every late middle}. \tag{6}
\]
In table order \(0,1,3,4,6,7\), the positive quantities
\(-J(h_j)/s\) are
\[
 \begin{array}{c|rrrrrr}
 5&72.1&75.1&77.1&85.75&87.75&90.75\\
 6&144.75&147.75&149.75&151.75&153.75&156.75 .
 \end{array}
\]
In particular, a type 0 middle must have \(H>0\). Otherwise
\(t\le1-\kappa/2\) by (2) and the next start is 0 too. All gates
and \(H\) then strictly decrease from middle to middle. This
would repeat forever, contradicting convergence. Thus at type 0,
\(U<(\zeta_0/\xi_0)W\) with \(W<0\), giving \(J<0\).
Middle types 4 and 6 have \(U<0<W\), so again \(J<0\).

At types 1 and 3 we have \(U>0>W,\ H<0\), hence
\(t\le1-\kappa/2\). The next start is a subset of the middle mask.
The table of \(J\) then gives strict increase in \(J\) from this
middle to the next one.

For middle 7 we have \(t<0.991\) if \(\kappa\ge0.01\).
When \(\kappa<0.01\) we show \(t<1.01\).
If the start is in \(\mathcal D\), then \(W_{\rm mid}\le
(366+o(1))\eta s A\). A start with \(U>0\) has \(H<0\).
Otherwise middle 7 gives \(U_{\rm start}\ge-(33+o(1))\eta s A\).
If instead the start is 4, then \(0<W_{\rm start}<-U_{\rm start}\)
and \(U_{\rm start}\ge-(39+o(1))\eta s A\), by activation of \(U\).
In all cases
\[
 H_{\rm start}\le 2000\eta s^2 A,\qquad
 H_{\rm mid}\le 9000\eta s^2 A
\]
on a late tail, by \(H=s(-\xi_j U+\zeta_j W)\) and \(\xi_j,\zeta_j<20\).
Consequently \(r>0.989\) and \(t<1.01\) by (2).
With the start restriction (5),
\[
 90.75>1.01\cdot85.75,\qquad 156.75>1.01\cdot151.75
\]
show that \(J\) strictly increases between middles from type 7 too.
All cases with \(J\ge0\) therefore force a strictly larger
nonnegative value at the following middle. This is impossible as
\(J\to0\), proving (6). It follows in particular that
\[
                         n\in\{0,4,6,7\}.               \tag{7}
\]

## 5. The range \(\kappa\ge0.01\)

Here all starts are in \(\mathcal D\). If a middle is 0, the
next start must also be 0, and \(t<0.991\) forces a strict
decrease of every tied gate from middle to middle. The negative
gates would stay negative and strictly decrease forever. Therefore
every middle is in \(\mathcal U\). All its projections in the
table strictly exceed all corresponding projections of the next
start. Again the three gates strictly decrease from middle to
middle, so their convergence to zero forces all of them positive.
Thus \(n=7\) on the tail.

Take \(q_*=0.65\) at length five and \(q_*=0.847\) at length six.
For \(q>q_*\), \(r>q_*-0.0001\) gives \(rD_7>\max_{m\in\mathcal D}D_m\).
Consequently \(U\) strictly decreases between starts, so \(U>0\)
there. The remaining start masks are 1 and 3. A transition
\(1\to3\) between starts requires \(r\le E_1/E_7+o(1)\), and
\(3\to1\) requires \(r\ge E_3/E_7-o(1)\). The gap exceeds
\(0.04\) in both lengths, so by (4) both cannot recur. The resulting
periodic mask is excluded almost surely.

For \(q\le q_*\) the table gives
\(rE_7<\min_{m\in\mathcal D}E_m\). Thus \(V\) strictly increases
between starts and is negative there. There are only two possible
start masks, 0 and 1. We bound the volume of the resulting words.

When \(q\le0.83\), there are at most two words per pair.
If \(0.83<q\le0.847\), necessarily in length six in the present
case, the start pattern \(0,1,1\) is impossible on a late tail.
Indeed a start 0 has \(U<0\), and the pair change in units
\(\eta s A\) is
\(33-39r+o(1)<1\). At a following start 1 the pair change in
units \(\eta s A_+\) is \(27-39r_++o(1)<-5\).
Also \(A_+/A=rt>(0.8299)^2\). Thus the third start has \(U<0\).
The forbidden pattern leaves at most 12 words of four pairs,
since the four words containing \(011\) in positions \(1,2,3\)
or \(2,3,4\) are distinct.

For clarity, let \(k=1,\ N=2\) for the first word bound and
\(k=4,\ N=12\) for the second. By (4),
\(\limsup|R_i-q|<0.0015q\), since \(\kappa\ge0.153\) and
\(q>1/(256\cdot36)\). Choose rational \(0<b<q<d<1\)
with \(R_i\le d\) eventually and \(N d^{6k}<b^{2k}\).
One may start with \(b=0.998q,\ d=1.002q\) and perturb slightly,
since
\[
 2(0.83)^4(1.002)^6<(0.998)^2,\qquad
 12(0.847)^{16}(1.002)^{24}<(0.998)^8 .
\]

At the limit the analytic extension of each possible mask step
has absolute Jacobian determinant \(q+\eta^2\|h_j\|^2>b\).
Localize to a bounded neighborhood where every extension is
injective and has absolute determinant at least \(b\), using
the inverse function theorem. Consider tails in the neighborhood
from a positive start satisfying the word and ratio bounds.
The choices admit countably many neighborhoods, rational bounds
and tail starts. After \(2kl\) steps the readout magnitude and
distance of the hidden vector to the limiting line are both
\(O(d^{2kl})\), by summing the remaining hidden displacements
bounded by \(\eta B|a_i|\). The constants are uniform on this
localization. The terminal states have volume \(O(d^{6kl})\),
using the readout and two hidden coordinates transverse to the
line. For each prescribed word, injectivity and change of variables
cost at most \(b^{-2kl}\) in inverse volume. Summing over at
most \(N^l\) words gives a bound tending to zero.
Finite-time absolute continuity proves nullity. This elementary
word bound uses the same volume principle as
[the weak itinerary argument](SCALAR-SWITCH-ENTROPY.md).

## 6. The range \(\kappa<0.01\)

### A pair of type \(4,7\) cannot be entered late

Suppose the next pair has start 4 and middle 7. As in Section 4,
at that next start \(0<W<-U\le(39+o(1))\eta s A_+\), and
\(H\le2000\eta s^2 A_+\).
The change of \(\eta H\) from the present middle to the next
start is bounded by \(\eta^2 B^2 C\). Hence
\[
                   t\le q+o(1)+\eta^2B^2+2000\eta^2s^2t
\]
and \(t<1.01\) on the late tail. The present middle must have
\(W>0\), as \(W\) decreases on the negative step.
A middle of type 6 is impossible, since the change of \(U\)
up to the next middle in units \(\eta s C\) is
\(-D_6+tD_4+o(1)<0\), and \(U\) would have to turn positive.
A middle of type 4 has \(U<-W\) there and
\(W\ge (F_4-o(1))\eta s C\), since the next start still has
\(W>0\). But the increase of \(U\) up to the next middle
is at most \((0.01 D_4+o(1))\eta s C\), again impossible.

Thus the current middle is 7. If it followed a start in
\(\mathcal D\), \(r>0.989\) by Section 4, while
\(W\) at the next start would be at most
\[
 \eta s A\left(\max_{j\in\mathcal D}F_j-0.989 F_7+o(1)\right)<0.
\]
Hence the current pair must already be \(4,7\).
This proves that either such pairs are absent eventually or they
constitute the eventual period. The latter case is null.

### A concave function at positive starts

Set \(g_0=D_0/F_0,\ g_4=D_4/F_4\) and put
\[
       \Phi(u)=\min\{U-g_0 W,\ U-g_4 W\}.
\]
The table gives \(0<g_0<g_4<1\). The function equals the first
linear form for \(W<0\) and the second for \(W>0\). Both linear
forms have strictly positive product with \(v\) in (1), since
\(X\cdot v>g_4 Z\cdot v\). Consequently the quadratic correction
of (1) gives a strict decrease relative to the linear part on
both forms for all late steps. By concavity we may upper-bound
the change at each step by applying the form at its initial state
to its displacement.

At a positive start in \(\mathcal D\) the first form is nonpositive
on \(h_m\), by \(D_m/F_m\le g_0\). At a start 4 the second form
annihilates \(h_4\). At a middle 0 the first form annihilates
\(h_0\). At a middle 4 or 6 the second form is nonnegative on
\(h_n\), since \(D_6/F_6>g_4\), and the step has negative sign.
Thus in every pair with middle other than 7 the function strictly
decreases at both steps by (1), (5), (7).

A middle 7 on this tail starts from \(\mathcal D\) since the pair
\(4,7\) has been removed. Its next start also belongs to
\(\mathcal D\), by the same estimate
\(\max_{j\in\mathcal D}F_j-0.989F_7<0\).
Evaluate the change over the entire pair with the first form,
which agrees with \(\Phi\) at both endpoints. The positive step
has nonpositive linear term and the negative step strictly
negative linear term because \(D_7/F_7>g_0\).
This proves strict decrease between starts in every case.

Since \(\Phi\) tends to zero, it must be strictly positive at
late starts. That excludes start 4, where \(U<0<W\).
At the remaining starts \(W<0,\ U>g_0 W\), implying
\(H=s(-\xi_m U+\zeta_m W)<0\) and therefore \(r>0.989\).
A middle 0 would also have \(\Phi>0\) because \(\Phi\)
decreases from there to the next positive start. This gives
\(H<0\) at that middle, contrary to Section 4.
Thus \(n\in\mathcal U\) throughout the tail. But
\(\max_{j\in\mathcal D}F_j-0.989\min_{j\in\mathcal U}F_j<0\)
in each table. The negative gate \(W\) would strictly decrease
between starts and could not tend to zero. This finishes the proof.

The argument only excludes the specified oblique triple-tie
direction. It requires neither a limit interchange in the step
parameter nor a hypothesis on the distribution of limiting
curvatures.
