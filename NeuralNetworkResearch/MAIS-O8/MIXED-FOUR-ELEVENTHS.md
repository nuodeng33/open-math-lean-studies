# O8 — the mixed triple tie at diversity \(4/11\)

**Theorem.** Take the original width-one logistic iteration at \(L=4\)
and \(\varepsilon=4/11\). For all sufficiently small fixed positive
steps, the event of infinitely many readout reversals and convergence
to \((0,u_*)\) with \(u_*\) a positive multiple of \((-2,1,0)\)
has measure zero under any absolutely continuous initial law.

The proof splits at the limiting scalar curvature \(Q=1.44\).
At or below that value a count of mask words and the codimension of the
limiting ray give a volume bound. Above it we show that convergence
forces an eventually fixed or two-periodic mask, or a contradiction.

## 1. Setup

Use the hypotheses and conclusions of
[the endpoint argument](REVERSAL-ENDPOINTS.md) and
[the alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md).
Discard their null sets and all finite-time ties. The readout signs
on the tail alternate strictly. Write \(A_i=|a_i|\),
\(H(u)=\tfrac12\sum_j\omega_j y_j[u\cdot x_j]_+\), and
\[
 Q=\tfrac\eta4\sum_j\omega_j[u_*\cdot x_j]_+^2,\qquad
 q=Q-1,\qquad \kappa=1-q .
\]
In particular \(1/(256\cdot16)<q<1\). Use \(B=9\) and
\(0<\eta\le1/(512B^3)\) in addition to the earlier small-step
conditions. Here \(s=1/88\), since the weights divided by two are
\(s\) off the top row and \(8s\) on it.

For the hidden coordinates \(u=(u_0,u_1,u_2)\) set
\[
 X=u_0+2u_1,\qquad W=u_2,\qquad Z_j=X+jW\quad(j=1,3,4).
\]
In the gate table we index only the tied inputs,
\(x_j=(1,2,j)\) for \(j=1,3,4\), with labels
\(-,+,+\). The strict active set consists of the inputs with
\(p>2\). Code the tied mask by
\(m=\mathbf1_{Z_1>0}+2\mathbf1_{Z_3>0}+4\mathbf1_{Z_4>0}\).
Linearity in \(j\) excludes masks 2 and 5. The masked gradient at
zero logits is \(h_m=s(f_m,2f_m,g_m)\). At the current state
\(H=h_m\cdot u=s(f_m X+g_m W)\). The following table includes its
projections in units of \(s\).

| \(m\) | \(f_m\) | \(g_m\) | \(x_1\) | \(x_3\) | \(x_4\) | \(\|h_m\|^2/s^2\) |
|---:|---:|---:|---:|---:|---:|---:|
|0|3|23|38|84|107|574|
|1|2|22|32|76|98|504|
|3|3|25|40|90|115|670|
|4|11|55|110|220|275|3630|
|6|12|58|118|234|292|4084|
|7|11|57|112|226|283|3854|

Indeed the strict active signed sum in these units is
\((3,6,23)\), and the possible additions are \(-x_1,x_3,8x_4\).
For use below, the true hidden step on this bounded tail is
\[
 \Delta u=\eta a h_m-\eta a^2(v+o(1)),\qquad
 v=\tfrac14\sum_i\omega_i[u_*\cdot x_i]_+ x_i.
                                                               \tag{1}
\]
If \(u_*=\rho(-2,1,0)\), the strict sum gives
\(v=(\rho/176)(16,54,47)\). The formula follows from the
mean-value expansion of the sigmoid. Consequently every tied gate
increases at a positive step and decreases at a negative one.
In the table's units, a step of magnitude \(D\) changes a tied
gate by its signed projection times \(\eta sD\), with an
\(o(\eta sD)\) error. The corresponding entries for \(X,W\) are
\(5f_m,g_m\). All limits here are on a fixed trajectory with a
fixed positive step.

Pair a positive readout \(A\) and the following negative readout
\(-C\). Call these the start and the middle. A plus subscript
denotes the next pair, so the four consecutive magnitudes are
\(A,C,A_+,C_+\). Write \(r=C/A,\ t=A_+/C\) and distinguish the
start and middle masks by \(m,n\). The middle contains the start.
We use the hierarchy
\[
 \mathcal D=\{0,1,3\}\quad(Z_4<0),\qquad
 \mathcal U=\{4,6,7\}\quad(Z_4>0).
\]

Here are the scalar estimates used throughout. On arbitrary steps,
put \(q_i=Q_i-1\) in the exact formula
\(a_{i+1}=-q_i a_i+\eta H(u_i)\) of the endpoint argument.
Then \(q_i\to q\). Define
\[
 \delta_i=\eta(H(u_{i+1})-H(u_i))/a_i,\qquad
 R_i=A_{i+1}/A_i .
\]
By the Lipschitz bound on \(H\) and the hidden step,
\(|\delta_i|\le\eta^2 B^2<10^{-8}\). Elimination of \(H\) gives
\[
 R_i(1-q_{i+1}+R_{i+1})=q_i+\delta_i,\qquad
 r=q_i-\eta H(u_i)/A,\qquad t=q_{i+1}+\eta H(u_{i+1})/C  \tag{2}
\]
where the last two formulas use a positive start at \(i\).
All ratios are bounded above and away from zero on a late tail,
by the first formula and \(\kappa>0\).

If \(\kappa\ge0.01\), then
\[
                     |R_i-q|<0.001                      \tag{3}
\]
eventually. In fact the lower and upper limits \(a,b\) of the ratios
satisfy \(b(\kappa+a)\le q+10^{-8}\) and
\(a(\kappa+b)\ge q-10^{-8}\). Thus \(b-a\le2\cdot10^{-6}\).
Using
\((R_i-q)(1+R_i)=R_i(\kappa+R_i)-q\) in (2) proves (3).
For smaller \(\kappa\) we also use
\[
 \begin{split}
 A_+/A &=q+\delta_i-\kappa r+o(1),\\
 (r_+-r)A_+/A&=
 r(\delta_{i+1}-\delta_i)
 -\kappa(q+\delta_i-\kappa r-r^2)+o(1).
 \end{split}                                            \tag{4}
\]
These follow by two applications of (2). No estimate of the ratio
by \(q\) near \(\kappa=0\) is assumed.

## 2. Volume for \(q\le0.44\)

There are exactly 17 possible ordered pairs of masks using just
the inclusion \(m\subseteq n\). The six possible starts in table
order have respectively \(6,3,2,3,2,1\) supersets.

For each possible limit with \(q\le0.44\), choose constants
\(0<b<q<d<1\) with \(17d^6<b^2\). They can be chosen rational.
This is possible since \(17(0.44)^4<1\). In making this choice,
allow the ratio estimate its actual nonzero error. For example
one may first take \(b=0.99q,\ d=1.02q\) and then perturb slightly.
For \(\kappa\ge0.56\), the proof of (3) gives
\(\limsup|R_i-q|\le10^{-8}+2\cdot10^{-8}/0.56<0.01q\)
by the uniform lower bound on \(q\). Hence \(R_i\le d\)
eventually.

At the limit, the analytic extension of a mask step fixes
\((0,u_*)\) and its Jacobian is
\[
 \begin{pmatrix}-q&\eta h_m^\top\\ \eta h_m&I\end{pmatrix}.
\]
Its absolute determinant is \(q+\eta^2\|h_m\|^2>b\).
Take a small bounded open neighborhood where every one of the six
extensions is injective and has absolute determinant at least \(b\).
This is possible by the inverse function theorem and finiteness.
Localize to trajectories in this neighborhood from a positive start
onwards with \(R_i\le d\) throughout. We may use countable
neighborhood covers, countably many rational choices of \(b,d\),
and countably many starting times.

After \(2j\) steps, \(A_{2j}\le C_0 d^{2j}\) with a common
\(C_0\) from the bounded neighborhood. The distance in the hidden
coordinates to the limiting ray is at most
\(\eta B C_0 d^{2j}/(1-d)\), by summing the future steps.
In four-dimensional parameter space the terminal states thus have
volume \(O(d^{6j})\). Indeed the scalar readout and the two hidden
coordinates perpendicular to the ray are each \(O(d^{2j})\),
while the coordinate along the ray stays bounded. For any prescribed
word of \(j\) pairs the composition is injective on its restricted
domain and costs at most \(b^{-2j}\) in inverse volume. Summing over
words gives an initial volume \(O((17d^6/b^2)^j)\), tending to zero.
Finite-time absolute continuity and the countable localizations
exclude this range almost surely.

## 3. Stabilization of the top tied gate at positive starts

In the rest of the proof \(q>0.44\). From the energy identity
about the limiting point in the alternation theorem and the
smallest squared norm in the table,
\[
                    \kappa\ge252\eta^2s^2 .             \tag{5}
\]
Otherwise the energy would strictly increase on a late tail despite
convergence to zero.

A transition of start masks from \(\mathcal D\) to \(\mathcal U\)
requires \(n\in\mathcal U\) and
\[
                       r\le115/275+o(1).
\]
This is impossible by (3) if \(\kappa\ge0.01\). For
\(\kappa<0.01\) it gives \(r_+<0.43\) on a late tail by (4).
Indeed for \(r\le0.42\) the first denominator \(A_+/A\) is
above \(0.98\), the parenthesis after \(-\kappa\) is positive,
and the two \(\delta\)'s are bounded by \(10^{-8}\).

Still with \(\kappa<0.01\), suppose \(m\in\mathcal U\) and
\(r\le0.43\). Both steps leave
the next start in \(\mathcal U\), and the pair change in every
tied gate is strictly positive by the table. On this pair all
values of \(Z_4\) along the hidden step segments are positive.
Hence both \(\delta_i,\delta_{i+1}\) are, up to \(o(1)\), in
\(\eta^2s^2[3630,4084]\). To see this, integrate \(H\) along
each straight step. Its slopes are among the three gradients
of \(\mathcal U\). Their pairwise inner products in the table's
units are between 3630 and 4084, by the componentwise bounds.
Now \(q+\delta_i-\kappa r-r^2>0.80\) eventually. The numerator
on the right in (4) is bounded above by
\[
        0.43\cdot454\eta^2s^2-0.80\kappa+o(1)<0
\]
by (5). Thus the ratio bound persists and \(Z_4\) at the starts
increases from a positive value, contradicting its limit zero.
This excludes arbitrarily late entries into \(\mathcal U\). The
start masks are therefore eventually all in one of the two classes.

## 4. Starts in \(\mathcal U\)

Suppose first \(\kappa\ge0.01\), so \(r,t<0.991\) on a tail
by (3). A start of type 6 or 7 can only be followed in the middle
by the same mask or by 7. In either case the start gradient
dominates the middle one componentwise. All three tied gates
therefore increase across the pair. The start stays of type 6 or
7 with a positive increasing \(Z_4\), which is impossible.
Thus \(m=4\) throughout a late tail. Between consecutive middles,
the first step has mask in \(\mathcal U\) and the second uses
mask 4. Since all projections of the former are at least those of
mask 4, the bound on \(t\) forces every tied gate to decrease
strictly at the middles. They tend to zero and hence are positive
there. This gives \(n=7\) eventually.

Now suppose \(\kappa<0.01\). If \(m=6\) or \(7\) and
\(H\ge0\) at the start, (2) gives \(r\le1-\kappa/2\) eventually.
Componentwise dominance as above gives strict increases in both
\(X,W\) across the pair. The function \(H\) increases as well
because its slopes in these two coordinates are positive on every
piece. These properties persist and give the same contradiction.
Mask 6 always has \(W>0,\ X>-3W\), hence \(H>0\).
It cannot occur at a late start.

For \(m=4\), \(W>0\) and \(-4W<X<-3W\), so \(H>0\) and \(r<1\)
on a late tail. If also \(n=7\), the positive step must activate
\(Z_1\) from \(Z_1<-2W\). This gives
\[
 W\le(55+o(1))\eta s A,\qquad
 0<H\le(1210+o(1))\eta s^2 A                            \tag{6}
\]
at the start. Consequently \(r>0.989\) by (2). A transition from
\(m=4\) to \(m_+=7\) would require this middle and
\(r\le110/112+o(1)\), which contradicts that bound. Thus either
the start is always 7 eventually, giving a fixed mask, or it is
always 4. Take the latter case.

A transition to \(n_+=7\) implies \(t<1.01\) on a late tail.
Indeed (6) holds at the next start, and the change of \(\eta H\)
from the present middle to that start is bounded by
\(\eta^2B^2 C\). Hence
\[
 t\le q+o(1)+\eta^2B^2+(1210+o(1))\eta^2s^2 t.
\]
Entry from \(n=6\) is then impossible since \(Z_1\) changes
between middles by \(\eta s C(-118+110t+o(1))<0\).
For \(n=4\), the middle has
\(W\ge(55-o(1))\eta s A\), hence
\(Z_1<-2W\le-(110-o(1))\eta s A\).
The change to the next middle is at most
\((1.1+o(1))\eta s C\), where \(C<A\). Thus entry from \(n=4\)
is impossible as well.

If \(n=7\) is eventually absent, use the linear functional \(W-X\).
It is positive at starts of type 4. Its value on \(h_4\) is zero,
on \(h_6\) it is \(-2s\), and on \(v\) it is
\((47-124)\rho/176<0\). Since mask 6 can occur only on the
negative step, (1) makes the functional strictly increasing on
this tail. This contradicts convergence to zero. Therefore the
only remaining possibility with \(m=4\) is \(n=7\) eventually.

In all cases of this section the resulting fixed mask or alternating
masks \(4,7\) are excluded almost surely by
[the two-step null-basin argument, Section 4](PERIOD-TWO-EXCLUSION.md).
The gradients \((11,22,55)\) and \((11,22,57)\) are independent.

## 5. Starts in \(\mathcal D\)

Suppose \(m\in\mathcal D\) at every late start. We first exclude
the two middle masks 1 and 3. This argument works throughout
\(q>0.44\).

### 5.1. Restrictions on middle transitions

At a middle with \(n=0\), one must have \(H>0\). Otherwise (2)
gives \(t\le1-\kappa/2\) on the tail, the next start is also 0,
and all tied gates as well as \(H\) strictly decrease from middle
to middle. This repeats, contradicting convergence. In particular
\[
                  n=0\quad\Longrightarrow\quad W>0,     \tag{7}
\]
since \(X+W<0\) and \(3X+23W>0\).

When \(n=1\) or \(3\), \(Z_1>0>Z_4\), so
\(W<0,\ -W<X<-4W\), and \(H<0\). Thus \(t\le1-\kappa/2\).
If \(n=3\), the next start gradient is componentwise at most
\(h_3\). Both \(X,W\) decrease between middles, so \(n_+\)
is still 1 or 3 by (7) and \(Z_4<0\). For \(n=1\), the next
start is 1 or 0. If it is 1, both coordinates again decrease
and the same conclusion holds.

It remains to analyze \(n=1,\ m_+=0\). In units of \(\eta s C\)
the changes of \(W,Z_1,Z_4\) to the next middle are, respectively,
\[
          23t-22,\qquad 38t-32,\qquad107t-98             \tag{8}
\]
up to \(o(1)\). Transition to \(n_+=0\) requires
\(t\le32/38+o(1)\) by \(Z_1\), but then \(W\) decreases,
contradicting (7).

Suppose the transition is to \(n_+\in\mathcal U\). It requires
\(t\ge98/107-o(1)\), and \(t\le q+o(1)\) because \(H<0\).
Thus \(q\ge98/107\) if such transitions occur arbitrarily late.
We rule them out on that tail. Since \(t<1\), at the first middle
\[
 -(9+o(1))\eta s C\le Z_4< W<0,\qquad
 0<Z_1<-2W\le(18+o(1))\eta s C.
\]
Here \(Z_4=Z_3+W\) and \(Z_1=Z_3-2W\), with \(Z_3<0\).
It follows from (8) that at the new middle
\[
 W\le(1+o(1))\eta s C,\qquad
 Z_1\le(24+o(1))\eta s C.                               \tag{9}
\]
Both coordinates are also bounded in absolute value by
\(50\eta s C\), since \(0<t<1\).
By the recurrence (2),
\[
 C_+/C=q+\delta_{i+1}-\kappa t+o(1)>0.82
\]
eventually, with \(i\) the current positive-start index. By (9),
\(|X|\le100\eta s C\) and \(|H|\le4100\eta s^2 C\) at the new
middle. Thus \(t_+<1.01\) eventually, by the scalar step there.

Between this new middle in \(\mathcal U\) and the following one,
the negative step has \(W\)-coefficient at least 55 and
\(Z_1\)-coefficient at least 110. The positive step, in
\(\mathcal D\), has the corresponding coefficients at most 25
and 40. Thus at the following middle
\[
 \begin{split}
 W/(\eta s C)&\le 1-(55-25\cdot1.01)\cdot0.82+o(1)<0,\\
 Z_1/(\eta s C)&\le24-(110-40\cdot1.01)\cdot0.82+o(1)<0 .
 \end{split}
\]
These signs give mask 0, contrary to (7). Hence neither 1 nor 3
can leave the set \(\{1,3\}\) on a sufficiently late tail.

### 5.2. A monotone direction for the two middle masks

The functional \(J=(2/5)X-W\) is positive at both middle masks
1 and 3. Its values on \(h_0,h_1,h_3\) in units \(s\) are
\(-17,-18,-19\), respectively. If \(n\in\{1,3\}\), the next
start has a subset of its mask and \(t\le1-\kappa/2\). Therefore
\(J\) strictly increases from this middle to the next one.
By Section 5.1 this persists, contrary to its zero limit. We have
proved that on a late tail
\[
                         n\in\{0,4,6,7\}.               \tag{10}
\]

### 5.3. Excluding the remaining possibilities

If \(\kappa\ge0.01\), (3) gives \(0.439<r,t<0.991\).
A middle of type 0 would be followed by start 0 and a strict
decrease of all tied gates from middle to middle, which would
perpetuate. Therefore \(n\in\mathcal U\) throughout a late tail.
The start-to-start change of \(Z_4\) is then at most
\((115-275\cdot0.439+o(1))\eta s A<0\). This is impossible since
the start has \(Z_4<0\) and its limit is zero.

Suppose instead \(\kappa<0.01\). If the start has \(m=1\) or 3,
then \(H<0\), \(W<0\), and \(r>0.989\) eventually. By (10),
\(n\) must be 7, since \(Z_1\) stays active and \(Z_4\) turns on.
At the middle we have
\[
 W\le(25+o(1))\eta s A,\qquad
 Z_4\le(115+o(1))\eta s A .
\]
Using \(H=s(11Z_4+13W)\), we obtain
\(H\le(1590+o(1))\eta s^2 A\) and hence \(t<1.01\).
The next middle has
\[
 \begin{split}
 W/(\eta s A)&\le25-(57-25\cdot1.01)\cdot0.989+o(1)<0,\\
 Z_4/(\eta s A)&\le115-(283-115\cdot1.01)\cdot0.989+o(1)<0 .
 \end{split}
\]
By (10) this forces \(n_+=0\), contradicting (7).

Thus all late starts have \(m=0\). Consider
\(F=W-(23/15)X\), which annihilates \(h_0\), is strictly negative
on \(h_4,h_6,h_7\), and satisfies
\(F(v)=(47-124\cdot23/15)\rho/176<0\).
Since the only possible nonzero middle masks are in
\(\mathcal U\), (1) makes \(F\) strictly increasing at every
late step. It must be negative as its limit is zero. At any
state of mask 0, the conditions \(W\ge0\) and \(Z_4<0\) would give
\(F>0\). Thus \(W<0\) there, excluding middle mask 0 by (7).
At the starts \(W<0,\ Z_1<0\) give \(H<0\), so \(r>0.989\).
Since \(m=0,\ n\in\mathcal U\), \(Z_4\) strictly decreases
between starts, again contradicting its zero limit.

This finishes the triple-tie proof.

## 6. Consequence for the width-one selection law

For completeness the multiple-tie list at this exact diversity
can be reproduced with the following finite integer computation.
The common weight factor is removed. Every nonzero direction
with at least two ties is a signed primitive cross product, since
distinct training inputs are linearly independent in pairs.

~~~python
from itertools import combinations
from math import gcd

xs = [(1, p, c) for p in range(5) for c in range(1, 5) if p != c]
def dot(x, y):
    return sum(a*b for a, b in zip(x, y))

rays = set()
for (_, p, c), (_, q, d) in combinations(xs, 2):
    z = (p*d-c*q, c-d, q-p)
    for sign in (-1, 1):
        u = tuple(sign*t//gcd(*z) for t in z)
        js = [x for x in xs if dot(u, x) > 0]
        if not js:
            continue
        h = [sum((1 if c > p else -1)*(8 if c == 4 else 1)*x[j]
                 for x in js for _, p, c in [x]) for j in range(3)]
        if dot(u, h) == 0:
            rays.add(u)
assert rays == {(-2, 1, 0), (16, -1, -4)}
~~~

The exclusion of the exceptional diversity values in the preceding
length-four proofs was used to restrict the multiple-tie list.
At \(4/11\) the single-tie sector checks and the corresponding
dynamical arguments still apply. The persistent ray \((16,-1,-4)\)
has \(\alpha=8>4\), so the same proofs for it apply as well.
Specifically, use Sections 1–4 of
[the middle-curvature proof](PERIOD-TWO-EXCLUSION.md) for those
endpoints when \(\kappa\ge4\eta B\), and Sections 1–4 of
[the near-critical proof](LENGTH-FOUR-NEAR-CRITICAL.md) otherwise,
including its finite step restriction for the same-sign slopes.
The extra triple tie is now covered by Sections 1–5 above.

Consequently at \(L=4,\ m=1,\ \varepsilon=4/11\), for every
\(\sigma>0\) and all sufficiently small fixed positive steps, the
readout almost surely changes sign finitely often. By
[the eventual-sign verdict](ALL-DIVERSITY-ORIGIN-MASKS.md),
\[
 \lim_{k\to\infty}q_{4/11}(k;1,\sigma,4,\eta)
  =\sum_{t\ge0}\Pr\{\text{first training death at }t,\
                         f_t(x_*)>0\}.
\]
This is an exact countable probability representation. No effective
two-sided truncation bound or conclusion for several interacting
live neurons is claimed.
