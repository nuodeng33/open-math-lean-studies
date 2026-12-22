# A global order test on the real one-mark curve at degree 44

Use [TWO-WEAK-7](TWO-WEAK-7.md), [PENCIL-44](PENCIL-44.md) and [MARKED-CURVE](MARKED-CURVE.md). The target $Y$ is centered,
monic and general. All algebraic exceptional sets below can be fixed
before the target, including when the real labels chosen later depend
on $Y$. The two quartic coefficients are $L=X^4+dX^2+eX$.

**Results.**

1. The whole one-mark curve has only finitely many actual markings
   at each fixed $d$. Dominance and a dimension count suffice for
   this statement. The stronger calculation in §2 excludes all
   contracted divisors in the ordered finite-position chart.
2. Use the ordinary real branches of this curve over the $d$-axis.
   Keep two different positions whose weak points are on the same
   connected regular branch over $e$ at the given $d$, as defined in
   §3. A reversal of their $e$-order anywhere along such a continued
   pair forces an actual seven-product program for $Y$.
3. More strongly, subdivide only at equal **slopes** $de/dd$ and at
   the boundaries of the pairing domains. The number of strict endpoint
   sign reversals in §4 is the exact number of unlabelled genuine
   programs on the ordinary incidence. The count uses no orientation
   cancellation, even for self-intersections of one component.

This test ranges over every connected real branch. It reduces the real question to a one-dimensional
order obstruction. It remains unknown whether an order reversal must
occur for every general target. Equality of $d,e$ on two unrelated
weak branches is insufficient.

## 1. Single markings and the elementary finiteness proof

Write $S=X^2,Q=X^4$, and keep $H,T,V$ as in [TWO-WEAK-7](TWO-WEAK-7.md).
At a finite position use the two ordered inputs
$T+A,T+B$ with $A,B\in\langle H,Q,S,X\rangle$.
Write the weak data as
$$
 G=H^2(L+c)+HP+R,\quad P,R\in\Pi_6,\qquad
 F=(T+A)(T+B)+\zeta G+f,\quad f\in V,\qquad
 Y=FG+W,\quad W\in V.
$$
The marked pencil position is $\ell=-\zeta$, so this tests one
actual product modulo the old space. The 44-dimensional ordered
chart maps to $(Y,d)$ of dimension 44. On $h\ne0$ it is the same
chart as the finite marks in [MARKED-CURVE](MARKED-CURVE.md), keeping the two input
orders. It is dominant by [ONE-DIRECTION](ONE-DIRECTION.md) §1 or the determinant in
§2. For any dominant generically finite morphism of irreducible
spaces of dimension 44 the values with positive-dimensional fiber
have dimension at most 42. Otherwise a nondense stratum of dimension
at least 43 has preimage dimension at least 44, impossible by
irreducibility. The projection of this exceptional locus to $Y$
therefore has dimension at most 42, which proves simultaneous
finiteness for every $d$ at a general $Y$.

The infinite-position locus has total dimension 43 by [MARKED-CURVE](MARKED-CURVE.md)
and hence only finite fibers at general $Y$, or no such fibers.
The actual prefix at $h=0$ cannot occur by the dimension bound of
that reference. This completes the elementary assertion.

## 2. No contracted divisor and simple finite critical points

Copy $d,\alpha,\beta,\gamma$ to the target, where
$(\alpha,\beta,\gamma)=[Y]$ denotes the logarithmic drops $2,3,5$.
The upper octic entries are uniquely
$$
 u=(\alpha-3d)/4,\qquad v=(\beta-3e)/4,\qquad
 w_3=uv+(\gamma+3de)/4.
$$
The 40 other inputs, in order, are
$$
 e,b_4,b_2,b_1;\quad A_4',B_4';\quad\zeta,f;\quad c,P,R;\quad W.
$$
Here $A_4',B_4'$ stand for the two lists of four coefficients of
$A,B$ on $(H,Q,S,X)$, and the two six-term lists use
$(T,H,Q,S,X,1)$. Each of $P,R$ is ordered from degree zero up.
Use output rows $40,38,\ldots,0$ with 39 omitted, as in [TWO-WEAK-7](TWO-WEAK-7.md).

Let $A_d$ denote the 40 by 40 derivative with these four parameters
fixed, in the usual convention of one row per output. Put
$J_d=\det A_d$ and
$R_d=\nabla J_d\cdot\operatorname{adj}(A_d)e_3$, with the gradient
on the 40 inputs and $e_3$ selecting degree three. The weights on
the copied parameters are $2,2,3,5$, and the weights on the first
four variable entries are $3,4,6,7$. The two shift lists have
weights $4,8,10,11$ each. The other weights are the respective
degree deficits in $F,G,Y$. Thus $J_d,R_d$ have weights 349 and 657.

Use the weighted-line method of [TWO-WEAK-7](TWO-WEAK-7.md) §2 on all 44 inputs.
The integers are the first 44 entries of each 45-entry list there.
The two specialized polynomials modulo 65537 attain degrees 349 and
657, the determinant at the leading input is 2064 and the gcd is 1.
With $d,\alpha,\beta,\gamma$ fixed, the moving $H,L$ are affine,
$T$ has degree at most two, $F$ at most four and $G$ at most three.
The directional derivative formula on the six symmetric points used
in the script is exact through degree six by even cancellation.
Thus all interpolation bounds hold. See [onediv7.py](onediv7.py) and
[replay](weak-seven-replay.txt). The script imports [weakdiv7.py](weakdiv7.py).
By the weighted-degree and tangent argument of [TWO-WEAK-7](TWO-WEAK-7.md) §2 the
map contracts no divisor. In fact its positive-dimensional fiber
values have dimension at most 41, one less than needed in §1.

The same calculation gives a little more. At every finite ordinary
critical point outside a codimension-two source exception,
$R_d\ne0$. The Jacobian has corank one there, the differential of
its determinant is nonzero in its kernel direction, and its cokernel
does not annihilate output row three. Such a point is a simple fold
of the full square map. On a general $Y$ the source exception is
absent by dimension, and the map to $Y$ alone is a submersion along
the whole finite marking curve by generic smoothness. Consequently
each finite critical point of $d$ on that curve is a simple critical
point. Indeed the derivative to $Y$ is onto, so the extra output $d$
is transverse to the critical image. Restriction to fixed $Y$ retains
the nonzero second derivative in the kernel direction. This conclusion
does not rule out escapes at finite $d$.

At **every** genuine pair above a general $Y$, the two marked
derivatives at fixed $d$ and the weak derivative at fixed $(d,e)$
are all invertible. The additional script [crosscheck7.py](crosscheck7.py) makes two
genuine products at one common point, reconstructs both ordered
single-mark charts and the weak chart by monic division, and checks
the three derivative formulas by independent forward differences.
The three determinants modulo 65537 in the [replay](weak-seven-replay.txt) are $63270,40404$ and $137$ respectively.
Thus the three nonvanishings hold on a
common dense open set of the irreducible 43-dimensional ordered
two-mark source of [MARKED-CURVE](MARKED-CURVE.md) §3. Finite input exchanges preserve
rank. The remaining locus cannot map dominantly to the target.
In particular the conclusions concern all true pairs, including those
on other components of the one-mark curve.

## 3. Keeping the identity of the weak solution

For fixed general $Y$ let $\Sigma^\circ$ be the real weak surface
where $h\ne0$ and the weak derivative at fixed $(d,e)$ is invertible.
Projection to $(d,e)$ is a local real analytic isomorphism there.
For each real $d$, every connected component of
$\Sigma^\circ\cap\{d\text{ fixed}\}$ maps injectively by $e$ to
an open interval. Indeed it is a smooth one-dimensional manifold
on which $de$ has no zero. A circle is impossible by compactness,
and on an interval $e$ is strictly monotone. No properness is needed.

Let $\Gamma^\circ$ be the real unordered finite markings over
$\Sigma^\circ$ with $J_d\ne0$ and the ordinary nonzero input guards
of [PENCIL-44](PENCIL-44.md). They include every genuine pair by §2 and that reference.
For example one can order the two inputs by requiring the $H$ entry
of their difference to be positive, removing duplicate signs.
Write $\pi:\Gamma^\circ\to\Sigma^\circ$ for forgetting the mark.
The $d$ coordinate is a local analytic parameter on $\Gamma^\circ$.

Consider the ordered pairs $(m_1,m_2)$ on this ordinary locus with
$$
  d(m_1)=d(m_2),\qquad \ell(m_1)<\ell(m_2),\qquad
  \pi(m_1),\pi(m_2)\text{ in the same connected component of }
       \Sigma^\circ\cap\{d=d(m_1)\}.
$$
Call this set $\mathcal P$. In particular the last condition is
checked on the **weak** regular slice. Requiring the two markings
to belong to the same component of the marking curve would not give
this test. The component relation in a semialgebraic family is
semialgebraic by finite semialgebraic trivialization.

The same-component relation here is also open in the fiber product of
the two ordinary curves over $d$. At a given pair use the compact
segment in its regular weak component joining the two $e$ values.
Cover it by finitely many local inverse charts of $(d,e)$, ordered
with consecutive overlaps. After shrinking the $d$ interval and
allowing slight changes of the two endpoint values, the charts still
connect the two weak points. For a segment of zero length use a
single local inverse chart. This proves the assertion without a
global assignment of weak sheets.

Thus $\mathcal P$ is a smooth semialgebraic curve, possibly empty or
disconnected, with $d$ a local coordinate. Each component maps
one-to-one to an open interval of the $d$-axis. There are finitely
many such components. They may have unbounded ends, forbidden
endpoints or changes of the available weak branch at their boundaries.

## 4. A noncancelling global test

On each component interval put
$$
                 q(d)=e(m_1(d))-e(m_2(d)).
$$
A zero is exactly a genuine pair. Necessity uses §2. For sufficiency,
the common regular weak component has a one-to-one coordinate $e$,
so at a zero the exact weak data $H,L,F,G,W$ agree. The two distinct
finite real positions then give two actual products. Their span modulo
$V$ supplies $F,G$ and the terminal multiplication gives $Y$.
All rows agree. The strict position order and the removal of input
exchange count every unlabelled pair exactly once.

Every zero of $q$ is simple. By [MARKED-CURVE](MARKED-CURVE.md) §3 the two marking tangents
project to different lines in the weak tangent plane at a true pair.
The coordinates $(d,e)$ are locally invertible there, and both tangent
lines have nonzero $d$ derivative. Their $e$ slopes therefore differ.
In particular no component can have $q$ identically zero.

For an explicit slope formula let $c_d$ be the derivative of the forty
output rows with respect to the copied $d$ at fixed $\alpha,\beta,\gamma$
and all other variables of §2. Let $A_d[e\leftarrow c_d]$ replace the
first input column by that derivative. Then
$$
                  \frac{de}{dd}=-\frac{\det A_d[e\leftarrow c_d]}{J_d}
$$
by implicit differentiation at fixed $Y$. This uses only one mark
at a time.

Split every nonconstant component interval at the equal-slope points
of the two lifts. There are finitely many because $q$ is analytic and
semialgebraic. A constant component has a nonzero value and contributes
nothing. On each remaining open interval $I$ the derivative of $q$
has constant strict sign. Let $q_I^-,q_I^+$ be its extended-real limits
from inside at the two ends. The exact count is
$$
 \#\{\text{unlabelled genuine pairs over }Y\}
    =\sum_I {\bf1}\{q_I^-<0<q_I^+\text{ or }q_I^+<0<q_I^-\}.
$$
Each strict reversal gives exactly one zero on the interval.
No zero occurs at an interior equal-slope cut, by transversality.
A zero limit at a missing endpoint does not count. Distinct pairs
on one connected component cannot cancel in this formula. The test
uses slope coincidences and one-sided limits on regular continuations,
and never presumes that an unbounded real branch closes through its
point at infinity.

In particular an open gap requires order preservation on all these
intervals for every general target in that gap. A failure of order
preservation even once gives an actual program at the tested target.
The result does not prove that such failure is unavoidable.

## 5. Two real discriminants with no false simultaneous collision

The finiteness in §1 permits a different test which avoids deciding
whether two weak lifts are on the same continuation. The following
form is fiberwise and does not require a proper complex projection.

For a fixed real $d$ keep all ordinary real unlabelled single marks
as in §3. For each record a vector $v$ consisting of $e$, the six
octic entries, and the coefficients of $F,G$. Use the same order
throughout and set $P_c(v)=\sum_{j=0}^{n-1} v_j c^j$. Form
$$
                  D_c(d)=\operatorname{disc}_Z
                     \prod_m \big(Z-P_c(v(m))\big) .
$$
The product is indexed by the **distinct actual markings**, never
by scheme lengths or the two input orders. Use value one if there
are fewer than two marks. This real fiberwise discriminant need not be a polynomial in $d$.

For every general target, simultaneously for **every** real $d$,
a genuine pair with that value of $d$ exists if and only if
$$
                         D_{Y_2}(d)=D_{Y_4}(d)=0 .
$$
Here $Y_2,Y_4$ are two of the four freely readable entries.
For a genuine pair the weak records coincide. Conversely at a fixed
$d$ without a genuine pair all records are distinct. Indeed the
ordinary guard gives unique unordered inputs at a fixed position,
and equal records at different positions give the desired pair.
For distinct records only finitely many $c$ produce a collision,
since they are roots of nonzero real polynomials.

For the uniform quantifier, the entire list of markings except the
readout $W$ is unchanged by independently varying $Y_2,Y_4$. The
regularity guards are unchanged because these readout coefficients
do not occur in the nonconstant column derivatives. Keep the other
41 target coordinates fixed. Over the general part of that base
the lists are finite for every $d$ by §1 and this invariance.
The semialgebraic locus of spurious simultaneous collisions has
finite fibers in $(Y_2,Y_4)$ over the 41 other entries and $d$.
Consequently its total dimension is at most 42, even when the two
collisions involve different pairs. Projecting out $d$ and removing
the resulting proper algebraic exceptional set proves the assertion.
In particular this test needs neither a fixed bound on the size of
a branch nor the assumption that no other branch escapes at the
tested $d$. It is still necessary to decide whether a simultaneous
zero must occur somewhere on the real axis.

## 6. Uniform size of the ordinary finite lists

Applying [TWO-WEAK-7](TWO-WEAK-7.md) §4 to the finite marking chart gives at most
the integer part of $19205647563878685/5767168$ ordered points at
each fixed $d$ above every general target. Thus there are at most
1,665,084,801 distinct ordinary unordered marks in a fiber, since
input exchange is free there. These bounds are intentionally crude.
They require no control of points escaping along other values of $d$.
