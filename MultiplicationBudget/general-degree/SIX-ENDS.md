# Separating the two ends of the octic axis at degree 32

We work on the real B surface (1) of [SIX-CIRCLE](SIX-CIRCLE.md).
Write $\mathcal S_Y$ for the full level in its 33 affine coordinates
including $h=0$. The input polynomial $Y$ is centered, monic
and general. Denote the two extra coefficients by $a,b$.
The common zero set consists of ordinary B programs.
The four known ends of $\mathcal S_Y$ have oriented degrees
$+1,+1,-1,-1$. The sum alone would allow complete cancellation.

**Theorem.** If $Y$ has no B program the following further conditions
are necessary.

* On the full affine surface there is at least one more end.
  Two separate integer winding tests below must receive contributions
  $-1$ and $+1$ from the other ends in total.
* On deleting $h=0$, there are **two disjoint regions** each containing
  a known end and requiring at least one other end of nonzero degree.
  Such an additional end cannot have all its coordinates bounded.
* Each of these regions has four disjoint real curves, one per
  oriented correction axis, joining the known end to other ends.
  Each curve escapes to infinity in the original affine coordinates
  at both ends. Thus there are at least eight additional tails of
  the single-correction equations. The rays within one region may go
  to the same end of the surface.
* If there is only one additional end on the full surface, that end must admit arbitrarily remote sections with
  at least eight distinct axis crossings and at least four distinct
  points of $h=0$ on each such section.

These are restrictions on a miss in one of the three six-product
families. Finding a genuine B solution suffices for this target.
Ruling out B alone would not rule out A and C.

## 1. Two axes on which the prefix determinant cannot change sign

Use the letters $H,L,T,E,V_8,V$ of [WEAK-SIX](WEAK-SIX.md),
and put
$$
 U=4u-\alpha,\qquad D=4v-\gamma,\qquad
 h_*=(\alpha\gamma+8\chi)/24,\qquad h=\tfrac58 UD+h_*.
$$
Here $\alpha=Y_{30}$, $\gamma=Y_{29}$,
$\chi=Y_{27}-\alpha\gamma$. The formula holds on the entire
enlarged surface by [the head identity](SIX-CIRCLE.md#1-what-the-two-extra-coefficients-do).
We may assume $h_*\ne0$.

**Lemma.** At every point of either $a=0$ or $b=0$ over $Y$ we
have $h\ne0$. On the full surface $h$ can change sign.

Suppose $h=0$. Put $\Phi=X^4+(u-d)X^2+(v-e)X$.
Then $H-L\Phi\in E$ by direct multiplication. Replacing
$H$ by $H+\lambda\Phi$ preserves $V_8$ and $V$ with $L$ fixed,
since $T$ changes by a multiple of $L\Phi$. Choose the fourth
coefficient of $H$ to be zero in this presentation. Thus at most
six parameters specify the two spaces together with $L$, namely
$u,v,d,e,H_2,H_1$ after this choice. The coefficient $H_3$ is
fixed by $h=0$.

If $b=0$, the degree-20 factor $F$ is in $V^2$ even when $a\ne0$.
Here $\dim V^2\le16$. Indeed modulo $V$ use the candidate elements
$T^2,T(H,L,X^2,X),H^2,HX^2,HX,LX^2,LX,X^3$.
At $h=0$ the identity $H-L\Phi\in E$, multiplied by $H$,
expresses $TL$ by the other elements modulo $V$.
Consequently the part of $V^2$ of degree at most 20 has dimension
at most 15 since $T^2$ has degree 24. A monic $F$ with zero
constant takes at most 13 parameters there. The other factor $G$
is a monic twelve in $V$ and $W\in V$. The total count is at most
$6+13+5+6=30$.

If $a=0$, a genuine product modulo $V$ suffices for the first
factor, taking at most $4+3+5=12$ parameters. The factor $G$
now lies in $T+V_8+\langle LX\rangle$, taking at most six
parameters. These descriptions are invariant under the preceding
change of representative, including the zero constant on $F$.
The total count is at most $6+12+6+6=30$ again. Both loci have
nondominant image. On allowing both corrections the rank check in
[SIX-CIRCLE §1](SIX-CIRCLE.md#1-what-the-two-extra-coefficients-do)
shows that the full $h=0$ locus does meet an open set of targets.

## 2. A signed count on the full surface

For $\sigma=\pm1$ put
$$
        \mathcal R_\sigma=\{hh_*<0,\ \sigma U>0\}\subset\mathcal S_Y.
$$
On $hh_*<0$ the sign of $U$ cannot change. In particular in
$\mathcal R_\sigma$ we have
$$
 \operatorname{sgn}D=-\sigma\operatorname{sgn}h_*,
                   \qquad |U D|>\tfrac85|h_*|.
$$
Each region contains exactly one of the four certified ends.

Write $r_+=\max(r,0)$ and define on the full surface
$$
 \begin{aligned}
 w_\sigma&=(-hh_*)_+(\sigma U)_+,\qquad
 c_\sigma=(hh_*)_++(-\sigma U)_+,\\
 C_\sigma&=(w_\sigma a+c_\sigma,\ b).
 \end{aligned}
$$
At a zero of $C_\sigma$ necessarily $b=0$ and $h\ne0$ by the lemma.
On this axis outside $\mathcal R_\sigma$ we have $w_\sigma=0$
and $c_\sigma>0$. Inside the region $w_\sigma>0,c_\sigma=0$.
Consequently $C_\sigma$ has **precisely** the genuine zeros in
$\mathcal R_\sigma$, all with the same local signs as $(a,b)$.
These zeros are isolated and regular by the genuine B determinant
in [SCALAR-67](SCALAR-67.md). The continuous map need only be smooth
near a zero.

On the one selected end $C_\sigma$ has the same winding as $(a,b)$,
by positive rescaling of its first coordinate. On the other three
known ends its first coordinate is strictly positive. Hence the
boundary relation on a compact core of $\mathcal S_Y$ gives
$$
 \sum_{\substack{x\in\mathcal R_\sigma\\a(x)=b(x)=0}}
      \operatorname{sgn}\det D_x(a,b)
     =\sigma+
       \sum_{\text{other ends }E}\operatorname{wind}_E C_\sigma .   \tag{1}
$$
The sum on the right omits **all four** certified ends.
Here and below degrees use the boundary orientation of the core.
The surface is a regular real affine level for general $Y$,
and the positive levels of squared norm sufficiently far out give
circles cutting off its finitely many ends. This follows from
semialgebraicity, the critical-value theorem and normalized gradient
flow on the compact slabs. To prove (1), remove disjoint small discs
around the zeros and use the normalized map to the circle.
The inner orientations give the stated signs. The identity remains
valid on a disconnected level by summing the components.

In particular the absence of B programs forces the remaining winding sums
to be $-\sigma$ for **both** choices. A cancellation between the
four known ends cannot suffice. Interchanging the two coordinates
in the construction gives the same identity for
$(a,w_\sigma b+c_\sigma)$ by the lemma on the other axis.

## 3. Additional ends and actual real curves

Temporarily remove $h=0$ and look at the connected component of
the selected end in each region. If there is no B program, the
normalized pair $(a,b)$ is defined throughout the component.
The boundary relation gives at least one more end with nonzero
winding. A compact core here may use the squared norm plus $h^{-2}$.
Every sufficiently far cross section of an end with nonzero winding
must meet all four coordinate rays. If the end were bounded in
the original affine coordinates, a sequence of these axis points
would converge along a subsequence to a point with $h=0$, forbidden
by §1.

For the more precise statement on the rays, at general $Y$ each
single-correction level $a=0$ or $b=0$ is a smooth one-manifold when
nonempty. This follows by the critical-value theorem on the two
32-dimensional sources, with a semialgebraic exceptional set of
dimension at most 30. In the absence of a common zero, each open
ray preimage is also closed in the full surface. The portions
in $\mathcal R_\sigma$ are both open and closed in their respective
ray preimages by §1 and the product bound on $UD$.

Every selected cylinder meets each ray exactly once per sufficiently
large level of $|u|$, with transverse crossing by
[the interval check](SIX-CIRCLE.md#3-closing-the-curve-and-fixing-the-orientation).
The connected ray curve through this tail is therefore a properly
embedded line. It cannot return to the same cylinder because that
would give two intersections at each sufficiently large level.
It cannot enter the other three known ends either. It stays in
$\mathcal R_\sigma$ and its two tails go to infinity even before
$h=0$ is removed. This proves the eight-tail assertion.

Finally take any additional full end with nonzero degree for
$C_\sigma$. A remote section meets both horizontal rays of that map.
The negative ray must come from $\mathcal R_\sigma$. To see that
both signs of the original horizontal ray are necessary in that
region, one can also replace $+c_\sigma$ by $-c_\sigma$. Its degree
on an individual additional end need not agree a priori. When a
single end supplies all compensation, use (1) for both signs and
for the interchanged construction. Each version has the same known
degrees and zero total degree under the miss hypothesis. Thus the
one end must meet all four original rays in each of the two regions.
Equivalently, if there is only one additional end, all eight proper
lines from the known ends must enter it. On a far circle take one
point in each region. Both paths between them cross $U=0$, where
$hh_*>0$. Each path must cross $h=0$ twice. This gives the last
claim in the theorem when there is just one additional full end.
