# An open set of quartic square centers at degree 32

Let $Q=X^4+a_2X^2+a_1X+a_0$ be any monic centered real quartic,
$E=\langle 1,X,X^2,X^4\rangle$, and
$$
      P(l)=l^4+A l^2+B l+D,\qquad Y_0=P(Q)^2+e,\quad e\in E .
$$

**Theorem.** There is an absolute $\varepsilon>0$ such that whenever
$$
          D>0,\qquad 0<A<\varepsilon\sqrt D,\qquad
                   |B|<\varepsilon A^{3/2},                        \tag{1}
$$
the regular exact six-product image has ordinary volume density one
at $Y_0$. For almost every real coefficient direction through $Y_0$
there is an open neighborhood of the direction with a common
two-sided punctured interval of regular exact programs. The relative
volume possibly missed in a ball of radius r is
$O_{Y_0}(r^\gamma)$ for some $\gamma>0$.

This covers an open subset in the **six parameters** $a_2,a_1,a_0,A,B,D$
left over in [the square reduction](SQUARE-CENTERS-32.md).
It allows the linear coefficient B of the inner polynomial to
vary independently. No numerical value of $\varepsilon$ or uniform
physical radius is claimed. The conclusion is density at each
specified center, not coverage of its entire neighborhood.
No other budget or discrete convexity is used.

An [independent verification](SQUARE-REGION-32-CHECK.md) normalizes
the seven raw rows before elimination. It checks the signs at
the three possible small scales, the fixed-section argument and
the effect of the free readout on centering.

## 1. What a sequence of exceptions would have to do

We first work in the centered monic degree-32 slice, with
perturbations of degree at most 30. Here the fixed $e$ is
subtracted and restored for free, without any input translation.
Use the six directional labels of [SQUARE-ZERO-32 §§1–2](SQUARE-ZERO-32.md).
In the limiting algebra $U^4=0$, at scale one, the square root
and remainder are
$$
 S=P(l)+U^3(3l^2/2+bl+c),\qquad
 R=U^3(wl^3+xl^2+yl+z).
$$
The test uses $S^2+R$ and the actual lift restores the perturbed
multiplication table. For any positive scale $m$, replace $l,U$
by $l/m,U/m^{2/3}$ and divide the target by $m^8$.
The new parameters are $A/m^2,B/m^3,D/m^4$ and the labels
$b,c,w,x,y,z$ are divided by $m^i$ for $1\le i\le6$ in order.
This is an invertible change in the limiting problem. All the
finite-scale lifts allow this fixed rescaling before taking the
physical table close to the limiting table. We may thus set
$D=1$ for the proof of existence of limiting solutions.

The case $B=0$ follows from [SQUARE-POSITIVE-32](SQUARE-POSITIVE-32.md).
If the asserted sufficient region for general labels did not exist,
we could take centers and general failed labels along a sequence
$$
     D=1,\quad A\to0^+,\quad B\ne0,\quad
                  \delta=|B|/A^{3/2}\to0 .
$$
More precisely we test the two simplified systems B and C of
[QUARTIC-WINDOWS-32](QUARTIC-WINDOWS-32.md), the zero first layer
of SQUARE-ZERO-32 and the nonzero first layer on the real branches
specified below. Exclude their proper algebraic exceptional sets
for each fixed center, including the critical and guard images in
[TILT-RANK-32 §3](TILT-RANK-32.md). The tests on compact
subrectangles of the continued negative branch use the same global
exclusions. We also accept any stable nonzero-degree solution with
strict guards, by the perturbation argument of §5 below.
Thus leaving only a null set at each center already suffices.
If a positive-measure set of directions escaped, its labels could
be taken outside these exclusions. When a further proper algebraic
exclusion is needed on a chart, it can be imposed throughout that
chart before making the selection.

By [the moving branch and its signed count](TILT-RANK-32.md),
after reversing $B,b,w,y$ simultaneously as needed, each tuple has
$$
 \begin{aligned}
 &w>0,\qquad b<0,\qquad y/w>A+(x/w)^2+\sqrt{P(x/w)},\\
 & |w|+|x|+|y|\le C |B|^5|z| .
 \end{aligned}                                                     \tag{2}
$$
The reflected labels still fail the two simplified systems.
Indeed $l\mapsto-l$ preserves their real solvability, normalizing
the leading monomials by their signs. It also preserves the zero
first layer and conjugates the signed equations by $T\mapsto-T$.
All exclusions may be made invariant under this involution.
Crucially, on **every** section $p>1$ of TILT-RANK-32 the signed
sum of a failed tuple must be 2.

Set
$$
   M=\max(1,|b|,\sqrt{|c|},|w|^{1/3},|x|^{1/4},|y|^{1/5},|z|^{1/6}) .
$$
Use primes for the rescaling by M and pass to a convergent
subsequence of the primed parameters and labels. Denote the limits by
$$
     (0,0,D_0),\qquad (b_0,c_0,w_0,x_0,y_0,z_0).
$$
Here $D_0\in[0,1]$. At least one of $D_0,|b_0|,\ldots,|z_0|$
is one. If $D_0>0$ then M stays bounded and $w_0=x_0=y_0=0$.
In all cases
$$
        b_0\le0,\quad w_0,y_0\ge0,\quad w_0y_0\ge2x_0^2 .           \tag{3}
$$
For the last inequality multiply (2) by $w^2$, move the factor
inside the radical, then rescale and take limits. The two
terms $x_0^2$ and $\sqrt{x_0^4+D_0 w_0^4}$ give the bound even
if $w_0=0$. The limiting data belong to the closure of simultaneous
misses in [SQUARE-WINDOWS-32 §1](SQUARE-WINDOWS-32.md).

## 2. Two more consequences of the zero-first-layer test

We use the two graphs over the real solutions of
$$
 F(a,q)=aw+q(ba+c+3a^2/2)+3q^2/8-x=0,\qquad q>0 .
$$
In this section $a$ is the variable of the quadratic. Put
$T_F=w+q(b+3a)$ and
$L=P(a)+q(3a^2/2+A/4)+q^2/8$. The values of y covered are
$$
       Aw+q\{b(a^2-q/4)+2ca\}+T_F(a^2+q/2\pm\sqrt L).              \tag{4}
$$
In fact the same two values on $F=0$ are
$$
       Aw+2ax-wa^2+q(w+T_F)/4\ \pm T_F\sqrt L ,
$$
since subtraction gives exactly $2aF$.
These formulas also apply in the primed coordinates, with the
corresponding rescaled $P$. In the sequence $L>0$ since
$P>0$. At a meeting of the a branches the two signs give the
same value. Generality excludes a solution exactly at that meeting,
as specified in SQUARE-ZERO-32. A strict crossing along a connected
piece of one of these graphs therefore supplies a solution for
general data.

First, if $y_0=0$ then **$w_0=x_0=0$**. Indeed (3) gives $x_0=0$.
If $w_0>0$, then $D_0=0$. On the bounded branch as $q\downarrow0$
at the limiting data, $a=-c_0q/w_0+O(q^2)$.
The plus value in (4) is
$w_0(1/2+1/\sqrt8)q+O(q^2)>0$.
Choose a small fixed q giving strict positivity. At each sufficiently
nearby tuple this point still belongs to the bounded branch on
the first positive interval of the discriminant, by uniform
positivity from zero to that q. Yet the escaping branch on the same
interval has both values tending to $-\infty$ since $b<0,w>0$.
The two branches meet at the upper end, which exists because the
discriminant has negative leading term. A crossing is unavoidable.

Second, if $w_0=x_0=y_0=0$ and $b_0<0$, then
**$c_0\ge b_0^2/6>0$**. Otherwise $F/q$ at the limit has two
distinct real roots for $0<q<4(b_0^2-6c_0)/9$. They meet simply
in the discriminant at the upper end. Take the branch tending
to a nonzero root a of $b_0a+c_0+3a^2/2=0$ at zero. Dividing
the two values in (4) by q gives limits
$$
               \pm(b_0+3a)\sqrt{a^4+D_0}.
$$
These have opposite nonzero signs. Fix a sufficiently small positive
q and follow both signs up to the meeting point. The meeting and
the strict inequalities at the chosen q persist under perturbation,
and the values straddle $y'$ for all sufficiently large indices.
Again this contradicts failure. Both arguments use fixed positive q
before perturbing. No uniform behavior at the singular endpoint
$q=0$ is required.

## 3. The case $b_0<0$

If $y_0=z_0=0$, §2 supplies $w_0=x_0=0$ and $c_0>0$.
[The two-turn estimate](SQUARE-TURNS-32.md) now gives
$D_0/c_0^2\le1/7$. This contradicts
[the negative-b rectangle](TILT-NEGATIVE-B-32.md), which works
on the larger range $D_0/c_0^2<2/9$. Its two multiplication
guards stay nonzero on a local arc and the intersection persists
on an open neighborhood of the limiting tuple.

Suppose instead $|y_0|+|z_0|>0$. We use the full count 2 on
a **large fixed section** $p$. First examine the limiting
polynomial at $j=p$ before choosing p. Let t be the variable after
rescaling ($T=t/M$). On bounded t intervals the section tends to
$j=p$ since $j_c(t/M)\to0$. At the limiting tuple use the old
fourth row $\mathcal B_0$ and second row $\mathcal L_0$ after
solving the two linear equations. Their coefficients at large p
are the ones in [CONSTANT-SQUARE-32 §4](CONSTANT-SQUARE-32.md).
In particular the entries in powers $t^0,\ldots,t^6$ of the
fourth row, **before** multiplication by $1,b_0,\ldots,z_0$,
are asymptotic to
$$
        (-12p^3,\ 4p^4,\ 10p^3,\ -2p^2,\ -2p,\ -4p^2,\ -2p).
                                                                    \tag{5}
$$
There is a simple real root $t\sim3/(b_0p)$. At this root
$\mathcal L_0/p^3\to-9/2$, including the term in $D_0$.
Its contribution is $-1$ since the derivative has sign $b_0$
and $t<0$.

If $y_0>0$, the four nonzero roots at $t=u\sqrt p$ satisfy
$u^4\to b_0/y_0<0$, hence none are real. If $z_0\ne0$ there
is one further simple real root with $t/p\to-2y_0/z_0$.
If $z_0=0$ the polynomial has degree five, so this already
accounts for all roots without the last one.

If $y_0=0$, we have $w_0=x_0=0,\ z_0\ne0$ by §2 and the case
assumption. The other five roots have $t=u p^{3/5}$ where
$u^5\to2b_0/z_0$. Exactly one is real. These counts follow by
substitution in (5): the displayed nonzero limiting roots are
simple, and their total counts with the first root equal the
degree. Thus for every sufficiently large fixed p the small
root contributes $-1$ and there is at most one more real root.
If $z_0=0$, there is no other finite real root.

Now fix such a p, also sufficiently large for the independent
[fixed-section bound](FINITE-ESCAPE-32.md). On bounded t sets
the moving determinant is a positive analytic multiple of the
old fourth residual, perturbed in continuously differentiable
fashion, by [TILT-RANK-32 §2](TILT-RANK-32.md). This preserves
each simple root, the sign at the first and the absence of other
bounded roots. An escaping root is possible only if $z_0=0$,
and then at most one escapes. This is precisely where the earlier
$|B|^5$ bound is used. In both cases the total count is at most
$-1+1=0$, contradicting 2. No sign at the other root has been
assumed. Taking p to infinity **along** the sequence would not
justify this comparison.

## 4. The case $b_0=0$

Suppose first $D_0>0$. Then $w_0=x_0=y_0=0$ and
[SQUARE-WINDOWS-32 §2](SQUARE-WINDOWS-32.md) gives
$$
   c_0>0,\qquad 0<D_0/c_0^2\le1/7,\qquad z_0/c_0^3>-2D_0/c_0^2.
$$
For $z_0\le0$ the contradiction follows from
[the two-branch axis argument](TILT-AXIS-32.md).
For $z_0>0$ take a large fixed p as above. The limiting
fourth equation is even, with three terms of orders
$-12p^3,10p^3c_0t^2,-2pz_0t^6$. There are two bounded
simple roots tending to $\pm\sqrt{6/(5c_0)}$. Each contributes
$+1$ because $\mathcal L_0/p^3\to 45/2-108/5=9/10$.
There are also four roots at $t=u\sqrt p$ with
$u^4\to5c_0/z_0$. The two real ones each contribute $+1$
since the derivative has sign opposite t and
$$
       \mathcal L_0/p^4\ \longrightarrow\
                 -18c_0u^2-4D_0c_0u^6<0 .
$$
The limit uses $D_0t^4$ times the n row in the same endpoint
table. For large fixed p the four contributions persist.
There is no escaping root by the fixed-section bound since
$z_0>0$. This gives 4, again contradicting 2.

Finally suppose $D_0=0$. By (3) and
[SQUARE-WINDOWS-32 §3](SQUARE-WINDOWS-32.md) we must have
$c_0>0$: otherwise $c_0=w_0=x_0=y_0=z_0=0$, contradicting
the normalization. Rescale the limiting tuple to $c_0=1/4$.
The same test gives
$$
   0\le w_0\le1/21,\quad y_0\ge0,\quad 2x_0^2\le w_0y_0,\qquad
          z_0\ge (w_0^4+x_0^2+y_0^2)/52 .
$$
If $z_0=0$ the axis argument applies with $D_0=z_0=0$.
If $z_0>0$ the two [positive-coefficient rectangles](TILT-POSITIVE-AXIS-32.md)
give stable nonzero degree. The centers and labels of the sequence
must eventually lie in this open persistence region. On its compact
rectangle the negative branch is the same continuation as in
TILT-RANK-32. The signed scale is negative, which the branch allows.
Undo the rescaling at **each** member of the sequence before using
the original generality exclusions. Thus no assumption of general
labels on a limiting coordinate plane or on a normalization face
has been made.

## 5. Return to the ordinary coefficient problem

All possibilities for a sequence of exceptions have been excluded.
The contradiction yields an absolute $\varepsilon$ in (1). The
test for a fixed center is sufficient outside a set of measure zero
in the six labels. The direction-to-label map has independent
coordinates by the triangular formula (3) in SQUARE-ZERO-32
after the leading cubic entry has been made nonzero.

A simple guarded inverse persists on an open neighborhood in the
normalized coordinates, including perturbations of the physical
multiplication table. The nonzero-degree arguments with two strict
guards give the same persistence by continuation of an isolated
sign change. For the zero-first-layer alternative use the interior
of the closure as proved in SQUARE-ZERO-32 §5. In each case we
obtain an open set of directions and a common sufficiently small
punctured interval in the same-degree closure. Its elements are
interior points there since the directional neighborhood is open
and the nonzero radius is held fixed when varying the direction.

For completeness, the difference between this interior and the
regular exact image is contained in a proper semialgebraic set of
lower dimension. Use the finitely many program parameter spaces
with the coefficient rows above degree 32 set to zero. They are
semialgebraic. Stratify the domains into finitely many smooth
semialgebraic pieces. The full-rank points of the maps to the
ordinary coefficient space give smooth local right inverses by
submersion on their pieces. The images of the remaining points
have measure zero by Sard's theorem and are semialgebraic.
Taking closure adds at most a lower-dimensional boundary. The same
argument applies to a centered monic slice by imposing its two extra
equalities first. Thus a nonzero polynomial vanishes on the exceptional
set. Discard directions where its lowest nonzero homogeneous Taylor
term at the center vanishes. On a sufficiently small neighborhood
of every remaining direction and for small radii of either sign
the polynomial does not vanish. This proves the stated regularity.

Integrate the indicators on the unit ball by bounded convergence.
For the power rate take the compact set of unit directions outside a
small angular neighborhood of the algebraic exceptions. Equivalently,
use the following direct semialgebraic argument. On the sphere let
$\tau(v)\in[0,1]$ be the largest initial two-sided radius (endpoints
omitted) for which the points are in the open regular set given by
the full-rank strata. This function is semialgebraic by quantifier
elimination. Away from a proper algebraic exceptional set X its
local infimum is positive by the preceding argument. Enlarge X
by a point if necessary. The infimum of $\tau$ at distance at least
h from X is positive and semialgebraic for small $h>0$, hence bounded
below by a constant times a positive power of h by the one-variable
growth theorem. The h-neighborhood on the sphere of a proper
semialgebraic subset of lower dimension has measure $O(h)$
by the usual algebraic tube bound, or finite Lipschitz cell
decomposition. This proves the claimed rate. The same reasoning
works using the lower-dimensional semialgebraic complement of the
directions with a locally uniform radius.

Finally the leading coefficient and input shift are free smooth
parameters. In a neighborhood of the monic center the change to
these two coordinates and a centered monic polynomial has invertible
differential. Differentiate the normalization of the entire center before removing
its readout. For example if $e$ contains $d_4X^4$ then a first-order
centering shift $-\sigma e_7/32$ adds $-d_4 e_7/8$ to the coefficient
of $X^3$ in the centered direction. The derivative to the centered
slice is surjective, and the directed segments become differentiable
arcs with those first-order directions. The inverse preserves the
product count, full rank and
the asserted directional and volume conclusions. This proves the
theorem for ordinary polynomials of exact degree 32.
