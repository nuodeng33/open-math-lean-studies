# A genuine pair for every chosen direction, and no pair for the whole pencil

For each real monic centered polynomial $Y$ of degree 44 there is
a single weak solution
$$
 Y=F G+w,\qquad \deg F=24,\quad \deg G=20,\qquad
                 F,G\in V^2,\quad w\in V,
$$
where $V=\langle 1,X,X^2,X^4,H,T\rangle$, $T=HL$ is a real
four-product space as in [ONE-DIRECTION](ONE-DIRECTION.md), and both
factors are monic. Put $W=V+\langle F,G\rangle$. For this very
solution the following hold.

* After choosing **any** real projective direction $[a:b]$,
  two further products of monic twelves over $V$ supply both
  $F'=F+E_1$ and $G'=G+E_2$ with
  $$
       E_i\in\mathcal D=\langle LX^2,LX,X^3\rangle,\qquad
                      a E_1+b E_2=0 .                             \tag{1}
  $$
  Thus the prescribed entire polynomial $aF+bG$ is retained,
  and simultaneously **both** high parts through degree seven
  are retained. There are choices with arbitrarily large separation
  of the two true product positions.
* The original two-dimensional space modulo $V$ cannot be retained
  simultaneously, even in a limit allowing *all* programs with six
  products, arbitrary changes of the prefix and arbitrary intermediate
  degrees, if one asks for the eight-dimensional $W$ as a whole.
  The error of a fixed readout space on the unit sphere of $W$
  has strictly positive infimum. Three further products over $V$
  suffice exactly.
* For general $Y$ we can require that some degree-24 member of
  $W$ is outside even the same-degree five-product closure.
  Thus for these spaces, the worst individual exact-degree cost
  and the simultaneous cost are exactly six and seven, respectively.

The first assertion by itself supplies no exact seventh multiplication
for $Y$. In particular the product of the new factors is free to
change. The [shared-space obstruction](ONE-DIRECTION-SHARED.md)
applies to the chosen weak solution, allowing different solutions for
the very same target.

## 1. Regular weak data

Use the full monomial neighborhood in ONE-DIRECTION. In its notation
$F=A+b_0G+F_0$ with $A$ an actual product of twelves and $F_0\in V$.
Use the pencil $A+tG$ modulo $V$. The positive-degree coordinates
of its square equation have the form
$$
         p(t)=t^2+p_1 t+p_0,\qquad
         2B(t)=2(\beta t^2+B' t+B^0)
$$
as in [TWO-MARK-PROJECTION](TWO-MARK-PROJECTION.md). Use
$R=H+rL+\beta_1 X^2+\beta_2 X$ for the cross term in $G$.
Keep $D=(H_6-2d,H_5-2e)$ and $h=\operatorname{res}(H/L)$ from that note.

There are two simple real roots $t_-,t_+$ of $p$, in $(0.23,0.25)$
and $(0.36,0.38)$ respectively, **throughout the normalized box**.
For each of the roots $t_i$ put
$$
 b_i=B(t_i),\quad C_i=\det(b_i,\beta),\quad m_i=b_{i1}b_{i2},\qquad
 \alpha_i=-m_i\frac{\det(b_i,D/h)}{C_i},\quad
 \nu_i=-m_i\frac{\det(\beta,D/h)}{C_i},\quad

 j_i=m_i-\tfrac h2\nu_i^2+h r\alpha_i .
$$
All five displayed scalar quantities $C_i,m_i,\alpha_i,\nu_i,j_i$
are nonzero. Moreover $\alpha_-<0<\alpha_+$, $j_->0>j_+$,
and $j_- / \alpha_-\ne j_+ / \alpha_+$. The guards of
[PARALLEL-REPAIR §3](PARALLEL-REPAIR.md) hold at the same data.
The contraction and all these strict tests are checked with real
balls in [pencil_selection.py](pencil_selection.py), with
[replay](pencil-selection-replay.txt) including an independent check
of the contraction. These are enclosures on a box, not choices
of signs based on the centers.

## 2. All real directions from two finite tests

If $a\ne0$, set $\tau=b_0+b/a$ and translate $A$ to
$A_\tau=A+\tau G$. Keep $G$ for the moment. Use the coordinates
of TWO-MARK-PROJECTION with pair $A_\tau,G$, putting that note's
$x=1/(t-\tau)$. Choose either $i$ with $d_i=t_i-\tau\ne0$.
At the new root $x_i=1/d_i$ the reciprocal quadratic is simple
and the reciprocal vector value is $b_i/d_i^2$. In particular
the hypotheses (6) of that note hold, even if $p(\tau)=0$.
The four quantities called $A_a,\alpha,\nu,j$ in (8) there
become exactly
$$
               m_i/d_i^3,\qquad \alpha_i/d_i^3,\qquad
                        \nu_i/d_i,\qquad j_i/d_i^3 .                \tag{2}
$$
The coefficient $r$ and vector $\beta$ do not change. Thus
there is no untested exceptional shift, and the threshold
on the size of the parameters need not be uniform in the shift.

By the finite-root crossing, $A_\tau$ is preserved and $G$
changes to $G'=G+E_2$. The free readouts may be chosen so that
$E_2\in\mathcal D$ exactly. The positions are distinct and
finite, one tending to $t_i$ in the original coordinates and the
other unbounded. Restore $F'=A_\tau+F_0-(b/a)G'$. This proves
(1). Moreover if $M$ is the diverging scale in (10) of
TWO-MARK-PROJECTION, its (11) gives
$$
          E_2/M\ \longrightarrow\
       -\frac{\alpha_i}{2d_i^3}
                   L\left(R-\frac{j_i}{h\alpha_i}L\right)
                         \pmod V.                                 \tag{3}
$$
The two possible directions here are independent. Indeed
$LR\bmod V$ has coefficients $\beta$ on $LX^2,LX$
in addition to its multiple of $L^2$, and the latter has
nonzero cubic coordinate $-h$ in the same basis completed by
$X^3$. The coefficients of $L^2$ in the two directions differ.
Both options are available when neither $d_i$ is zero.

If $a=0$, use PARALLEL-REPAIR §3 directly. This gives $G$
unchanged with $E_1\in\mathcal D$ and arbitrarily large separation.
Finally undo the small positive dilation of ONE-DIRECTION.
The linear transformation on the two factor directions is
diagonal after monic normalization and invertible on their span.
It permutes the projective directions bijectively, takes the
three low discrepancy coordinates to the corresponding restored
space, and preserves the fact that the positions are distinct.
All the prescribed polynomials can thus be taken in the original
coordinates.

## 3. Uniformly bounded individual choices

For a fixed weak solution as above, a **finite** cover of the
direction circle by open arcs admits real analytic choices in (1).
For finite $\tau$, take a point sufficiently near one of the
roots as in (2). The implicit solve in TWO-MARK-PROJECTION §5 has
nonzero derivative in the second reciprocal position. The projected
two-line solve has nonzero determinant there. Keeping the first
position fixed now gives the local assertion as $\tau$ varies.

For the direction of $G$, use two large finite positions from
PARALLEL-REPAIR §3. At these positions a change in $F$ by
$E_1\in\mathcal D$ is the only change. The two square data
determine the three corrections to $F$ separately as smooth
functions of the position and the quartic parameter of the input
difference. Equating their projected first two entries has the
invertible two-column solve (5) in that note, and equality in the
remaining row has nonzero derivative in the midpoint by its (6).
Here the separation is fixed and sufficiently large, so the
nonzero normalizing factors used there are harmless. For the
nearby direction $G+sF$ the two corrections are now $E_1,-sE_1$.
At position $t$ the change of $F+tG$ is $(1-st)E_1$, hence
divide its required correction by $1-st$ before equating the two
lists. The divisors are nonzero near $s=0$. The same three
variables give an invertible derivative at zero and the implicit
function theorem applies.

Take a finite cover by smaller closed arcs inside these neighborhoods.
The actual operands and scaling coefficients for recovering
$F',G'$ can be taken bounded there, since the marks are separated.
No continuous single selection around the circle is required.
Only the first four products are kept across the cover.

In fact for the class of two monic products at distinct finite
positions **exactly two** continuous rules on open domains are
necessary and sufficient to cover the projective circle, even
if the only requested datum is the one combination together with
the fixed high parts. For sufficiency subdivide the circle into an
even number of sufficiently short arcs, enlarge each slightly
inside a chart, and take the two unions of alternating arcs.
The arcs of either one union are disjoint.

For necessity use $A+tG$ as pencil coordinate. At every point of
a putative global choice the two marked product classes have
positions $t_1<t_2$ relative to the original high parts of
$A,G$. These numbers are read off by the degree-20 entry after
normalizing the leading degree-24 entry. They are continuous
even with exchanges of unordered marks, and bounded by compactness.
On the affine coordinate line each $t_i(t)-t$ therefore changes
sign. Wherever it vanishes the prescribed combination $A+tG$
is itself that product modulo $V$, since the two high directions
are independent and the required combination is exact.
ONE-DIRECTION proves that the only possible such $t$ is zero.
Both positions must thus be zero at the same point, a contradiction.
The same argument works on a half-turn of the oriented unit circle.
This is a claim about continuous choices of the specified products.
We do not impose that requirement on the original MF-25 problem.

## 4. The simultaneous bound and the lower endpoint

For the selected weak data the impossibility result is
[ONE-DIRECTION-SHARED](ONE-DIRECTION-SHARED.md), with $W$
unchanged by replacing $A$ by $F$. Three products suffice by
[PARALLEL-REPAIR §2](PARALLEL-REPAIR.md). Alternatively correct
one of the single errors $E_1$ at the direction of $G$ by
one actual product in $E$ modulo old terms, as in §3 there.

Here are details of the generic lower bound of six, if the
four-product prefix need not be retained. Consider the full
45-dimensional weak family, with unrestricted prefix, monic
$F,G\in V^2$ and old readout $w$. In the centered coordinates
on $h\ne0$, its dimensions are $8+16+15+6$, by the basis
of [PENCIL-44](PENCIL-44.md). The degree-44 map is submersive
at the selected ONE-DIRECTION solution for **every** target,
by its invertible 43-parameter restriction and the dilation.
Thus there is a real two-dimensional fiber patch at each such point.

In fact use just the 44-dimensional subfamily of ONE-DIRECTION,
including its free quartic parameter $d$. Its coordinates are
the 43 listed there and $d$. At a specified target the constructed
solutions vary on an entire real tail of $d$, with all the strict
guards we used. In this family the first factor still has a
dominant projection. To see this, for any prefix and any mark $A$
in the family let $F$ be a monic element of $V^2$ of degree 24.
Generically $F-A$ has degree exactly 20, since the top two pivots
are 24 and 20. Put $b_0=[X^{20}]\, (F-A)$ and use $(F-A)/b_0$
as $G$, with $F_0=0$. The formula for $G$ in ONE-DIRECTION includes
every such monic element, by PENCIL-44.

Projection of the full weak family to the first factor is dominant.
Write
$$
    F=H^2(L^2+sL+t)+H R+S,\qquad R,S\in\Pi_6 .
$$
At $s=t=1$, take
$$
 H=X^8+X^6+X^5+2X^4+3X^3+X^2+X,\quad L=X^4+2X^2+5X,\quad
 R=X^6+X^5+X^4+X^3+2X^2+X .
$$
The derivative on rows $0,\ldots,22$ has determinant $-4032$
in columns $S,R$ in ascending order, $t,s$, the six entries
of $H$ in ascending order and the linear coefficient of $L$.
The [exact minor](pencil_selection.py) is separate from the
interval proof. At five products the closure in degree 24 has
positive codimension by [SYNTHESIS](SYNTHESIS.md). This also
holds in the monic centered section by affine input changes
and free leading normalization.

The 44-dimensional family is irreducible in the listed coordinates.
Its locus with $F$ in the same-degree five-product closure has
dimension at most 43 by dominance. At a general 43-coordinate
target that locus has finite fiber by semialgebraic dimension.
Thus all but finitely many $d$ on the constructed tail avoid it.
One can retain the unique original marking, the two-rule conclusion
and the lower bound on the individual cost simultaneously.

For finite lists of shared programs see
[the quantitative comparison](../../StructureCompetition/SHARED-READOUT.md).
This order-of-play obstruction concerns a two-dimensional factor
pencil together with its old readouts. A different weak solution
of the same $Y$ could allow a single program. No upper error
comparison follows by dropping the infimum over those solutions.

[Two readouts](PAIR-OBSTRUCTION.md) suffice to obstruct a shared
program already, as long as their classes modulo $V$ are independent
and both approximants have degree at most 24. That result also
compares the full seven-product error with a six-product joint
penalty varying the weak solution and the target.
