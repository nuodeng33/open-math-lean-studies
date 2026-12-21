# The real one-direction curve and the double points that decide degree 44

Use the weak problem of [SIX-CHOICES](SIX-CHOICES.md), in the
centered monic coordinates of [ONE-DIRECTION](ONE-DIRECTION.md).
The surface below retains the actual factors and readout. A projection
to just six coefficients need not be a valid coordinate system at
every point of the surface.

**Theorem.** For a general real centered monic target $Y$ of degree 44
the weak solution set $\Sigma_Y$ is a smooth real surface. The space
$\Gamma_Y$ of actual real product markings, with the two inputs of
one product considered unordered, is a nonempty smooth real curve.
Its map to $\Sigma_Y$ is an immersion, with only finitely many
multiple values, all transverse double points. There are two kinds.

* If the two markings have **different pencil positions**, both are
  finite and together they give an actual seven-product program.
* If the two markings have the **same** pencil position, two
  different unordered factorizations of one direction have been
  marked. These do not provide the two products needed. An explicit
  quadratic test below detects this ambiguity.

The theorem concerns all actual markings of a general target, including
the possible product at the infinite position and the exceptional
directions at which a formula involving division by a square coordinate
would fail. It does not compactify the curve by adding limits that
are not actual products. In particular no properness is assumed.

Consequently $d_{\mathbb R}(7)=44$ holds if and only if the
immersions have a double point of the **first** kind for every
general real target. One-direction solvability alone, or an unoriented
count that also includes the second kind, is insufficient for this
criterion.
[Boundary winding](REAL-MARK-WINDING.md) detects true pairs by
real positions. [Signed cuts](MARK-CUTS-44.md) include self-intersections
and give the full count by variation.

## 1. The surface and two charts of the curve

Use $Q=X^4,S=X^2$, a centered monic octic $H$ with constant zero,
$L=Q+dS+eX$, and $T=HL$. Put
$$
 U=\langle H,L,S,X\rangle,\quad V=\langle1,U,T\rangle,
 \quad h=\operatorname{res}(H/L),\quad
 u=H_6-2d,\quad v=H_5-2e .
$$
The six ordered entries of $\mathcal B$ are
$H^2,HS,HX,LS,LX,X^3$. When $h\ne0$ the classes of
$T^2,TU,\mathcal B$ give a basis of $V^2/V$ as in
[PENCIL-44 §3](PENCIL-44.md#3-a-real-quadratic-test-on-the-pencil).
Write $\mu(P,R)$ for the $\mathcal B$ coordinates of the product
$PR$ modulo $V$, for $P,R\in U$, and $q(P)=\mu(P,P)$.
In the given order of $U$,
$$
 q(a,b,c,d')=(a^2,2ac,2ad',2bc-ub^2,2bd'-vb^2,2cd'-hb^2).        \tag{1}
$$

A weak point consists of $H,L,F,G,E$ with $Y=FG+E$, $E\in V$,
$F,G\in V^2$ monic of degrees 24 and 20. There are eight prefix
coefficients. Modulo $V$, use coordinates
$$
   F=T^2+T P+M,\qquad G=T W+N,
$$
where $P,W\in U$, the $H$ coefficient of $W$ is one, and
$M,N$ each have six entries on $\mathcal B$. The ignored
$V$ components of $F,G$ remain independent. The weak total
space thus has dimension $8+16+15+6=45$.

There is no loss for general targets in requiring $h\ne0$
for **actual** weak data with $F,G\in V^2$. At $h=0$ the
relation for $L^2$ has zero $X^3$ coefficient modulo
$\langle1,H,L,S,X,LS,LX\rangle$. Multiplying by $H$ shows that
$TL$ is in the span of the other basis vectors modulo $V$.
The resulting basis bound is $\dim V^2\le16$. Thus the weak
image with this guard failure has dimension at most
$7+15+14+6=42$. Artificially extending the direct-sum basis
through the rank change would not give the same weak data.

At a finite position $\ell$ of the pencil, the marking is the
product class $F+\ell G$ written
$$
  \left(T+\frac{P+\ell W+Z}2\right)
  \left(T+\frac{P+\ell W-Z}2\right)\pmod V .
$$
Its equation is
$$
              q(Z)=q(P+\ell W)-4(M+\ell N).                       \tag{2}
$$
The two orders correspond to $Z$ and $-Z$. In the ordered chart
the six equations solve for $M$, leaving a smooth total space
of dimension $45+1+4-6=44$. The zero vector $Z$ has codimension
four there.

At infinity one tests the degree-20 direction $G$. Its actual
product must have degrees 12 and 8. Near this position write
$x=1/\ell$ and take
$$
          (T+B)\big(xT+W+x(P-B)\big)\equiv G+xF\pmod V .
$$
There is a unique order at infinity with the degree-12 factor first.
The equation
$$
                 N+xM=\mu(B,W+x(P-B))                             \tag{3}
$$
solves for $N$. This is another smooth chart of dimension 44. For
$x\ne0$ it maps to (2) with $Z=2B-P-W/x$.
These charts glue on unordered markings: equivalently take the
two operand lines modulo the constants, identify exchange, and
exclude zero products in $V^2/V$. They are ordinary projective
lines of inputs in the five-dimensional space $V/\langle1\rangle$.
Use monic normalization of both inputs in (2) and of the first input
in (3). Near infinity the second factor has nonzero $H$ entry and
can be normalized as in (3) by the prescribed pencil coefficient.
Thus the finite chart and the charts at infinity cover the actual
markings. At $x=0$ the total dimension is 43.

All relevant genericity arguments below use the complexified maps.
A locus of dimension at most 42 can be discarded at once because
the target dimension is 43. On a smooth source the critical locus
of a dominant map to this target has nondominant image in characteristic
zero: on each component the differential of the restriction at a
general smooth point has rank at most 42. A nondominant source may
itself be discarded. These observations apply also to the finite list
of smooth incidences used below. Taking real points then gives the
claimed smoothness in the ordinary real sense. The weak and marked
maps are dominant by the regular monomial in ONE-DIRECTION, which
also gives nonemptiness over every real target. At a general target
the ordered finite chart has no fixed points of exchange, so the
unordered chart is smooth as well.

## 2. Immersion without a nonzero square-coordinate guard

For $Z\in U$, the map $Dq_Z$ has rank four outside codimension
at least two. Indeed when $a\ne0$ the first three outputs in (1)
detect the variations of $a,c,d'$. The remaining $b$ column can
vanish only for $c=ub,d'=vb,hb=0$, hence $b=c=d'=0$.
On $a=0$ it suffices to see that rank four holds generically.
The last three entries have a nonsingular derivative in $(b,c,d')$
at $(1,0,0)$ since $h\ne0$. Perturb $c$ to a small nonzero
value. The $a$ column is now detected in the second entry.
This proves the rank claim, including at a general point of $a=0$.

On the ordered finite chart a vertical derivative must satisfy
$$
        Dq_Z\,\delta Z=
             \big(2\mu(P+\ell W,W)-4N\big)\delta\ell .
$$
For full-rank $Dq_Z$ this has no nonzero solution except when
the vector in parentheses belongs to its four-dimensional image.
That condition has codimension two, since $N$ is free in (2).
Thus every finite marking is immersive on the general target.

At $x=0$ in (3), multiplication by $W$ from $U$ has rank four
generically, by the same derivative test with $a=1$.
The other vertical column is $M-\mu(B,P-B)$ and is generically
independent of that image by the free $M$. All exceptions
have dimension at most 42. Hence the assertion extends to infinity.
Two distinct markings there would require a rank loss of
multiplication by $W$, which has already been excluded. A finite
marking and an infinite one simultaneously impose (2) and (3)
at zero. These solve for $M,N$ successively, so the dimension is
$45+5+4-12=42$. Thus infinite positions never give double points
at general targets.

## 3. Actual double points with different positions

For two distinct finite positions, take two copies of (2).
The linear system determines $M,N$ independently in each of the
six coordinates, since $\ell_1\ne\ell_2$. Hence this incidence
is smooth and irreducible in the ordered cover, of dimension
$45+10-12=43$.

It is the actual seven-product chart with the two factorizations
ordered and the two positions distinguished. To see this, take
$t=(\ell_1-\ell_2)/4$, $b=-(\ell_1+\ell_2)/2$, and set
$$
   M_*=T+(P-bW)/2,\qquad R_*=W,\qquad
   N_*=(Z_1+Z_2)/4,\qquad K_*=(Z_1-Z_2)/(4t).
$$
Then $M_*\pm tR_*=T+(P+\ell_{1,2}W)/2$ and
$N_*\pm tK_*=Z_{1,2}/2$. The mean and the difference divided by
$4t$ recover the factors modulo $V$ as in CUBIC-LINE, with
$\kappa=t^2$. All $V$ coordinates are recovered by subtraction.
Conversely these operations reconstruct both markings from the
polar pair with a chosen square root. This is a local isomorphism
on the open set $t\ne0$. In particular generic regularity follows
also from the square seven-product certificate.

The tangent space of this two-marking incidence at fixed $Y$ is
the fiber product of the two tangent spaces of the marked curve
over $T\Sigma_Y$. Since both maps are immersions, its dimension
is zero precisely when the two projected tangent lines are distinct.
Thus at a smooth target fiber the transversality criterion is
exactly full rank of the square seven-product differential.
All intersections of this type are transverse for a general
target. By the generic pencil gcd test of PENCIL-44, there is no
third position. Its two actual positions both have nonzero
first square coordinate with unique unordered factors by the
generic guards of that test. Exceptional data in this 43-dimensional
incidence have nondominant image even if a second position is chosen
after fixing the target.

## 4. Two factorizations at one position

Suppose (2) holds for two distinct unordered choices of $Z$.
If $a\ne0$, take the sign fixing $a$ and use the first three
coordinates to recover $c,d'$. The last entry fixes $b^2$,
and any further ambiguity requires $c=d'=0$. This has codimension
two on the marked chart, so occurs over no general target.

On $a=0$ we can discard any proper algebraic condition in that
divisor of the marked chart. In particular require $b\ne0$,
$uv-2h\ne0$, and write $r,s,t$ for the last three entries of the
square (1). Require $rs\ne0$. The possible unordered solutions
are in bijection with the nonzero roots $\xi$ of
$$
       (uv-2h)\xi^2+(us+vr-2t)\xi+rs=0.                           \tag{4}
$$
Indeed $\xi=b^2$, $2bc=r+u\xi$, $2bd'=s+v\xi$.
Over the reals use only the positive roots. The roots are
generically distinct. Moreover the two vectors $(c,d')$ are
not proportional generically, as follows from $rv-su\ne0$.
These guards are proper: for example take $u=1,v=0,h=1$ and
$b=1,c=2,d'=1$. Then $(r,s,t)=(3,2,3)$ and the roots are 1
and $-3$. These prefix parameters can be realized by taking
$L=X^4,H=X^8+X^6+X^3$.

Here is the transversality check. At either of the two solutions
the last three slots of (1) have invertible derivative in $(b,c,d')$
on the stated open set, by the simple-root calculation. The image
of $Dq_Z$ consists of those three directions and one more with
first three coordinates $(0,2c,2d')$. For the two choices these
images together span the entire hyperplane with zero first coordinate.
The common position-derivative vector in §2 is outside that hyperplane
generically by freedom of $N$. Varying $M$ supplies all six
right-hand-side changes independently. Thus the two marked images
as hypersurfaces in the total weak space are transverse. Their local
fiber product is smooth of dimension 43. As in §3 its projection to
a general target either has no points or has zero-dimensional
regular fibers. This proves ordinary crossing also on the target
surface. There are at most two unordered choices by (4), and no
simultaneous different position by §3.

In both cases the discrete multiple values form finite algebraic
fibers on the indicated open sets. This proves the theorem.
The two kinds must be distinguished in any topological argument.
In particular even a self-intersection count on the normalized
real curve must account for (4). An unbounded branch, or one with
no limiting nonzero product class of its inputs, cannot silently
be closed up in applying such a count.
