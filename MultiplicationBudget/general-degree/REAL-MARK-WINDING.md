# A real boundary degree that counts only split second marks at 44

Use the weak surface $\Sigma_Y$ and real single-marking curve
$\Gamma_Y$ of [MARKED-CURVE](MARKED-CURVE.md). The target $Y$ is fixed, real and
general in the sense there. Each mark is unordered in its two
inputs. Keep the actual degree-20 marking at the infinite pencil
position. We give an integer from a boundary of the **real**
allowed interval of positions. The boundary test on a compact
component needs only the locus where the first square coordinate
of a trial position vanishes. No values of a complex resultant
at negative second positions are counted.

### Result

Let $C$ be any compact connected component of $\Gamma_Y$. Form the
oriented compact surface
$$
 D_C=\{(m,\lambda)\in C\times\mathbb{RP}^1:p_m(\lambda)\ge0\}
$$
and its boundary map to $\mathbb{RP}^1$ in §1. The defining
quadratic $p_m$ is made homogeneous in the position. The map has
even total degree $2d(C)$. Then there are at least $|d(C)|$
different actual seven-product solutions, counted as unlabelled
pencils, having one mark in $C$ and the other outside $C$.
The assertion also holds for a finite union of compact components
with their induced orientations. More precisely $d(C)$ is a signed
intersection number. A genuine pair with both marks in $C$ cancels
and contributes zero. Two factorizations at the same position
never contribute. Opposite algebraic input signs are discarded.

A compact arc version includes the integrals along its two end
fibers and applies to noncompact components. In particular a true
open gap at degree 44 would force zero boundary degree on every
such arc of every marking component over every general target in
that gap. On such a target the corresponding winding on any two
end fibers is transported by the $p=0$ boundary alone. This is
a constraint even on a loop passing through a genuine mark at
infinity or through a repeated factorization at the same position.

The argument does not show that these degrees must be nonzero for
every general target. In particular it does not turn a loop whose
inputs exchange into a guarantee of an actual double point. For an example with input exchange and no true double point on a
component see [FIXED-EXCHANGE](FIXED-EXCHANGE.md).
[Cutting by height](MARK-CUTS-44.md) retains both contributions
of a self-intersection and gives a test by real quartic signs.

## 1. A pair of real equations on the projective pencil

At the weak point underlying a mark $m$ use the square map
$$
 q(A,B,C,D)=(A^2,2AC,2AD,2BC-uB^2,2BD-vB^2,2CD-hB^2)
$$
with $h\ne0$. Write $\mu$ for its symmetric polarization and
$r=(1,f,g,j)$ for the cross coefficient named $W$ in MARKED-CURVE.
For a finite trial position $\lambda$ write
$$
 S(\lambda)=q(P+\lambda r)-4(M+\lambda N)=(p,a,b,c,d,e).
$$
The letters $M,N$ are six-vectors. The first mark has position
$\ell=\ell(m)$, which may be infinite. Set
$$
 \begin{aligned}
 w&=(a,b),\quad k=(u,v),\quad J=(ab-2pe)/(2h),\\
 B_*&=p(c,d)+kJ,\quad
 X=\det(w,B_*),\quad Y_*=\|B_*\|^2-J\|w\|^2,\\
 \Delta&=va-ub,\quad N_*=vc-ud,\quad T_*=bc-ad,\quad
 R_1=pN_*^2-T_*\Delta .
 \end{aligned}
$$
All norms here are ordinary Euclidean norms. The letters $U,D$ of
[LOG-MARK-44](LOG-MARK-44.md) correspond to $u,v$ here. Take
$$
        F(\lambda)=\big((1+\lambda^2)X,\
                       Y_*+(1+\lambda^2)R_1\big).                \tag{1}
$$
Each polynomial has degree at most seven. Indeed the three
expressions $X,Y_*,R_1$ are homogeneous in the six entries of
degrees three, four, three. Each vanishes on every square $q(Z)$,
so the top terms of degrees $6,8,6$ in $\lambda$ vanish.
Homogenize both entries of (1) to degree seven on the real
projective line. The common zero at the **first** mark can be
divided out by its real linear factor $L_\ell$. The proof at
infinity is given in §3. The resulting pair $\widehat F$ consists
locally of two sextics. A different analytic normalization of the
linear factor changes both entries by the same nonzero scalar.
Consequently
$$
           [\widehat F_1:\widehat F_2]\ \in\ \mathbb{RP}^1          \tag{2}
$$
is intrinsic wherever the pair is nonzero. Use the orientations
of the source curve and the position line described in §4, the
outward-normal-first boundary orientation, and the target circle
orientation induced by the angle of the ordered pair.

For a compact arc $C$ cut transversely away from double points
and degenerate end fibers, include its two faces
$\{m_{\rm end}\}\times\{p\ge0\}$ in the boundary. On a closed
component the whole boundary lies at $p=0$. There the finite
formula away from the first mark reduces to
$$
 X=\frac{ab}{2h}\Delta,\qquad
 Y_*+(1+\lambda^2)R_1
 =J(J\|k\|^2-\|w\|^2)-(1+\lambda^2)T_*\Delta .                    \tag{3}
$$
Neither a negative candidate interval nor an incident sign at a
nonreal factor pair enters this calculation.

## 2. Exact positive locus and absence of false boundary zeros

At $p>0$ first suppose $w\ne0$. The equation $X=0$ says
$B_*=\rho w$ for a unique real $\rho$. It also gives
$pT_*=J\Delta$ and $\rho\Delta=pN_*$. Thus
$$
       R_1=\frac{\Delta^2}{p\|w\|^2}Y_*
       \qquad\text{on } X=0 .                                    \tag{4}
$$
This identity includes $\Delta=0$. The second entry of (1)
on this locus is a strictly positive multiple of $Y_*$. Therefore
the two equations hold exactly when $\rho^2=J$. This is exactly
a real square: take
$$
     A=\sqrt p,\qquad C=a/(2A),\quad D=b/(2A),\quad B=\rho/A .
$$
Conversely any such square satisfies all these identities. This
also proves uniqueness up to exchanging the two inputs.
If $w=0$ at a candidate distinct from the first mark, a zero of
(1) with $p>0$ additionally requires $B_*=0$. The four conditions
are independent in the six-vector. This case is absent generally.
At the primary mark with $p>0$, $w=0$ already puts the two
independent conditions $C=D=0$ on its actual difference, also
absent generally.

For a distinct finite candidate with $p=0$, a zero of (1) has
codimension at least three in the six-vector together with the
prefix constants. Indeed by (3) either $w=0$, or $ab=0$ and
$T_*\Delta=0$, or $ab\ne0$, $\Delta=0$ and $uv=2h$.
In the middle case, with exactly one of $a,b$ zero, the remaining
condition is either a prefix coordinate zero or one further
coordinate of the six-vector zero. In the last case write $k$
parallel to $w$ and use $J\|k\|^2=\|w\|^2$ to obtain $uv=2h$.
These conditions are independent of $p=0$ in the indicated cases.

The dimension statements use the full marking incidence, of
dimension 44 before fixing the 43 centered target entries. With
a distinct finite trial position added its dimension is 45.
At a finite first mark use its equation to eliminate $M$.
Then the coefficient of $N$ in $S(\lambda)$ is $-4(\lambda-\ell)$,
so the candidate six-vector is free. The three prefix numbers
$u,v,h$ can also be varied independently by the upper octic
coefficients. At an infinite first mark its equation instead
eliminates $N$, leaving $M$ free. Hence the preceding exceptional
loci project to dimension at most 42. The same argument removes
the simultaneous conditions $g=j=0$ on the single-marking curve
itself. In particular $w$ at the virtual leading square $q(r)$
is nonzero there. The divisor $p(\lambda)=0$ in the product with
the position line is smooth on a general target: away from the
first mark use free variation of $p$ as above and generic smoothness.
At the first mark use the next paragraph. The value at infinity is
one in the reciprocal chart.

At a finite **primary** mark where $p=0$, the actual difference
has $A=0$ and $w=0$. Generally $N_*\ne0$ and $p'(\ell)\ne0$ at
every such point. On the primary incidence $A=0$ these are
respectively the nonzero polynomial $2B(vC-uD)$ and a quantity
with a free first coordinate of $N$. Each additional vanishing
is excluded by dimension. At that mark
$$
        X'(\ell)=Y_*'(\ell)=0,\qquad
        R_1'(\ell)=p'(\ell)N_*^2\ne0 .
$$
Thus (2) extends even at the primary zero on the boundary, with
value $[0:1]$. This is precisely why the $R_1$ summand is useful.
It prevents a spurious point from two different factorizations
of the same position, and also removes the generic simple
$ab=0$ obstruction in (3).

## 3. Infinity and simplicity

Where $p>0,w\ne0$, the two equations in (1) have rank two in the
six-vector at a square. More generally this holds for
$(c_0X,Y_*+c_0R_1)$ with any scalar $c_0>0$. One may first
vary $(c,d)$ perpendicular to $w$ to change $X$, and then fix
$B_*$ and vary $J$ by adjusting $e,c,d$. Use (4) to pass to the second entry of (1) on $X=0$. Their common tangent kernel is the
image of $Dq$ at the input difference, which has rank four
by the square recovery. At a finite primary mark with $p>0$,
the first derivative in the position cannot lie in that kernel,
since otherwise the marking immersion of MARKED-CURVE §2 would
have a vertical tangent. Hence the first linear factor is simple
as a common factor there.

In the chart $x=1/\lambda$, put
$$
     S^\infty(x)=q(r)+x(2\mu(P,r)-4N)+x^2(q(P)-4M).
$$
Let $\mathcal F(S,x)=((1+x^2)X,Y_*+(1+x^2)R_1)$ with all
three expressions evaluated on $S$. The degree-seven homogeneous
pair in (1), evaluated at $(1,x)$, is **exactly**
$\mathcal F(S^\infty(x),x)/x$. The omitted top square makes this
analytic at zero. The value there vanishes iff
$2\mu(P,r)-4N$ belongs to $\operatorname{im}Dq_r$, by the rank
statement and $w(q(r))\ne0$. This is precisely the actual
infinite marking condition $N=\mu(B_0,r)$ of MARKED-CURVE (3).
A simultaneous finite and infinite mark is impossible at a general
target.

At an infinite first mark compare $S^\infty(x)$ with
$q(r+x(P-2B_0))$. Their constant and linear terms coincide.
The difference in the quadratic term is
$4(\mu(B_0,P-B_0)-M)$. This vector lies outside
$\operatorname{im} Dq_r$ by the immersion test at infinity:
membership would solve the vertical derivative of
$N+xM=\mu(B_0,r+x(P-B_0))$ with $x'\ne0$. Thus the divided
homogeneous pair has a simple common zero at the first infinite
position, and removing its linear factor makes (2) defined there.
The local division by $L_\ell$ varies analytically with the first
mark in either chart, by polynomial division after a local
projective change of coordinate.

All remaining zeros of $\widehat F$ in $D_C$ now have $p>0$
and correspond to genuine second finite marks. Each is simple.
Indeed the two residual equations are valid regular local
equations of the marking after elimination of the difference.
The two marking arcs on the weak surface then meet transversely
by MARKED-CURVE §3. In particular the zero is isolated in the
two variables consisting of the first arc parameter and the new
position. The boundary contains none.

## 4. Orientations and cancellation at self-intersections

Orient the weak surface by its smooth target equations in the
ordered weak coordinates of MARKED-CURVE §1. In the product of
this surface, the position line and the four ordered difference
variables, orient the first marking by the six equations
$S(\ell)-q(Z)=0$ in the displayed order, using the usual
regular-value convention. The affine position line is oriented
by increasing $\ell$, and by decreasing $x=1/\ell$ near infinity.
Exchange of inputs changes four signs and preserves orientation.
At infinity the difference is $Z=2B_0-P-r/x$. The determinant in
the four variables is positive. The new marking equations differ
from the old ones by the common scalar $-4/x$ on the overlap,
with even exponent six in the determinant. Consequently this
orientation is global on the unordered real marking curve.

At an ordinary finite split mark the induced orientation agrees
up to the fixed sign of $h$ with the regular-value orientation
from (1) in the surface times the position line. Here are details.
Choose $A>0$, order the variables $A,C,D,B$ by an even permutation
and eliminate the first three equations with determinant
$(-2A)^3$. Put $z=B/A$. The last three residuals become
$$
 c-az+upz^2,\quad d-bz+vpz^2,\quad e-ab/(2p)+hpz^2 .
$$
Call the third $R$. Replace the first two by the dot product
with $w$ and the determinant against $w$ of the vector of the
first two times $p$ minus $pkR/h$. This is $B_*-pzw$.
The row determinant is $p^2\|w\|^2>0$ and the first new row
has $z$ derivative $-p\|w\|^2$. After its elimination the second
row is $X$, and
$$
 R=\frac{h}{p\|w\|^2}
     \left(Y_*-\frac{X^2}{\|w\|^2}\right).
$$
The two negative pivot signs cancel. The factor from (4) is
positive. Hence the claimed comparison sign is the same for
both marks at a common weak point.

At a true double value introduce the two position variables
$\lambda_1,\lambda_2$ simultaneously on the weak surface. Use
two rows (1) for each. Dividing the second pair by the nonzero
first-position linear factor at the other mark preserves its
orientation. The local degree when starting from the first
mark agrees, up to the fixed comparison sign above, with the
sign of the four-by-four determinant in this joint problem.
Switching the two positions reverses the orientation of the
domain and preserves the row orientation, as two blocks of size
two are exchanged. The two local contributions are opposite.
Thus any pair entirely inside the chosen $C$ cancels.

## 5. The real degree and its transport

On the complement of the isolated zeros, (2) gives a continuous
map to the oriented projective circle. Around a small positively
oriented disk containing one simple zero, the pair has a local
real representative and the projective circle has degree twice
the ordinary winding of that representative. Remove disjoint
such disks. The total oriented boundary of the remaining surface
has degree zero under a map to the circle. It follows that
$$
        \tfrac12\deg\big([\widehat F_1:\widehat F_2]
                       \big|_{\partial D_C}\big)
           =\sum_{\text{true second marks}}\operatorname{index}.
$$
This also proves evenness when the first-position line has no
continuous global choice of sign. By §4 only pairs with exactly
one mark in $C$ can contribute. Every such pair contributes
$1$ or $-1$ and the unlabelled inverse is uniquely determined
at a general target. This proves the asserted lower bound.

For an arc with transverse ends the boundary is piecewise smooth,
and the same proof applies. In the absence of any genuine second
mark, the projective boundary degree is zero even when the allowed
position interval changes topology inside the arc. In particular
when $p$ stays strictly positive on the full projective line, the
two end-fiber degrees agree. The absolute value is at most four. Indeed one can test the
first coordinate, which is a homogenized quintic with the first
mark removed times a positive quadratic. If this coordinate
vanishes identically, the map is constant. This last form gives a
finite list of possible levels for such an arc, without counting
nonreal points or following their labels.
