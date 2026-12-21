# One intrinsic equation for the second position at degree 44

Use the finite markings of [MARKED-CURVE](MARKED-CURVE.md).
The real curve of markings is nonempty for **every** target by
[ONE-DIRECTION](ONE-DIRECTION.md). We give a single equation
on this curve that detects a second position without the two
extraneous divisors of the raw resultant.

**Theorem.** There is an absolutely irreducible polynomial
$\mathcal D$ of degree ten in the six middle coefficients of the
square test. At a general degree-44 target, on the entire ordered
finite-marking curve, its zeros are simple and are exactly the
points with a second *complex* product at a different position.
At a real zero the second position is real. A single sign at it
decides whether the second pair of inputs is real.

Exchanging the two factors in the first marking sends
$\mathcal D$ to $-\mathcal D$. In particular, on a loop of real
finite markings that exchanges the two inputs, the number of
second positions encountered is odd, counting both signs at the
second position. Section 5 specifies the parity statement and
the condition under which it forces a seven-product solution.

## 1. The polynomial

Write the four-dimensional square map of MARKED-CURVE as
$$
 C(a,b,c,d)=
 (a^2,2ac,2ad,2bc-ub^2,2bd-vb^2,2cd-hb^2),\qquad h\ne0 .
$$
Let $n=(a,b,c,d)$ be the ordered input difference at the chosen
finite mark. Move that position to zero. The right side of (2)
of MARKED-CURVE is now
$$
       C(n)+tK+t^2C(r)=(p,A,B,E,F,G),\quad
                   r=(1,f,g,j),\quad K\in\mathbb A^6.               \tag{1}
$$
Here $E,F,G$ are **coordinates** of the square test, independent
of the notation for terminal factors. Over the full marked
parameter space $u,v,h,n,f,g,j,K$ are independent coordinates
on $h\ne0$. Indeed choose the quartic, prescribe $H_6,H_5,H_3$
by $u,v,h$, choose the other prefix entries freely, then choose
the first mean, difference and position and the linear term
$r$ in the mean coefficient. The six lower product coordinates
of the monic degree-20 factor prescribe $K$ independently by
multiplication by $-4$ and translation. Components in the old
space and the last readout are free. This gives ordinary affine
coordinates along with the remaining parameters.

Put
$$
 \Delta=vA-uB,\quad N=vE-uF,\quad T=BE-AF,\qquad
 z=vc-ud,\quad z'=vg-uj .
$$
With homogeneous resultants of the indicated degrees, define
$$
 \begin{aligned}
 q_1&=(pN^2-T\Delta)/t,\qquad
 q_2=((2pG-AB)\Delta+2hpT)/t,\\
 I&=\operatorname{Res}_{2,2}(p,\Delta)/a,\qquad
 J=\operatorname{Res}_{2,2}(\Delta,N)/(zz'),\\
 \mathcal D&=\operatorname{Res}_{4,4}(q_1,q_2)/(I J^2).             \tag{2}
 \end{aligned}
$$
The first line consists of quartics or lower degrees, since the
two numerators vanish on $C(n)$ and their degree-six coefficients
vanish on $C(r)$. The divisions in the other lines are **polynomial
divisions in the universal variables**. Evaluate the resulting
polynomial, not a numerical $0/0$, at points where a denominator
vanishes. For the first two divisions this is explicit. Let
$p_1,D_1,N_1$ be the coefficients of $t$ in $p,\Delta,N$.
Then
$$
 \begin{aligned}
 I&=4a(az'-z)^2-(aD_1-2p_1z)(2p_1z'-D_1),\\
 J&=16zz'(af-b)^2-4(aN_1-bD_1)(fD_1-N_1).
 \end{aligned}                                                     \tag{3}
$$
These follow from the quadratic resultant using
$(p_0,\Delta_0,N_0)=(a^2,2az,2bz)$ and
$(p_2,\Delta_2,N_2)=(1,2z',2fz')$.

## 2. All components of the raw resultant

Work over $\mathbb C$ and write $R=\operatorname{Res}_{4,4}(q_1,q_2)$.
First take general $u,v,h,n,r$. The polynomials $I,J$ are distinct
irreducible quadrics in $K$ even over the algebraic closure of the
coefficient field. Each expression in (3) has the form of a
nonzero constant minus the product of two independent linear
forms. They are primitive over the polynomial ring in the other
variables. For $I$, use the coefficients of $p_1^2$ and $D_1^2$,
which are $4zz'$ and $a$. Replacing $D_1$ by its linear form on
two free entries of $K$ adds no common factor since $u,v$ are
coprime. For $J$ use the coefficients $4a,4bf$ of $N_1^2,D_1^2$
and the same argument with disjoint pairs of entries. Thus both
are irreducible in all variables together.

At any fixed $t\ne0,\infty$ the right side of (1) is an invertible
affine function of $K$. In those six coordinates the simultaneous
vanishing of the two cubics has the following description.

* On $p\Delta\ne0$ the square test of [PENCIL-44 §3](PENCIL-44.md#3-a-real-quadratic-test-on-the-pencil)
  recovers a square over $\mathbb C$. The two differences giving
  it are negatives of each other.
* On $p=0$ the equations reduce to $T\Delta=AB\Delta=0$.
  This gives $p=\Delta=0$ and sets of codimension at least three:
  if $\Delta\ne0$ one of $A,B$ vanishes, and $T=0$ forces one
  further entry.
* For $p\ne0,\Delta=0$ we need $N=0$, and then $T=0$ automatically
  for $(u,v)\ne(0,0)$. This gives $\Delta=N=0$.

After allowing one variable $t$, the codimension-three exceptions
cannot contribute a hypersurface in $K$. The second and third
items give $I=0,J=0$ respectively, since at general parameters
their common roots avoid zero and infinity. The first gives a
single irreducible candidate, the closure of
$$
              K=\big(C(w)-C(n)-t^2C(r)\big)/t,
                   \quad t\ne0,\quad w\in\mathbb A^4 .              \tag{4}
$$
The square has $p\Delta\ne0$ on a dense open of this incidence.
At that locus the two cubic equations have independent derivatives:
in coordinates with fixed $p,A,B$, take $N,T$ as the other two
coordinates besides $G$, using $\Delta\ne0$. The first equation
solves for $T$ and the second for $G$. Therefore at the endpoints
$t=0,\infty$ the two respective derivative conditions on $K$
are independent for general $n,r$. These give no new divisor.

There is no factor of $R$ depending only on the parameters before $K$.
Indeed whenever $(u,v)\ne(0,0)$ the two cubics have no common
factor in the six coordinates. The first is independent of $G$,
and no factor of $p\Delta$, the coefficient of $G$ up to a unit
in the second, divides the first. At a finite nonzero position
the incidence thus has dimension at most five in $(t,K)$
on every such parameter slice. For an endpoint to give a common
zero for all $K$, both cubic gradients there must vanish.
At $C(n)$ two partial derivatives are $4b^2 z^2$ and $4a^3z$,
from $p$ in the first equation and $G$ in the second. Simultaneous
vanishing forces $a=b=0$ or $z=0$. The latter hypersurface is
irreducible, and there the derivative in $E$ of the second cubic
is $2hpB$ since $\Delta=0$. This is generically nonzero there.
The same argument for $r$ uses first coordinate 1. Thus parameter
slices giving an identically vanishing resultant have codimension
at least two.

## 3. Multiplicities and the degree-ten calculation

The two extraneous factors enter $R$ at least as $I J^2$.
For $I$ a common root suffices. For $J$, at a general point of
that divisor choose the simple common root of $\Delta,N$.
There $T=0$. In the local ring at that root the first numerator
of (2) belongs to the square of the ideal $(\Delta,N)$, since $T$
equals $(A N-E\Delta)/u$ when $u\ne0$.
The second numerator has generically simple root in $t$ there:
vary the coefficient $G$ of the square vector at that point, using
$p\Delta'\ne0$. Follow this simple root of $q_2$ analytically.
At the continued root, $q_1$ vanishes at least quadratically
in the transverse parameter to $J=0$. Dividing $q_2$ by the monic
factor for that root and using multiplicativity of the resultant
gives the stated multiplicity. This proves polynomial divisibility
in all coordinates by primitivity.

In degree $i=0,\ldots,4$ of either quartic, the degree in $K$
is at most $\min(i+1,5-i)$. Indeed in a cubic with factors from
(1) a factor of $K$ costs one place from either end. Index the
Sylvester columns by $0,\ldots,7$, with row shifts
$0,0,1,1,2,2,3,3$. In column $l$ and shift $k$ use the bound
$l-k+1$ for $l<4$ and $5-l+k$ otherwise. A determinant term has
degree at most $8+10-2=16$ in $K$, since the sum of row shifts
on the right is at most ten and that on the left at least two.
Thus $\deg_K\mathcal D\le10$.

The following single integer line proves equality and rules out
any further multiplicity:
$$
 \begin{gathered}
 (u,v,h)=(2,3,5),\quad n=(2,3,1,4),\quad r=(1,4,2,1),\\
 K=(7,5,9,4,7,2)+s(3,2,1,6,7,-1).
 \end{gathered}
$$
The two unnormalized quadratic resultants are
$-4(380s^2+1761s+1212)$ and $-160(2s-15)(12s+65)$.
After dividing $R$ by the first and the square of the second,
the quotient has degree ten, is squarefree and is coprime to their
product. [Exact calculation](second_position.py) and
[coefficients](second-position-replay.txt), using SymPy with
`python -B second_position.py`. This quotient differs from
$\mathcal D$ on that line by a nonzero constant.
Consequently the two multiplicities are exactly one and two,
and the remaining component really is a hypersurface. By §2
it is the irreducible closure of (4) and appears just once.
This proves absolute irreducibility over all variables and
also geometric irreducibility in $K$ for general fixed data.

## 4. Regularity, real sign and recovery by the normal

The open part of (4) gives actual second positions, with no
condition on the order of either pair. Over $\mathbb C$ this is
exactly the two-marking incidence used in MARKED-CURVE. Over
$\mathbb R$ the first ordered pair is already real. A general
point of $\mathcal D=0$ has only one new position $t$, and it
has $p(t)\Delta(t)\ne0$. To see this directly, discard $I J=0$,
endpoint coincidences, the vanishing of $a z z'$ and the failure
of the regular two-marking guards. The two quartics have exactly
one common root with gcd degree one: a Sylvester corank of two
would make all derivatives of its determinant zero, contradicting
the simple component at a smooth general point. The cubic square
test then reconstructs the new difference up to sign. These are
open conditions on the irreducible divisor, nonempty by the
preceding calculation. Conversely any actual second position
lies on the divisor by (4), even before the guards are applied.

On multiplying by the remaining free parameters the divisor in
the total finite-marking chart is irreducible of dimension 43,
dominant onto the 43-dimensional target by the regular
seven-product example in CUBIC-LINE. Proper exceptional subsets
of it have dimension at most 42. This justifies imposing all the
preceding guards at **every zero** over a general target. The
map of the smooth open divisor to the target is generically
étale in characteristic zero. Removing the image of its critical
locus makes all the zeros on the marked target curve simple.
The case of a simultaneous marking at infinity is already
excluded for general targets by MARKED-CURVE §2.

For a real marked point the unique common root of the two real
quartics is real. At a zero write $L=\nabla_K\mathcal D$ and
$C_0=C(n), C_2=C(r)$. Differentiating (4) in $w$ and $t$ with
the endpoint data fixed gives
$$
 L\cdot C(w)=0,\qquad L\cdot C_0=t^2 L\cdot C_2,\qquad
                    t=-\frac{L\cdot K}{2 L\cdot C_2}.             \tag{5}
$$
For the first equality use the radial variation in $w$.
The denominator in the last equality is generically nonzero.
Indeed $D C_w$ has rank four generically. Its image contains
$C(w)$, and the classes of $C_0,C_2$ in the two-dimensional
quotient are generically independent. The squares span all six
coordinates by (1) of MARKED-CURVE, also when their first input
coordinate is normalized to 1 by scaling. Thus each can be
chosen successively outside the required proper span.
The normal annihilates $C_0-t^2 C_2$ in this quotient, and cannot
annihilate $C_2$ too. Nonvanishing of $L$ follows from the rank
five of (4) and generic smoothness of its hypersurface in $K$.
This proves (5) on the required open incidence.

The real test from PENCIL-44 is precisely $p(t)>0$.
Equivalently, at a zero set
$$
       \mathcal P=4a^2(L\cdot C_2)^2
             -2p_1(L\cdot K)(L\cdot C_2)+(L\cdot K)^2 .             \tag{6}
$$
Then $\mathcal P$ is nonzero and the new inputs are real exactly
for $\mathcal P>0$. A negative value gives conjugate inputs.
The single equation and sign apply on all finite markings at
a general target without introducing an unknown second position.

## 5. Parity and the remaining issue

The quartics and their raw resultant are unchanged by
$n\mapsto-n$. In (3), $I$ changes sign and $J^2$ is unchanged.
Hence $\mathcal D(-n)=-\mathcal D(n)$, as a polynomial identity
including all points where one of the unsimplified resultants
vanishes.

On an interval in the finite real marked curve choose continuous
ordered inputs. For endpoints away from the zeros, the parity
of the number of intervening zeros is given by the relative signs
of $\mathcal D$ there. For a closed loop of unordered finite
markings, counted with transverse passages or once round a smooth
component, this number is odd exactly when lifting the loop
exchanges the inputs. Equations (5)–(6) distinguish an actual
second split from the conjugate alternative. For example on an
arc with $p_1^2<4a^2$ the monic quadratic $p$ is everywhere
positive. Opposite signs of $\mathcal D$ at its ends suffice
for a real solution. This particular restriction on $p_1$ cannot
persist on a loop reversing the inputs, since $a$ must then pass
through zero.

Thus for a general target it suffices and is necessary that some
finite real marking admit
$$
                        \mathcal D=0,\qquad \mathcal P>0.
$$
Every real two-position pencil contributes two unordered marks,
one for each position. A crossing caused solely by two different
factorizations at one position does not contribute. The theorem
does not establish a positive crossing for all general targets.
The monomial construction of ONE-DIRECTION supplies an entire
real tail on which there is none. Moreover the odd count on an
exchange loop can consist entirely of negative second directions
even [with the target fixed](FIXED-EXCHANGE.md).
