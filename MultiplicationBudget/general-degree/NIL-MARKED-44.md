# A one-dimensional test for the full nilpotent marked chart

Fix **any** real
$$
 Q=t^{11}+U^3 W(t),\qquad W=4t^9+\sum_{i=0}^8w_i t^i,\qquad U^4=0.
$$
Work modulo $\langle1,t,U,U^2\rangle$. Regular means full rank on
the 39 active rows of [QUARTIC-DIRECTIONS-44](QUARTIC-DIRECTIONS-44.md).
We include the reciprocal position as well as actual arms with equal
leading coefficients. The fourth-product guard stays nonzero, the
two marks have different projective positions, and both products
are real. One may restrict to the ordinary strict chart by using
only the finite marks with distinct leading arm coefficients.

**Reduction.** There are 19 common unknowns, a single monic polynomial
division, and 17 common equations. A mark adds two unknowns and three
equations in either strict chart. A division-free test with five
unknowns and six equations covers even equal leading coefficients.
One can discard every point where the indicated common or one-mark
rows fail to be independent. The remaining common data form a smooth
surface. The one-mark data with injective projection differential
form a smooth curve immersed in that surface. A regular real solution
exists **if and only if** this explicit immersion has a transverse
double point with distinct positions. Equivalently one can use the
single-variable simple-zero test in §5.

This is a version of the double-point idea of
[MARKED-CURVE](MARKED-CURVE.md) for a singular limiting table and
a prescribed nine-dimensional target family. Genericity in the
ordinary 43 target coordinates need not hold on this family. The
reduction works at every regular solution for every $W$. In
particular it never divides by the first-layer parameter, the pure
shape pivot, an eleven-row or twelve-row determinant, or the
derivative of a position polynomial. It does not assert a real
intersection for every $W$.

## 1. The only common unknowns

Use $\mathcal A=\mathbb R[U]/(U^4)$ and polynomial division in
$\mathcal A[t]$. The 19 coordinates comprise $\tau$ and the 18 free coefficients of
$\mathcal G$ in the following expression.
$$
\begin{aligned}
 \mathcal G&=t^5+\widehat a t^4+\widehat b t^3+
                     \widehat c t^2+\widehat d t+\widehat e,\\
 \widehat a&=a+\tfrac23(kU+nU^2),\\
 \widehat b&=b+b_1U+b_2U^2+(2+4kn/3)U^3 .
\end{aligned}
$$
The last three hatted coefficients are unrestricted in $\mathcal A$.
Put $g=1+7kn/3$, $b_*=1+77kn/9\ne0$ and use the moving basis
$$
 H=t^2+\tfrac32\widehat a\,t+g U^3,\qquad
 T=t^3-\tfrac12\widehat a\,t^2+
          (\tfrac38\widehat a^2-\tfrac12\widehat b)t+(2t+\tau)U^3 .
                                                                    \tag{1}
$$
These are the same prefix slots up to old readouts.
With $H_o,T_o$ in the notation of QUARTIC-DIRECTIONS-44,
$$
 H=H_o+\tfrac32a t,\qquad
 T=T_o-\tfrac a2 H_o+(\tfrac38a^2-\tfrac12b)t .
$$
The old entries of $T_o$ at $Ut,U^2t,U^3$ are
$ak-b_1/2,\ an+k^2/6-b_2/2,\ \tau+ag/2$. The other old entries
at $Ut^2,U^2t^2,U^3t$ are $-k/3,-n/3,1-kn/3$ by the three leading
rows. In particular (1) is valid also at $k=0$.

The position variable below is $x=u+a$, with $u$ the finite position
in the old chart. The desired product after available readouts is
$\mathcal F+x\mathcal G$. Its pure leading terms are
$t^6+(x-a)t^5$. Moving an old pair of arms into the new basis
changes their $H_o$ coefficients by $a/2$ each. Thus the sum of
the new $H$ coefficients is $x$ and their product differs from
the old $P$ by $au/2+a^2/4$.

To check that the displayed leading entries of $\mathcal G$ are
forced, compare the two distinct positions in the old basis.
The coefficient of $t^5$ of a product is $u-2(kU+nU^2)/3$.
The pure $t^{10}$ row in the output identifies the common parameter
$a$ with the pure fourth coefficient of $\mathcal G$. Taking the
difference of the fourth coefficients at the two marks gives
$\widehat a$. For this calculation define (1) first by the
old prefix and the indicated low-coordinate changes. In each
product, the $t^4$ coefficient beyond $T^2+xTH$ is real. Since
$[t^4]\,(TH)=\widehat a$, the $t^4$ coefficient of $\mathcal F$
therefore agrees with that of $T^2$ up to a real constant.
Their pure parts are both $a^2-b$ by the pure ninth output slot.
The entire ninth output slot then gives
$[t^3]\mathcal G=\widehat a^2+4U^3-[t^4]T^2$, exactly the
$\widehat b$ of (1). These comparisons extend to a reciprocal position at zero by
using the scaled product in §4.

## 2. Seventeen equations

Divide $Q=\mathcal F\mathcal G+R$ with $\deg_t R\le4$.
For any polynomial of degree at most three let $(A,B,C,D)$ denote
its four coefficients in $T,H,t,1$ over $\mathcal A$, in that order.
Use subscripts $j$ on such coefficients to select $[U^j]$.

* Require $[t^4]R=0$ in $\mathcal A$, giving four equations.
* In $R=A T+B H+C t+D$ require $A,B,C$ to be real and $D_3=0$,
  giving ten equations. This is exactly the final readout condition.
* The degree bounds
  $\deg_t(\mathcal F-T^2)\le3$ and
  $\deg_t(\mathcal G-TH)\le3$ follow by the definitions.
  For $J=F,G$ use $A^J,B^J,C^J,D^J$ for their respective coefficients.
  Require $A^F_3=0$, giving one equation. The corresponding
  $A^G_3$ vanishes identically.
* Let $\rho$ be the cubic entry of the $t$ coefficient in the
  moving basis of $H^2-Tt$. Require two more equations,
  $$
                  b_* C^J_3=\rho B^J_3,\qquad J=F,G.                \tag{2}
  $$

In fact the three high cubic entries in the moving basis are
$$
 \begin{array}{c|ccc}
      & A_3&B_3&C_3\\ \hline
 H^2-Tt&0&b_*&\rho\\
 Ht&0&0&0\\
 t^2&0&0&0 .
 \end{array}
$$
For example the first two full coefficients in the first row
are $7\widehat a/2$ and
$29\widehat a^2/8+\widehat b/2+(2g-2)U^3$.
The $t$ coefficient of $Ht$ is
$-27\widehat a^2/8+\widehat b/2+(g-2)U^3$.
The stated entries follow from (1).

Consequently the product of the two $H$ coefficients in a mark must
be the affine function
$$
               P(x)=(B^F_3+xB^G_3)/b_* .                            \tag{3}
$$
Indeed the independent true products give (2) at two positions
and the identities are affine. Conversely, once (2)–(3) hold,
subtracting the base arms at any position leaves only the two low
nonconstant layers in the three high coefficients of the remainder.

## 3. Finite marks

Take $x,\delta,\omega,d_1,d_2$ and put $P=P(x)$.
The arm coefficients at $H$ and $t$ are, respectively,
$$
       p_\pm=(x\pm\delta)/2,\qquad b_\pm=(-P\pm\omega)/2.
$$
The first equation is $\delta^2=x^2-4P$.
The sum of the $t$ coefficients must be $-P$ by degree four.
The difference after subtracting the product of the two arms
$T+p_\pm H+b_\pm t$ is
$$
 R_x=(\mathcal F-T^2)+x(\mathcal G-TH)-P(H^2-Tt)
        +(xP+\delta\omega)Ht/2-(P^2-\omega^2)t^2/4.
$$
Write $R_x=A T+B H+C t+D$. The remaining five equations are
$$
 \begin{aligned}
 2B_i&=xA_i-\delta d_i,\qquad
 2C_i=-P A_i-\omega d_i,\qquad i=1,2,\\
 2D_3&=A_1A_2-d_1d_2.                                               \tag{4}
 \end{aligned}
$$
Indeed add $\sum_{i=1,2}(A_i\pm d_i)U^i/2$ to the respective
arms. The two cross terms give the first four equations and the
product of the added terms gives the last. Real arm constants
can be absorbed into readouts. All remaining corrections are real
linear combinations of $T,H,t,1,U,U^2$. This proves exactness
even at $\delta=0$, including infinitesimal variations there.

For $\delta\ne0$ use just $x,y=\omega/\delta$.
Take $z=(P+xy)/2$, $B_0'=T-zt$, $B_1'=H+yt$ and subtract
$$
 (B_0')^2+xB_0'B_1'+P(B_1')^2
$$
from $\mathcal F+x\mathcal G$. Expand the difference as
$A B_0'+B B_1'+\psi t+\chi$.
The two pure shifts have centered the arms so just three tests
remain when $x^2-4P>0$.
$$
     \psi_1=\psi_2=0,\qquad
     \chi_3=\frac{x(A_1 B_2+A_2 B_1)-2P A_1 A_2-2 B_1 B_2}{x^2-4P}.
                                                                    \tag{5}
$$
This follows also by eliminating $d_i$ from (4).
The two $A_i,B_i$ here denote the nonconstant components of
the first two coefficients, unaffected by the change of basis.

## 4. A reciprocal mark

Use the scaled polynomial $\mathcal G+v\mathcal F$,
$P'=vP(1/v)$ continued affinely to zero, and two coordinates $v,z$.
Put
$$
 Y=-P'+2vz,\qquad N=H+Yt,\qquad J=T-zt,\qquad D'=1-4vP'>0 .
$$
Here $z$ is the finite shift in $J$. The pure fourth row uses
$Y-2vz+P'=0$. Subtract
$$
                   vJ^2+NJ+P'N^2
$$
and expand the difference in $J,N,t,1$ as $A,B,\psi,\chi$.
Choose $\eta,\nu$ in the span of $U,U^2$ so that
$$
     2v\eta+\nu=A_1U+A_2U^2,\qquad
     \eta+2P'\nu=B_1U+B_2U^2 .
$$
The determinant is $-D'$. Require
$$
          \psi_1=\psi_2=0,\qquad
     \chi_3=[U^3]\,(v\eta^2+\eta\nu+P'\nu^2).                          \tag{6}
$$
Inserting $J'=J+\eta,\ N'=N+\nu$ gives the single actual product
$$
    \big((1+\sqrt{D'})N'+2vJ'\big)
         \big(2J'+4P'N'/(1+\sqrt{D'})\big)/4 .
$$
The unused real and low entries are restored by readouts as before.
At $v=0$ this is $N'(J'+P'N')$, covering the product of a monic
degree-three and a monic degree-two arm in $t$, with their two
independent low pairs. For $v\ne0$ the same identity is $v$ times
the base product in §3, since $z=(P+xY)/2$ for $x=1/v$.
The reciprocal here uses the shifted position $x$. Its relation to
the old $u$ is given by the local
diffeomorphism $1/x=(1/u)/(1+a/u)$ near zero.

## 5. The one-dimensional test

The 17 common equations and the two marked systems give as many
equations as variables. At distinct projective positions, the pair
of completed products determines $\mathcal F,\mathcal G$ by linear
interpolation. Conversely the two marked systems individually
supply products of the prescribed pencil. Multiplying the two
factors and adding back the old readouts gives the required output.
The constructions in §§1–4 are mutually inverse after fixing arm
order and absorbing real arm constants, and hold also with
square-zero infinitesimal increments. Indeed all divisions use
monic polynomials or the indicated nonzero pivots. The root with
positive discriminant is smooth, and (4) keeps the actual difference
variables when that chart is unavailable. Thus the square reduced
system has invertible derivative exactly at the regular programs.

Take the regular part of the common equations and the part of the
single-mark curve where its combined rows have full rank and its
projection to the common data has injective differential. Every
regular pair belongs to these loci. Dependence of any indicated
rows would be a dependence of rows for the pair, and a tangent
vector varying only one mark in a kernel would also give a kernel
for the pair. On these loci the paired tangent space is precisely
the intersection of the two projected tangent lines. This proves
the asserted transverse intersection test, with the explicit
requirement of distinct positions.

There is also a test by a single scalar function on an interval.
Take any local parameter on the first marked curve. For the second
mark with $j$ variables, solve any $j$ of its $j+1$ equations with
invertible derivative in those variables at the proposed point.
The last equation is now a function of the first parameter alone.
A simple zero, with all the indicated guards, gives a regular pair.
At every regular pair some such choice exists, by the injective
differential just proved and the Schur complement. Thus it suffices
to follow real one-mark curves and test transverse scalar zeros.
This conclusion needs no general-position assertion about the
rest of the curve.

For the ordinary invertible lower and upper charts the construction
in [NIL-POTENTIAL-44](NIL-POTENTIAL-44.md) reduces the common system
to two equations on four scalars. The strict marked curve there
has five equations on just six scalars. This specialization also
expresses the two lower marking equations as the first and second
derivatives of one pure polynomial remainder coefficient.
