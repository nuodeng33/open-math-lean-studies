# The generic seven-product test at degree 44 with eleven real unknowns

[SIX-CHOICES](SIX-CHOICES.md) reduces the eleven choices below to
six by a rational inverse on the generic incidence. Its last
two-position test is unchanged.

This is an application of the [parallel-pencil criterion](PARALLEL-PENCIL.md).
For generic targets the entire seven-gate problem at 44, including reality
of both product directions, can be tested using eleven real scalar choices,
nine residual coefficients and a gcd of two polynomials of degree five.
The real test on the gcd is essential. We give exact examples on opposite
sides of it. Failure at one prefix or one chosen pencil does not establish
an open gap for the full problem.

Work with a monic polynomial $Y$ of degree 44 having zero coefficient at
43. Leading normalization and translation to this slice are free.
Use $P_j=\mathbb R[X]_{\le j}$, and subscripts on polynomials for
coefficients. We describe the test first, then prove the generic quantifier.

## 1. A basis and its product space

Use the sole generically possible history of [SEVEN-FLAG](SEVEN-FLAG.md).
At its fourth product write
$$
 q=X^4+dX^2+eX,\quad
 s=X^8+uX^6+vX^5+b_4 X^4+wX^3+b_2 X^2+b_1 X,\quad H=sq,
$$
$$
 \mathcal T=\langle s,q,X^2,X\rangle,\qquad
 V=\langle1,\mathcal T,H\rangle.
$$
These first four products are always real by SEVEN-FLAG §2. In its notation,
before centering, the next-to-leading coefficients of $q,s,H$ are
$t,2t,3t$. The monic final inputs of degrees 24 and 20 then have next
coefficients $6t,5t$, because the difference of the two degree-24
products has highest direction $Hs$. Hence $Y_{43}=11t$ forces $t=0$.

Put
$$
  U=u-2d,\quad V_1=v-2e,\quad W=w-2de-Ue-V_1d .
$$
Then $s-q^2-UqX^2-V_1qX-WX^3\in\langle1,q,X^2,X\rangle$.
Require $W\ne0$. One has the direct sum
$$
     V^2=P_6\ \oplus\ s P_6\ \oplus\ s^2\langle1,q,q^2\rangle.       \tag{1}
$$
Indeed $P_4+qP_2=P_6$, and multiplication of $s,q,sq$ by
the available elements gives $s,sX,sX^2,sq,sqX,sqX^2,s^2,s^2q,s^2q^2$.
The remaining $sX^3$ follows from $s q^2$ by the displayed
relation with $W\ne0$. In the opposite direction expand every product
using the same relation. The seventeen leading degrees are
$0,\ldots,6,\ 8,\ldots,14,\ 16,20,24$, all distinct.

## 2. Eleven choices and division

Use the independent-class case of PARALLEL-PENCIL §1, which is forced
by the two different final degrees. Let $F,G$ be the monic final
factors after absorbing the two readout coefficients into constants.
Thus $Y=FG+E,\ E\in V$, where $F,G\in V^2$ have degrees 24 and 20.
The form (1) gives
$$
   G=s^2(q+c)+sA+T,\qquad A,T\in P_6,\qquad F=[Y/G]_+ .
$$
The eleven choices are
$$
          u,v,b_4,b_2,b_1,\qquad c,A_4,A_2,A_1,A_0,T_6.             \tag{2}
$$
All remaining data are obtained in the following order.

* Recover
  $$
   d=(Y_{42}-4u)/3,\qquad e=(Y_{41}-4v)/3,\qquad
   w=(Y_{39}-12uv-12ue-12vd-6de)/4 .
  $$
  Indeed at drops 1, 2, 3, 5 from the top, $FG$ has the same
  coefficients as $s^4 q^3$. The other terms with a drop as small
  as four have zero next coefficient, and all other products have
  drop at least six. This also ensures that reducing the monic quotient
  F by the descending basis of (1) leaves zero in rows 23, 22, 21, 19.
* Initially set $A_6,A_5,A_3,T_0,\ldots,T_5$ to zero. For
  $j=6,5,3$ in that order, divide, reduce F by the basis (1), then
  add the residual coefficient at $12+j$ to $A_j$.
  Indeed an increment $h s X^j$ to G first changes the quotient at
  degree $24-(20-8-j)=12+j$, by $-h$. Higher eliminations are
  unaffected. This kills rows 18, 17, 15.
* The only untested row of (1) in F is now 7. Solve for
  $T_0,\ldots,T_5$ by making that residual and the five coefficients
  $E_{19},\ldots,E_{15}$ zero. These are six **affine linear** equations.
  In reversed coefficients the new tail starts at drop 15 from the
  degree of G. Quadratic changes in the reciprocal or the product
  cannot occur before drop 30. Division uses only drops through 24,
  and the five specified remainder coefficients use drops through 29.
  Require a nonzero determinant.
* Divide once more. Test $E\in V$ by reducing the remainder of degree
  at most 14 at $12,8,4,2,1,0$. Exactly nine residual coordinates
  have to vanish. The tests on F already give $F\in V^2$.

## 3. A real quadratic test on the pencil

Use the ordered lists
$$
  \mathcal T=(s,q,X^2,X),\qquad
  \mathcal B=(s^2,sX^2,sX,qX^2,qX,X^3).
$$
They stand for the displayed vectors when taking coordinates.
By PARALLEL-PENCIL §3 and $W\ne0$, in $V^2/V$ the ten vectors
$H\mathcal T,\mathcal B$ are independent. For clarity, the only
possible ambiguity after testing degrees $20,16,14,13$ would come
from $Hq$ and $s^2$. Substituting the relation for $q^2$ into
$Hq=s q^2$ yields a term $-W sX^3$ at degree 11 after eliminating
$s^2,HX^2,HX$ and old vectors and products in $\mathcal B$.
This degree is distinct from the remaining leading degrees.
Together with $H^2$ the ten vectors give all eleven quotient directions.

Write, uniquely modulo V,
$$
      F+\ell G=H^2+H L_\ell+ M_\ell,
      \qquad L_\ell\in\langle\mathcal T\rangle,\quad
                M_\ell\in\langle\mathcal B\rangle .
$$
Both lists of coordinates are affine in $\ell$.
Let $(p,a,b,c_1,d_1,e_1)$ be the six $\mathcal B$-coordinates of
$L_\ell^2-4M_\ell$ modulo V. These are polynomials of degree at most
two. Put
$$
 \Delta=V_1a-Ub,\quad N=V_1c_1-Ud_1,\quad T'=bc_1-ad_1,
$$
$$
       R_1=pN^2-T'\Delta,\qquad
       R_2=(2pe_1-ab)\Delta+2WpT'.                                  \tag{3}
$$
On $p>0,\Delta\ne0$, the class of $F+\ell G$ is a single
degree-24 product of inputs of degree 12 **if and only if**
$R_1=R_2=0$. Indeed the product must be
$$
          (H+(L_\ell+Z)/2)(H+(L_\ell-Z)/2)
$$
modulo V, where $Z=As+Bq+u'X^2+v'X$ with scalar $A,B,u',v'$
(the letters A and B here are local to the square test).
The six square coordinates must be
$$
 (A^2,2Au',2Av',2Bu'-U B^2,2Bv'-V_1 B^2,2u'v'-W B^2).
$$
Thus $A=\sqrt p$ can be chosen positive, $u'=a/(2A),v'=b/(2A)$
and $B/A=N/\Delta$. The first equation of (3) says
$p(B/A)^2=T'/\Delta$. Together with $B/A=N/\Delta$ this yields
both the fourth and fifth coordinates, by the two independent linear
forms with determinant $\pm\Delta$. The second equation gives the
last coordinate. Conversely substitution proves both equations.
In particular $p<0$ is a genuine failure of one real lift.

The coefficient of $\ell^2$ in the six-vector is itself the vector
of square coordinates of the coefficient of $\ell$ in $L_\ell$,
whose s coefficient is 1 because G is monic of degree 20. Consequently
p is monic quadratic and both potential degree-six terms in (3)
are zero. Require both resulting degrees to be five and their monic
gcd to have degree two. The last tests are that this gcd have two
distinct real roots, that p be positive at both, and that $\Delta$
be nonzero there. They can be performed by real arithmetic and signs:
for p take the sum and product of its two values, and for $\Delta$
take the product. Polynomial division or subresultants compute the gcd.
There are no additional free root variables.

The two roots give distinct real product directions because G has
degree 20. Their span modulo V contains F and G. Multiplying F and G
and adding E proves **exact** attainability for any successful test.

## 4. Why the divisions suffice for density

We justify all generic exclusions together. First work with centered monic
targets, of dimension 43. A discarded history in SEVEN-FLAG has image of
dimension less than 45 before centering. Translation and nonzero scaling
preserve its pivot history and program cost. Thus the centered monic image
has dimension less than 43 by the product decomposition using those two
operations. Its real Zariski closure is proper by semialgebraicity.

For the remaining history the following parameters describe the whole
centered monic family:

* the eight coefficients of $s,q$,
* four vectors of the four-dimensional $\mathcal T$, giving
  $B_i=(H+U_i)(H+V_i)$, $i=1,2$,
* a scalar $z$ and three arbitrary elements $G_0,F_0,E$ of V.

Indeed set
$$
  \lambda=(B_2-B_1)_{20}\ne0,\qquad
  G=(B_2-B_1)/\lambda+G_0,\qquad
  F=B_1+z G+F_0,\qquad Y=FG+E .
$$
This is the same normalization as in SEVEN-FLAG, allowing constants in
the final factors to absorb the readout. The count is $8+16+1+18=43$.
The genuine pencil parameters are $-z,\lambda-z$.
Before imposing any sign condition the map is rational on the principal
open set $\lambda\ne0$.

The required nonvanishings are $W$, the six-by-six determinant, the
values of $p,\Delta$ at both genuine pencil parameters, the two leading
quintic coefficients and a rank-eight minor of the Sylvester matrix.
Each is rational in the 43 parameters on its domain. For the last
condition, two degree-five polynomials have a gcd of degree two exactly
when their Sylvester matrix has rank eight. Indeed the kernel consists
of multiples of the coprime quotients with degrees below the gcd degree.
For genuine pencil parameters with the preceding nonvanishings, (3)
already gives two distinct common roots. The rank is therefore at most
eight. One can use the sum of squares of all eight-by-eight minors to express
the lower rank bound over the reals.

The first example in §5 gives simultaneous nonvanishing at a single
parameter tuple. Consequently the excluded source locus has dimension
at most 42. Its rational image, and the closure of that image, cannot
contain an open subset of the centered monic target space. Equivalently,
one can take a nonzero target polynomial vanishing on all those images
by algebraic dependence on each irreducible component. No explicit
exceptional target polynomial is required for the generic equivalence.
At a generic attainable target both genuine pencil parameters have
$p>0$, since the square coordinate is nonzero there and the inputs are
real. The procedure in §§1–3 recovers a successful choice by using its
actual parameters (2). Thus it is necessary as well as sufficient off
one proper algebraic subset of the target space.

In particular $d_{\mathbb R}(7)=44$ if and only if the targets passing
the eleven-variable test are dense on this slice. It is enough to pass
on every nonempty open sign region of a valid elimination, not merely
on one such region. An individual failure at an unspecified point of
the exceptional locus would not settle this question.

## 5. Two exact sign checks

Run [pencil_44.py](pencil_44.py) with SymPy and assertions enabled.
The first example is a real chart instance. The program reconstructs
both final factors, checks the quotient, remainder, rank-eight condition
and the identity modulo V for both recovered products. A second example
replaces each of the two degree-24 products by a pair of conjugate
factors with a real product. It keeps the same real prefix.

| Example | $W$ | Determinant in §2 | Two roots | $p$ at those roots |
|---|---:|---:|---|---|
| Real | −14 | $196744209152/2187$ | 6, 9 | 4, 49 |
| Conjugate factors | −14 | $-547468581241063/5038848$ | 6, 0 | −36, −36 |

The two pencil positions in the second row are real, but the factors at
both are nonreal. Here no extra attainable direction is concealed by
the divisions: any real lift supplies the polynomial identities (3)
by substitution, without needing the nonzero guards. Their gcd has
just these two roots, both impossible by sign. This rules out the
**specified pair of degree-24 directions on this pencil**. Other choices
of the eleven continuous variables for the same target remain possible.
[Exact log](pencil-replay.txt).
