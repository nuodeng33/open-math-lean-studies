# Two full scalar C incidences, one scalar, and all of history 39

Use centered monic outputs of degrees $32,44,56$ and the ordered
charts of [POLAR-LIFT](POLAR-LIFT.md) §1 and [CUBIC-LINE](CUBIC-LINE.md). This construction uses
**complete scalar outputs** at degree 32, including every old
readout. The common-prefix requirement applies to the first four
products. No fifth or sixth product is shared.

**Results.**

* The algebraic locus of pairs of degree-32 C outputs with a
  common four-product space has dimension 54. On an ordinary
  open set of this locus the two scalar outputs recover the common
  space and both unlabelled C programs uniquely by rational
  operations. The space is read from the **first tangent space**
  of the joint locus. The true real requirement is just two
  independent signs.
* The unordered pair incidence times one free scalar is birational
  to the ordinary unlabelled parameter space of history 39.
  The transfer is explicit, equivariant for signed input dilation,
  and preserves the two actual product signs in both directions.
  This is a statement about upper program data. It does not
  assert rational invertibility of the degree-56 output map.
* There are relatively open sets on this incidence with either or both
  signs wrong, on which the **entire real affine line** between
  the two scalar outputs has regular programs in each of
  A, B and C. Also the quadratic interpolation of the two original
  C products has regular programs in all three charts at every
  real parameter. The entire induced lines at 44 and 56 have
  regular programs of the ordinary seven-product and history-39
  charts respectively. Yet even the pair of endpoints cannot
  be approximated by two C programs having a common prefix.
  Thus checking all these scalar incidences, including every
  point of the interpolations, loses a joint condition on
  full-dimensional sets. This obstruction concerns the chosen
  incidence, and leaves possible other presentations of the
  same upper target intact.

## 1. The two complete scalar outputs

Use $E=\langle1,X,X^2,X^4\rangle$, $E^+=\langle L,X^2,X\rangle$,
where $L=X^4+dX^2+eX$. Write
$$
  H=X^8+uX^6+vX^5+jX^4+wX^3+kX^2+lX,\quad
  T=HL,\quad V=E+\langle H,T\rangle,\quad
  V'=E+\langle T\rangle,\qquad h=\operatorname{res}(H/L)\ne0 .
$$
Use these actual prefix representatives. The six-product C
outputs with this common prefix can be written
$$
 \begin{aligned}
 Z_i&=P_iD_i+w_i,\qquad D_i\in H+E,\quad w_i\in V',\\
 P_i&=(T+a_iH+p_i)^2-K_i(H+n_i)^2+v_i,\qquad
                         p_i,n_i\in E^+,\quad v_i\in V .            \tag{1}
 \end{aligned}
$$
The letter $v_i$ denotes an old readout, unrelated to $v=H_5$.
The freedom of the constant of $P_i$ replaces the $H$
coefficient of the usual final readout since $D_i\in H+E$.
This is an invertible triangular change. The other normalization
is to write the half-difference of the two fifth-product inputs
as $\sqrt{K_i}(H+n_i)$. It is valid on $K_i\ne0$, with the
remaining square-root sign just exchanging the inputs.
The charts are true real charts on $K_i>0$; negative $K_i$
still give real coefficients in (1) but need further analysis
before one could infer anything about their realizability.

Let $\mathcal I$ be the Zariski closure of the image of (1).
One can take the base field to be the reals and use the geometric
generic points over the complex numbers. There are eight common
parameters and
$$
              1+3+1+3+6+4+5=23
$$
individual parameters per scalar. The parameterization is
polynomial and the source is irreducible. Each individual output
is square dominant with its 31 parameters, by the C chart of
POLAR-LIFT and its regular real points. The differential of the
pair has rank 54 generically, since its kernel lies in the kernels
of both individual full differentials. Consequently
$\dim\mathcal I=54$. Since the strict true signs define a real
open set, their images are also Zariski dense in this same locus.

## 2. A short recovery of the octic operand at a given prefix

Drop the subscript and fix $H,L$. First determine $D=R+\lambda$
with $R=H+W$, $W\in E^+$. A positive subscript on a Laurent
bracket here discards the constant as well. The formulas are
$$
 \begin{aligned}
 a&=\operatorname{res}(Z/T^2)/(2h),\\
 W&=[Z/T^2-H-2aH/L]_{>0},\qquad
 \sigma=\operatorname{res}(WL^2/H),\\
 \lambda&=-\operatorname{res}(Z/(RH))/\sigma .                     \tag{2}
 \end{aligned}
$$
These require only the high part of the scalar output through
degree 15. For the first line expand $Z/T^2$. Its terms after
$D+2aD/L$ have degree at most zero and no residue, using
centering at the leading degree of each correction. This also
gives the next line. For the last line use
$\operatorname{res}(P/H)=0$ since $P\in V^2$, and
$$
   P=T^2+2aTH+O(X^{16}),\qquad
   \operatorname{res}(P/(RH))=-\sigma .
$$
Here the error has no row 15, and in $2aT/R$ the correction
to $2aL$ is a centered term of degree at most zero.
In $T^2/(RH)=HL^2/R$ the residue is
$-\operatorname{res}(WL^2/R)=-\sigma$.
Finally $w_i/(RH)$ does not reach the residue.
This proves (2). The guard $\sigma\ne0$ is generic already at
fixed prefix, since the coefficients of $W$ on $X^2,X$ enter
$\sigma$ with multipliers $2e-v,2d-u$. If both vanish,
$W=L$ gives $\sigma=-h$ by the reciprocal head calculation.

With $D$ known, $Z/D$ determines $P$ through ordinary
row 5 since $w_i/D$ has degree at most four.
In the product basis of [PENCIL-44](PENCIL-44.md) the four cross entries and
the first five square entries of $P$ are therefore known.
Indeed the ambiguous terms are just the three free entries at
$4,2,1$, the constant, and the cubic in the low basis.
For the two degree-16 pivots $TL,H^2$ use also the
degree-11 entry, with pivot $-h$ after eliminating $H^2$
and the higher rows, exactly as in PENCIL-44 §3.
The polar square test reconstructs the unordered pair of shifts
rationally here. Concretely the cross terms give
$2(aH+p)$, the first square gives $4K$, and the other
four coordinates of $4K q(H+n)$ give the two entries of
$n$ at $X^2,X$ and the remaining quartic entry by linear
elimination, using the nonzero separating determinant
$\Delta=(v-2e)q_2-(u-2d)q_3$.
Here $q_2,q_3$ are the second and third components of that
square. The guards $K\Delta\ne0$ are generic, allowing the
prefix to vary. In particular no real square root is necessary
for reconstruction of the unlabelled parameters.

The remaining shifts at $T,H$ of $v_i$ follow from the
known rows of $P$. Solve linearly for $v_i\bmod\langle T,H\rangle$
and $w_i$. The nine resulting columns are those of $DE+V'$.
They are independent. Indeed $D(bL+cX^2+fX+g)\in V'$
forces $c=f=0$ at rows 10 and 9, and forces
$bWL\in V$. The map $q\mapsto Lq\bmod V$ on $E^+$
is injective by $h\ne0$, while $W\ne0$ by $\sigma\ne0$.
Thus $b=0$, and then $g=0$ from row 8. All solutions are
therefore rational in the scalar and the given prefix on the
ordinary image.

## 3. The common prefix from two low tangent spaces

At a general point $z=(Z_1,Z_2)\in\mathcal I$, let
$$
  B_1=\{b\in\Pi_{12}:(b,0)\in T_z\mathcal I\},\qquad
  B_2=\{b\in\Pi_{12}:(0,b)\in T_z\mathcal I\}.
$$
Then
$$
                         B_i=V+D_i E .                             \tag{3}
$$
To see this work at an ordinary lift where both individual
differentials are invertible and the joint point is smooth.
Any tangent with second output fixed keeps the whole common
prefix and all second coefficients fixed. A variation of the
first output through degree 12 keeps $D_1$ fixed by (2), and
keeps the two shift lists up to exchange and the $T,H$
coefficients of $v_1$ fixed by the reconstruction in §2.
Hence it belongs to $D_1 E+V'=D_1 E+V$.
Conversely every direction there comes from varying those
nine shifts. Interchange the two outputs for $B_2$.

Write $D_i=H+W_i+\lambda_i$.
The two independent $W_i\in E^+$ of a general pair give
independent classes $LW_i\bmod V$ by the same injectivity
used above. Since the other new columns $D_i X^2,D_i X$
have pivots 10, 9, it follows that
$$
          (B_1\cap B_2)\cap\Pi_8=E+\langle H\rangle .               \tag{4}
$$
Indeed in either $B_i$ any vector with rows 12, 10, 9
removed lies in $E+\langle H,LW_i\rangle$, and the two
extra lines are independent modulo the common space.

Recover the reduced monic octic from (4). The additive
logarithmic triples of (1) give
$$
       [Z_1]=[Z_2]=3[H]+2[L],\qquad
                    [T]=([Z_1]-[H])/2.
$$
In $B_1\cap B_2$ impose a monic twelve with these three
drops. It exists since $T$ is one, and the difference of
two such choices has degree at most eight by the missing
eleventh row and the two fixed entries at 10 and 9.
Thus (4) and this twelve give exactly $V$.
Recover $H,L$ as in [SHARED-PREFIX](SHARED-PREFIX.md) §1 by the nonzero
determinant $-h$, then use §2 twice.

In particular the **first tangent** of the joint scalar locus
determines the common incoming space. All operations are
rational on minor charts, since the tangent itself is a kernel
of the differentiated defining equations of $\mathcal I$.
One need not differentiate an inverse or select a path through
a discriminant. Equivalently one can use the preceding argument
at each geometric generic preimage to prove that the polynomial
map (1) has generic degree one. The ordinary open is an open
of the pair incidence, rather than of the 62-dimensional
ambient product of scalar targets. Removing the exceptional
source loci costs a dimension because the source and its
image have equal dimension.

On a smaller nonempty Zariski open of $\mathcal I$ this gives
an actual regular inverse of (1) in the unlabelled variables.
Consequently a real ordinary pair has a shared real C program
if and only if $K_1,K_2>0$. The same equivalence holds for the
Euclidean closure of the true shared C incidence on this open.
Indeed the chart inverse is continuous, and the two signs
cannot change in a small neighborhood with both nonzero.
Any degenerate actual data not in the unlabelled chart may
be approximated with the same two outputs in the limit by
perturbations of the ordered parameters, so they do not add
extra ordinary pairs to this closure.

## 4. One free scalar gives all of history 39

Let
$$
 \begin{gathered}
    \tau=(P_2-P_1)_{20}=2(a_2-a_1)\ne0,\quad
    \kappa=\tau^2/4,\quad
    A=(P_1+P_2)/2,\quad G=(P_2-P_1)/\tau ,\\
    E_0=(D_1+D_2)/2-H,\qquad E_1=(D_2-D_1)/\tau,\\
    W_0=(w_1+w_2)/2,\qquad W_1=(w_2-w_1)/\tau .
 \end{gathered}
$$
These quantities are invariant under exchange of the two scalar
outputs. Both $E_i$ belong to $E$, both $W_i$ to $V'$.
In particular
$$
 \begin{aligned}
 \overline Z=(Z_1+Z_2)/2&=A(H+E_0)+\kappa G E_1+W_0,\\
 \dot Z=(Z_2-Z_1)/\tau&=G(H+E_0)+A E_1+W_1 .
 \end{aligned}                                                     \tag{5}
$$
Write $E_0=b_4X^4+b_2X^2+b_1X+b_0$ in ordinary coordinates,
$W_0=c_T T+C$ with $C\in E$.
The following particular linear reallocation of the eighteen
remaining coordinates preserves every signed dilation weight:
$$
 \begin{aligned}
 D&=T+b_4H+\kappa E_1,\\
 w_7&=\kappa^2 W_1+h^4\kappa b_0 H,\\
 w_8&=\kappa^3 C+h^2\kappa^4 b_2 H+h^5 b_1 A+\kappa^2 c_T G .
 \end{aligned}                                                     \tag{6}
$$
Each entry of the lower lists is used exactly once. The maps
are linear for fixed prefix and $P_1,P_2$ and have linear
inverses on $h\kappa\ne0$. With **one** new real scalar $t$
form
$$
         Y(t)=(A+tG)G+w_7,\qquad
         N(t)=D Y(t)+w_8 .                                         \tag{7}
$$
The degrees and next coefficients are $44,0$ and $56,0$.
In general, an output of degree $n$ is sent by dilation
to $s^n f(X/s)$, $s\ne0$. The weights of
$H,L,T,\tau,\kappa,h,A,G,t$ are $8,4,12,4,8,5,24,20,4$.
The coefficients $b_4,b_2,b_1,b_0,c_T$ have weights
$4,6,7,8,20$, the polynomial lists $E_1,W_1,C$ have
assigned degrees $4,28,32$. This proves the signed
equivariance of (6)–(7), including input reflection.
Leading scaling and translation can be restored afterwards.

Whenever the common pair is genuine, $P_1,P_2$ need only
two products over the common prefix. They give both $A,G$
and the readout corrections in (6). Thus (7) uses a genuine
seven-product and a genuine eight-product evaluation, with
the first six spaces independent of $t$.

For the converse recall the ordinary history-39 form
$$
     F_{24}G_{20}+w_7,\qquad
     D(F_{24}G_{20}+w_7)+w_8 ,
$$
where $F_{24},G_{20}$ are the normalized monic operands of
the seven-product chart, $w_7\in V$,
$D\in T+E+\langle H\rangle$, and $w_8$ is in the complement
of $T$ in the six-product space using the classes of the
two high operands and $E,H$. These are the upper chart
coordinates of POLAR-LIFT §5 and [COMMON-FIBER](COMMON-FIBER.md) §2. One moves
the $T$ readout to the constant of the seven-product output,
using $D-T\in E+\langle H\rangle$. For a particular choice
of representatives the complement may be taken to use the
actual $F_{24},G_{20}$ themselves. Changing them by a fixed
old vector is triangular in the readout coefficients. The
removal of $T$ is unique since the coefficient of $T$ in
$D$ is one.

Use the ordered monic fifth and sixth products $P_1^\circ,P_2^\circ$
without their old shifts. Their difference at 20 is $\tau$.
Then $G_{20}$ differs from the divided difference by an old
vector. Choose the unique $t$ with
$$
      A=F_{24}-tG_{20}
                \equiv(P_1^\circ+P_2^\circ)/2\pmod V .
$$
It is read directly from row 20.
Set $P_i=A\pm\tau G_{20}/2$ in the corresponding order.
The differences $P_i-P_i^\circ$ give exactly the six old
coefficients of each $v_i$. In particular the degree-24
and degree-20 representatives can now be taken to be $A,G_{20}$
in the last readout, by a change within their two-dimensional
span. Invert (6) and then the means and slopes to obtain both
$D_i,w_i$. This recovers the two complete C programs in (1)
and hence the two scalars $Z_i$.

All maps are rational after quotienting the two exchanges of the
fifth-product factors. Reversing the mark order just exchanges
the two C programs and leaves (7) fixed. The two sign tests
$K_i>0$ at the C level are precisely the tests that the two
chosen monic products have real factor differences. Thus the
construction is birational on the ordinary program data
with the exchanges understood, and gives degree-56 outputs on
a full-dimensional set. Indeed the 55 upper coordinates in
the resulting chart are the two labeled classes of factors
plus 18 old and divisor controls and one last scalar, namely
$$
       (8+16+12)+18+1=55.
$$
Dominance and the general finite projection to $N$ follow
from history 39. Projecting away the twelve last controls also
recovers the ordinary seven-product chart.

Over the reals we start with **two real scalar targets**.
If one uses only invariant coordinates on their unordered quotient,
one must also test that the two positions are real and distinct,
here $\kappa>0$. A conjugate nonreal pair of targets is not a
real ordered pair simply because its invariants are real.

In particular write $\mathcal I_{++}$ for ordinary real scalar
pairs on $\mathcal I$ with the two recovered signs positive.
If $K_{39}$ is the same-degree cone closure, for every
$N_0\in\Pi_{56}$
$$
  \operatorname{dist}(N_0,K_{39})=
     \inf_{\substack{(Z_1,Z_2)\in\mathcal I_{++},\ t,\lambda,b\in\mathbb R\\
                     \lambda\ne0}}
       \|N_0-\lambda N(t)(X+b)\| .                                \tag{8}
$$
The analogous equation with $Y(t)$ gives the full dominant
seven-product cone closure. The infima may approach exceptional
histories or infinite operands. They use ordinary data before
taking the closures. Equations (6)–(8) express the difference
between these budgets by retaining or forgetting twelve entries
of the same comparison. They do not assert that optimal choices
for the lower equation can enforce the upper one.

## 5. Independent scalar attainability misses the two real tests

Fix either signs of both $K_i$, including at least one negative.
There exists a nonempty relatively open part of the real ordinary
54-dimensional scalar-pair incidence having these signs for which
the following **four entire real curves** have the indicated
regular programs at every real $t$:
$$
 \begin{array}{c|l}
      \text{target}&\text{regular real families}\\ \hline
      \overline Z+t\dot Z &\text{A, B and C at 32}\\
      (A+tG)(H+E_0+t E_1)+W_0+t W_1&\text{A, B and C at 32}\\
      Y(t)&\text{the seven-product chart at 44}\\
      N(t)&\text{history 39 at 56}.
 \end{array}                                                       \tag{9}
$$
The first two curves agree at $t=\pm\tau/2$, where they give
the two scalar endpoints. Their difference is
$(t^2-\kappa)G E_1$. An open subset of the degree-56 targets
also occurs as $N(t)$ in this construction. By §3 the two scalar
endpoints do not even admit a real shared C prefix in closure.

Here are uniform choices proving (9). Start with
$$
 H=X^8+X^6+X^3,\quad L=X^4,\quad
 a_1=0,\quad a_2=1,\quad
 K_i\in\{1,-1\},\quad D_1=D_2=H+L ,
$$
and any fixed bounded choices of the other parameters. We use a
small full neighborhood of these values, without assuming any
genericity at the starting point. Here $\tau=2,\ h=1$
at the center. For the two lower curves the ordinary head triple
is the same for every $t$, that of $3[H]+2[L]$.
In fact $[P_i]=2[H]+2[L]$, the order-four perturbation in
$A+tG$ has missing next term, and the other factor has the
octic triple. The same argument applies to the affine line, or
just compare its common endpoint heads. At 44 and 56 the triples
are $4[H]+3[L]$ and $5[H]+4[L]$. Thus the ordinary third
drops on the three levels are $3v+2e,4v+3e,5v+4e$.
Initially they all vanish, and the ordinary fifth drops are
$3,4,5$, respectively.

First consider both tails uniformly on a small compact parameter
neighborhood with interior. The first nonconstant row in $t$
at each of the three degrees $n$ is $n-4$. Its linear
coefficient on the two lower curves is $1+(E_1)_4$, near
one. For $Y(t)$ and $N(t)$ the linear coefficients are
one. All other coefficients are at most affine except on the
second curve, where a quadratic term first appears at row 24
and this coefficient is exactly $(E_1)_4$.
Use the same axis bound $\delta_{\rm ax}=2^{-102}$ from
[ALL-LINES](ALL-LINES.md) at all three degrees. Shrink the starting neighborhood
to ensure
$$
 |(E_1)_4|<\delta_{\rm ax}/16,\qquad
 |[X^{n-4}]\text{target}|\ge |t|/2
$$
for sufficiently large $|t|$, uniformly. All ratios in
the axis test outside that row then tend uniformly to zero,
except possibly the second curve at row 24. Its limiting absolute
ratio is at most $4|(E_1)_4|<\delta_{\rm ax}/4$.
Consequently the axis tests apply throughout both tails for
some common finite threshold.

On the remaining compact interval all coefficients are uniformly
bounded. The three ordinary fifth drops stay bounded away from
zero. Shrink to a nonempty open set on which all three third
drops are nonzero and sufficiently small. This is possible since
their zero sets are three lines in the freely variable $v,e$.
[THIRD-DROP](THIRD-DROP.md) now gives all the remaining actual regular programs
uniformly on the compact interval. In both arguments any
regular inverse may be used for each target. Neither part uses
the formal wrong-sign programs to realize the real products.

Finally restrict this open set of real source points to the
simultaneous genericity conditions of §§1–4 and to a nonzero
upper differential at, for example, some free value of $t$.
The restrictions are possible by irreducibility and dominance,
because a nonzero real polynomial cannot vanish throughout
a nonempty real open set. In particular the wrong-sign image
in the joint scalar locus has a relatively open piece, and
the formal upper map on that piece times the free scalar has
an open set of degree-56 outputs, all also attainable through
other true regular programs. The same conclusion holds in
any of the four sign chambers, with the joint failure asserted
only when at least one sign is negative.

A consequence of this construction is that replacing the true
joint test on a chosen pair by independent scalar tests on
**all** the interpolated polynomials is insufficient. This
does not compare the minima over all possible presentations
of a free upper target, and it does not disprove an implication
between the full worst errors.

## 6. Supplementary checks

The script [double_c_transfer.py](double_c_transfer.py) uses one integral unlabelled pair,
with one negative and one positive mark coefficient. It evaluates
the two residue recoveries and all eighteen reversed assignments
by exact rational arithmetic. The two 31-column and joint
54-column rank tests use integer derivatives by degree-three
interpolation and reduction modulo 1009. The individual high
blocks in the 23 suffix columns have rank 14 and the low
tangent spaces of dimension nine intersect through degree
eight in precisely the expected five-space. The symbolic
arguments in §§1–5 do not depend on the example.
See [double-c-transfer-replay.txt](double-c-transfer-replay.txt).
