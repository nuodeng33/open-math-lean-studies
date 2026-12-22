# Two residue loci give the entire real five-product closure at (16,12)

Use the ordinary real polynomial model starting from $1,X$. For
centered monic $M,D$ of degrees 16 and 12, define $j_A(M,D)$
by approximating them with two readouts from the same program
of at most five products. Minimize the larger coefficient error.
The readouts have degree caps 16 and 12 respectively **before**
taking closure. They need not be monic or centered. No intermediate
caps are imposed. This is the joint cost relevant to the two
last equal-degree inputs of the six-product A chart.

Write $\operatorname{res}$ for coefficient $-1$ at infinity and
use the formal monic square root. Put
$$
   R=\operatorname{res}(M/D),\qquad
   B=\operatorname{res}\sqrt M,\qquad
   C=\operatorname{res}(D/\sqrt M).
$$
These are polynomials in the indicated monic coordinates.
Then
$$
 \boxed{\quad j_A(M,D)=0
       \iff R=0\quad\text{or}\quad (B,C)=(0,0).\quad}               \tag{1}
$$
On compact sets, with uniform positive constants,
$$
 j_A(M,D)\asymp \min\{|R|,\max(|B|,|C|)\}.                           \tag{2}
$$
In particular no lower bound on the distance between the two
loci is necessary. The first locus is the entire closure with
prescribed degrees $2,4,8,12,16$ and fifth product $12+4$.
The second is the entire closure with those same pivots and
fifth product $8+8$. A general real point of either locus
is exactly attainable. The first has a rational recipe, and
the second uses a real solve at a regular point.

The earlier [moment identities](../degree32/function-field-abc/DIRECT-MF-19/MOMENTS.md#2-半差的十二个极点与四阶压缩)
already give $R=0$ as a necessity for the first type.
We use the two elementary lower solves of
[J14 §2](../degree32/function-field-abc/J14/README.md).
The issue here is recovery from an arbitrary pair, without
either quartic supplied, and the other possible pivot orders.

## 1. Exhaustion, including higher-degree intermediate readouts

At a sufficiently close actual pair the degrees are exactly 16 and
12. Normalize each separately to monic. The first three products
give a space in $\Pi_8$. Modulo that space, the two remaining
products must be independent and span the classes of the pair.
Thus both products have degree at most 16, and the fourth product
has degree either 12 or 16. Indeed the old space has cap eight
and any new vector outside it in the final space has leading
degree 12 or 16. The maximum after three is at least six.
It is six or eight, since a seven would need both a four and a
three already present through two products. When eight is present
the earlier ordered pivots are $2,4,8$.

* With twelve first, sixteen comes from $12+4$ or $8+8$.
  In the former case subtract from $M$ a multiple of $D$ by
  a monic quartic, absorbing any readout on $D$ in its constant.
  The remainder has degree at most ten if the earlier maximum
  is six, since the earlier space times a quartic has cap ten. For maximum eight, the twelve is $8+4$. If the monic
  quartic's cubic coefficient is $b$, the next slots at
  8, 12 and 16 are $2b,3b,4b$. Translate to set $b=0$.
  The remainder may have degree 12 from an octic times the
  quartic. Kill row 12 by the constant of the quotient.
  Row 11 vanishes since that product and the twelve are
  centered. Both cases give $R=0$.

* With sixteen first the other direction is $8+4$ or a difference
  of two monic $8+8$ products. Any effective use of the sixteen
  in the next multiplication would exceed the cap. Together with
  the case of $8+8$ following twelve, all these possibilities
  give the following forms after centering the quartic. Write
  $E=\langle 1,X,X^2,X^4\rangle$ and $H$ for the centered monic
  octic. Then
  $$
       M=H^2+H A+U,\qquad D=H L_0+V_0,\qquad
       A,L_0\in E,\quad U,V_0\in E^2 .
  $$
  Here $L_0$ is monic quartic and
  $E^2=\Pi_6+\langle X^8\rangle$. This follows by expanding
  both products and also holds after adding a multiple of $D$
  to $M$. The expansion of $\sqrt M$ is $H+A/2$ plus a
  constant and terms of degree at most $-2$, since the next
  correction has numerator in $E^2$ over a centered octic.
  Thus $B=0$. Also $D-\sqrt M L_0$ has degree at most eight
  and misses row seven, so $C=0$.

The residues are translation invariant for every Laurent series of
finite top degree. Thus either condition holds on the normalized
readouts even if they were not centered. Passing to the limit proves
necessity. These equations will also give the lower bound in (2).

## 2. Constructing the first locus without a prescribed prefix

Assume $R=0$. Define
$$
    \phi=[M/D]_{>0}=X^4+aX^2+bX,\quad
    r=M-D(\phi+\mu),\quad\mu=[X^0]\, (M/D).
$$
Then $\deg r\le10$. Conversely arbitrary centered monic $D$,
$\phi,\mu$ and $r\in\Pi_{10}$ parametrize the entire locus.

Use the coefficients $s=D_{10},t=D_9,k=D_7$, and form
$$
\begin{aligned}
 J&=r_7-(s-a)r_9-(t-b)r_{10},&
 z&=2r_{10}r_9/J,\\
 u&=s-a+r_{10}/z,&v&=t-b+r_9/z,\\
 d&=s-u,&e&=t-v,\\
 w&=k-ue-vd,\quad L=X^4+dX^2+eX,&
 H&=X^8+uX^6+vX^5+wX^3 .
\end{aligned}                                                       \tag{3}
$$
Require $Jr_{10}r_9\ne0$ and
$$
     h_L=w-ue-vd+2de\ne0,\qquad h_\phi=w-ub-va+2ab\ne0.
$$
These conditions are dense and open in the displayed real
parametrization. For the last two, $k$ remains free and both
functions have coefficient one on $k$.

The first three products supply $U=E+\langle H\rangle$ by
[SEVEN-FLAG §2](SEVEN-FLAG.md). The three high entries of $D-HL$
at 10, 9 and 7 vanish, so $D-HL\in\Pi_6+\langle X^8\rangle$.
The map from $\langle X^4,X^2,X\rangle$ to this latter space
modulo $U$, given by multiplication by $L$, has determinant
$-h_L$ in rows $6,5,3$ after reducing row eight. Thus a fourth
product $(H+f)L$ and an old readout supply $D$.

For the fifth product the relations in (3) give precisely
$$
 r_{10}=z(u+a-s),\quad r_9=z(v+b-t),\quad
 r_7=z(w+ub+va-k)=u r_9+v r_{10}.                                  \tag{4}
$$
Consequently
$$
       M-(D+zH)\phi-(\mu-z)D \in \Pi_6+\langle X^8\rangle .
$$
The same three-row solve, now with $\phi$ and determinant $-h_\phi$,
produces a fifth product $(D+zH+g)\phi$ giving $M$ modulo
$V=U+\langle D\rangle$. This constructs the pair exactly on
the stated open set. Real density proves the first sufficiency
in (1), even at the vanishing denominators.

In the stated $12+4$ chart the recovered $V$ is forced at the
guarded pairs. Indeed any such product giving $M$ must use
$\phi$ up to a constant by the high rows. Its twelve can be
normalized to $D+zH+g$ where $H$ is the reduced octic and $g\in E$.
The equation for $D$ at row seven gives $w=k-ue-vd$.
The three entries (4) now force $J=2r_{10}r_9/z$ and then
all of (3). Thus even the particular octic readout used below
can be reconstructed from the two polynomials alone.

## 3. Constructing the second locus

Put $S=[\sqrt M]_+$, including its constant. By $B=C=0$,
$$
        M=S^2+P,\qquad D=SL+Q,\qquad P,Q\in\Pi_6,\quad
        L=[D/S]_+ .
$$
Indeed the negative part of the square root starts no higher
than $-2$, and $\operatorname{res}(D/S)=C$. Conversely these
formulas with any centered monic octic $S$ and centered monic
quartic $L$ and any $P,Q\in\Pi_6$ parametrize this entire locus.

Assume $\operatorname{res}(S/L)\ne0$, a dense open condition
by the free cubic of $S$. Obtain $U=E+\langle S\rangle$ and $D$
as before. We may ignore the constant of $L$ in the three-row solve.
Now seek the fifth product in the form
$$
      (S-\lambda L/2+Z)(S-\lambda L/2-Z),\qquad Z\in E .
$$
After adding $\lambda D$ the required condition reads
$$
      Z^2\equiv \lambda^2 L^2/4+\lambda Q-P\pmod U.
$$
Divide by $\lambda^2$. Vary $Z/\lambda$ near $L/2$ by the
three nonconstant entries of $E$. The differential of its square
modulo $U$ is multiplication by $L$, with nonzero determinant
$-\operatorname{res}(S/L)$. The real inverse function theorem
gives a solution for every sufficiently large $|\lambda|$.
Any leftover in $U$ is a free readout. This proves the second
sufficiency. In particular no real sign obstruction remains in
these two joint closures.

The loci are different even on the centered slice. For instance
$M=X^{16}+X^7,D=X^{12}$ has $R=0,B=1/2$. Conversely
$S=X^8+X^3,L=X^4,M=S^2,D=SL$ gives $B=C=0,R=1$.

## 4. Quantitative version and the scalar readout

On bounded sets, evaluation of the three polynomial residues is
Lipschitz on monic pairs, and normalizing sufficiently close
readouts is uniformly Lipschitz. This proves the lower bound in
(2) for small errors by §1. The other errors are covered by
boundedness. For the upper bound change $M_{11}$ by $-R$ to
reach the first locus. Alternatively change $M_7$ by $-2B$
and $D_7$ by $-C$ to reach the second. Indeed each input enters
at that drop for the first time, and $M_7$ does not enter $C$.
Taking distances to the two actual closures proves (2).

This yields a penalty for the closed dominant A chart in the
full coefficient metric. For **arbitrary** centered monic $M,D$
compute (3) using the remainder of $M/D$, ignoring its eleventh
row. Use only pairs passing the guards of §2. Set
$$
     Z=M^2-\kappa D^2+v,\quad \kappa>0,\quad
     v\in E+\langle H,D\rangle,\qquad
     \mathcal Bf=\lambda f(X+\tau),\quad\lambda\ne0 .
$$
With $K_A$ the closure including all affine translates and
nonzero scalings of the actual A outputs,
$$
 \operatorname{dist}(Y,K_A)=
 \inf\left(\|Y-\mathcal B Z\|
       +\|\mathcal B\|\,|R|\,(2\|M\|+|R|)\right),                  \tag{5}
$$
where the infimum allows all the stated choices.
In fact correcting $M$ to $M-RX^{11}$ affects none of (3),
and hence leaves the supplied space of $v$ unchanged.
By §2 one further product of the corrected mean plus and minus
$\sqrt\kappa D$ gives a true A output. The coefficient norm of
the correction before $\mathcal B$ is at most
$|R|(2\|M\|+|R|)$ since monomial multiplication is an isometry.

For the reverse bound take a general A program in
[POLAR-LIFT §1](POLAR-LIFT.md). Use its mean and the monic
normalization of its half-difference, generically of degree 12.
Their product formula is the one above, with the square of the
leading half-difference as $\kappa$. After normalization of the
output an extra readout on the first sixteen can always be absorbed
into the means of the two factors by changing their constants.
The first locus holds. The guards and degree of the difference
are nonzero rational conditions on the irreducible ordered chart,
since the construction of §2 gives examples with those guards.
By (4) the readout space is exactly the recovered one.
Thus the penalty vanishes on a dense subset of A outputs, proving
(5) by closure.

The second locus in (1) cannot be substituted into (5) while
keeping the first readout space. In the ordered extension the
$8+8$ chart with this twelve is not dominant at degree 32,
by [SYNTHESIS](SYNTHESIS.md). In the full scalar problem one
must take the minimum with the B and C charts and handle the
thin histories as in [SEVEN-COMPETITION §1](SEVEN-COMPETITION.md).
The simple scalar correction in (5) therefore concerns one
component of the joint game. It gives no estimate by $E_7$
on its own.

An [exact check](mean_pair.py) verifies the polynomial identities,
both low determinants and the two examples.
[Local replay](mean-pair-replay.txt).
