# A uniform bound on usable markings of one seven-product pencil

Use [MARKED-CURVE §1](MARKED-CURVE.md), with $h\ne0$ and no restrictions
on $u,v$. Positions belong to the real projective line. At a fixed
position regard exchanging the arms as the same marking. Keep the
full weak point fixed, including its readouts.

**Bound.** If the set of actual positions is finite, its cardinality
is at most seven. Whether or not it is finite, at most seven **unordered
markings** can participate in full-rank two-position inverses, even
when different markings use different partners. Consequently there
are at most 21 such pairs up to exchange of positions. The bound seven
also applies to the total number of unordered markings if this
number is finite.

Here full rank means the derivative of the square two-marked program
to the ordinary target coordinates in an ordered chart on its arms.
It requires that the fixed-weak-point marking equations have zero
tangent kernel at each constituent marking. Indeed a nonzero
vertical tangent, with the other mark and the weak point fixed,
lies in the program kernel. At distinct positions the two-marked
incidence is smooth. The two evaluations solve for $M,N$ in all
six coordinates independently, including when one position is
infinite. Passing from marked directions to the two final factors
is invertible interpolation modulo the prefix space and the
readouts are recovered by subtraction.

## 1. Binary forms

In coordinates $[s:t]$ put
$$
 (p,a,b,c,d,e)=q(sP+tW)-4s(sM+tN).
$$
These are binary quadratics, with $p(0,1)=1$. A square root
$(A,B,C,D')$ gives the six entries
$$
 (A^2,2AC,2AD',2BC-uB^2,2BD'-vB^2,2CD'-hB^2).
$$
Use the forms
$$
 D=\frac{ab-2pe}{2h},\qquad F_0=pc+uD,\qquad G_0=pd+vD .
$$
At every finite marking, working at $s=1$, direct multiplication gives
$$
             D=(AB)^2,\qquad F_0=aAB,\qquad G_0=bAB .
$$
No division by $p,a,b$ was used. The three tests
$$
 R_a=F_0^2-a^2D,\qquad R_b=G_0^2-b^2D,\qquad C_6=aG_0-bF_0
$$
vanish there. They have homogeneous degrees eight, eight and six.

All three tests already vanish at infinity. If infinity is an actual
position, they vanish there to order at least **two**. Indeed its
equation is $N=\mu(B_*,W)$. In the chart $x=s/t$ this gives
$$
 q(-W+x(2B_*-P))=q(W+xP)-4xN+O(x^2).
$$
The three identities therefore hold modulo $x^2$. The automatic root
at infinity spends one degree in every case. A marked infinity spends
one further degree.

At a finite position with $p>0$ choose $A=\sqrt p$. Then $C,D',B^2$
are determined. More than one unordered marking requires $C=D'=0$,
hence $a=b=F_0=G_0=0$. If $p=0$, the same four entries vanish
at every actual mark. In both situations all three tests vanish to
order at least two at this position.

At $p=0$ a marking with $B=0$ has deficient square derivative.
The bottom three entries have at most two independent variations
in $B,C,D'$ and the $A$ column adds at most one. Also, varying
$C,D'$ with $2CD'=e$ gives infinitely many unordered markings.
For $B\ne0$ choose $B>0$ by exchange. Put $\xi=B^2$. Then
$$
 2BC=c+u\xi,\qquad 2BD'=d+v\xi,\qquad
 (uv-2h)\xi^2+(ud+vc-2e)\xi+cd=0 .
$$
A positive root fixes the two remaining variables. If the polynomial
is identically zero, there are infinitely many markings and every
positive root has a nonzero vertical tangent along this family.
Otherwise there are at most two choices. The formula includes
$uv=2h$. At infinity the equation is linear in $B_*$. It gives
at most one marking unless its nonempty solution set has positive
dimension, in which case every solution has a vertical tangent.

If any homogeneous test is nonzero, its roots with multiplicity
prove the bound. The count is at most five if $C_6\not\equiv0$.
This uses multiplicity two at each position with two usable
markings. It does not count the automatic root at infinity as an
actual position.

## 2. The identity cases

Suppose first that $(a,b)$ is not identically zero and all three
tests vanish identically. A nonzero one of $a,b$ gives a rational
function $L=F_0/a$ or $G_0/b$. Then $L^2=D$. A reduced denominator
would have its square dividing the numerator squared, so $L$ is a
real homogeneous quadratic, allowing the zero form. Also
$F_0=aL,G_0=bL$. On every open interval $p>0$ with $s=1$ the solution
$$
       A=\sqrt p,\quad B=L/A,\quad C=a/(2A),\quad D'=b/(2A)
$$
has the required square. Such intervals exist near infinity.
Thus there are infinitely many positions. Every finite marking
with $(a,b)\ne(0,0)$ is this solution up to exchange, so it has
a nonzero vertical tangent.

At infinity when $(a,b)(0,1)\ne(0,0)$ use the negative square
root in the $x=s/t$ chart. The resulting analytic solution $Z(x)$
starts at $-W$ by uniqueness with this sign. Then
$$
            B_*(x)=\frac{Z(x)+W+xP}{2x}
$$
extends analytically through zero and solves MARKED-CURVE (3).
Multiplication by $W$ is injective here. Indeed the derivative of
the square at $A\ne0$ first detects $A,C,D'$ and its $B$ column
vanishes only if $B=C=D'=0$. Thus this continuation is the unique
infinite marking and again gives a vertical tangent. The only
possible usable positions are common zeros of $a,b$, at most two,
each with at most two usable markings.

Finally if $a=b=0$ identically, the three identities force
$F_0=G_0=0$ and
$$
                     c=ue/h,\qquad d=ve/h .
$$
At $p>0$ one needs $C=D'=0,\ B^2=-e/h$. If $B\ne0$ this gives
a real analytic family. If $B=0$ the square derivative is deficient.
At infinity $W=(1,W_B,0,0)$. For $W_B\ne0$ the analytic family
extends as above, with the square-root sign for $B$ chosen to begin
at $-W_B$. For $W_B=0$ multiplication by $W$ has a kernel. Thus
only the at most two finite roots of $p$ can be usable, with at
most two usable markings each. If the position set is finite,
$e$ is not identically zero and every other actual position must
be a root of $e$, including any marked infinity. Hence there are
at most four positions. At $p>0,e=0$ the unordered marking is unique,
so a finite set of all markings has size at most six in this case.

## 3. Equality with seven distinct positions

Assume exactly seven actual positions in a finite set, or seven
distinct usable positions. Then $C_6=0$ identically and at least
one of $R_a,R_b$ is nonzero. Write $a=g a_0,b=g b_0$ with a
homogeneous greatest common divisor $g$ of degree $m$ and coprime
$a_0,b_0$. This includes the case of one zero polynomial. Then
$$
          F_0=a_0 T_0,\qquad G_0=b_0 T_0,\qquad S=T_0^2-g^2D
$$
with $T_0$ homogeneous of degree $2+m$. At any projective position
at least one of $a_0,b_0$ is nonzero, even over the complex numbers.
Since $R_a=a_0^2 S,R_b=b_0^2 S$, the same root-order argument gives
at most $3+2m$ positions. Thus $m=2$ and $a_0,b_0$ are constants.

Every counted finite position is a simple zero of $S$, and infinity
has order exactly one if unused or two if used. There are no other
roots or multiplicities over the complex numbers. At a finite
actual position $p=0$ or $g=0$ would give at least a double zero.
Also $g(0,1)\ne0$. Indeed if it vanished then $T_0(0,1)=0$ and
the order would already be at least two. At a marked infinity the
square identity modulo $x^2$ gives $T_0=g AB+O(x^2)$ and
$D=(AB)^2+O(x^2)$, with $A,B$ taken from the linear path of §1.
Hence the order would be at least three if $g(0,1)=0$.

If $p$ divides $D$ then $p$ also divides $T_0$ and $S$, impossible
since every root of $p$ is finite and none can be used. In
particular $a_0 b_0\ne0$. The identity
$$
       p(a_0d-b_0c)+(a_0 v-b_0u)D=0
$$
therefore implies $a_0 v=b_0 u$ and $a_0d=b_0c$. Write
$(u,v)=u_0(a_0,b_0)$ and $(c,d)=c_0(a_0,b_0)$. Then
$$
   T_0=pc_0+u_0D,\qquad
   S\equiv \frac{a_0 b_0(uv-2h)}{4h^2}\,g^4\pmod p .
$$
Thus $uv\ne2h$ and $g,p$ have no common complex root. In particular
each of the seven distinct positions has one unordered marking,
with $p>0$ and $g\ne0$ at the finite ones. These necessary conditions
alone do not assert full rank for any pair.

## 4. The normal used to test the 21 pairs

Write $\Delta=va-ub$ and $\mathcal N=vc-ud$.
At a finite solution with $p>0$ and $au\ne0$, set
$z=F_0/(pa)$. On a neighborhood of this solution the marked
incidence has an analytic description by the two equations
$$
                    R_a=0,\qquad \mathcal N-z\Delta=0 .
$$
Indeed $R_a=0$ gives $D=p^2z^2$ and thus
$c=az-upz^2$ and $e=ab/(2p)-hpz^2$. The second left side is
then $-u(d-bz+vpz^2)$. The inverse reconstruction up to exchange
is $\sqrt p\,(1,z,a/(2p),b/(2p))$. All pivots are nonzero.
One can differentiate these equations directly, since the indicated
eliminations use invertible changes on the chosen open set.
Explicitly the transformation from $(c,d,e)$ to
$(z,d,D)$ at fixed $p,a,b$ has determinant $-p/(ah)$.
In these coordinates the equations, after invertible row operations,
are $D-p^2z^2=0$ and $d-bz+vpz^2=0$.

At the proposed pencil $u=v=2,h=3/2$, the entries are
$(p,2A_0,2A_0,2C_0,2C_0,3E_0/2)$, where
$$
 p=\lambda^2+4(\lambda+1)/5,\quad A_0=\lambda^2+2\lambda,
 \quad C_0=-55p/36,\qquad E_0=-73p/36 .
$$
Here $D=4A_0^2/3-pE_0$,
$z=(pC_0+D)/(pA_0)$, and
$$
 R_a=4\big((pC_0+D)^2-A_0^2D\big)
           =(p^2-A_0^2)(9p^2-16A_0^2)/9 .
$$
The seven simple finite roots are
$-2/7,-2/5,-1,-6/5,-6,2/3,2/5$. All have $p>0$ and
$A_0\ne0$. Infinity is only a simple root of the homogeneous
test. At the given pencil both $\mathcal N$ and $\Delta$ vanish
identically in $\lambda$. The implicit function theorem first
eliminates the position by $R_a$. The remaining equation in weak
coordinates therefore has differential
$$
                           d\mathcal N-z\,d\Delta .
$$
The derivative here keeps $\lambda$ fixed, and it must include
all variations of $u,v$ in the weak coordinates. The terms involving
the motion of $\lambda$ vanish, and the coefficient of $dz$ is zero.

For two distinct roots use these eliminations separately. In
the 45 weak variables, stack the 43 rows of the ordinary coefficient
map and the two displayed rows. Nonsingularity of this matrix is
equivalent to invertibility of the target differential on the
43-dimensional two-marked incidence. Indeed each mark is recovered
uniquely from its weak point on its local side of the equations.
Conversely a weak variation in the two normal kernels lifts by
the explicit analytic reconstruction and implicit position solve.
The two normal equations are independent already on weak space,
because changing $M,N$ allows separate changes in both right sides.

The conversion to actual programs uses the two products with
operands $T+(P+\lambda W\pm Z)/2$. Subtract the available $V$
readouts for both positions and interpolate linearly to recover
$F,G$. Their product and the prescribed last readout produce the
ordinary target. The prefix is available analytically at $h\ne0$.
For example, if $a_H,b_H,c_H$ denote the octic entries of degrees
six, five and three, use the two quartics
$$
    X^4+(a_H/2\pm1)X^2+(b_H/2\pm(a_Hb_H/4-c_H/2))X .
$$
Their product agrees through the three indicated entries, and its
other discrepancies are in $E$. The product by $L$ gives $T$.
This gives the first four products, including $X^2,X^4$. Thus full
rank in the incidence supplies a full-rank family of actual programs
even if extra gauge parameters are permitted in the latter.

The test remains valid for sufficiently small independent affine
increments of $C_0,E_0$, with $p,A_0$ unchanged and the two equal
entries kept equal. The leading homogeneous data at infinity remain
fixed. The seven roots persist and the 21 nonzero minors at the base
persist by continuity. This argument uses the integer rank checks of
the example only for nonvanishing at the base.

## 5. The simultaneous locus has codimension five in weak coordinates

Assume $h\ne0$ and seven **distinct** actual positions with finite
position set, or seven distinct usable positions. Section 3 applies.
All seven marked incidences are smooth hypersurfaces in the weak
space near this point. Their normals have rank **five**, already
for any six of the seven. The common locus is smooth of dimension
40 in the 45 weak coordinates. When the ordinary target derivative
together with two of these normals is invertible, the image of this
locus, locally at this weak point, is a smooth embedded submanifold
of codimension three in the 43 centered monic target coordinates.
This concerns the local branch. A different weak point on the same
target may have different behavior.

To include $u=v=0$, use the second equation $C_6=0$ in place of the
one in §4. On $R_a=0$ it equals
$pa(d-bz+vpz^2)=0$. Since $p>0$ and $a\ne0$, this again gives
an analytic equivalence to the marking equations, by the same
reconstruction. Set
$$
                    R^\circ=R_a/s,\qquad C^\circ=C_6/s .
$$
These are homogeneous polynomials of degrees seven and five with
coefficients varying analytically on the weak space. Both divisions
are exact for all weak data since the test at infinity is automatic.

At every finite mark $R^\circ$ has a simple zero by §3. If one
mark is infinite, $R^\circ$ has a simple zero there as well.
Near infinity use $x=s/t$ and the negative square root in the
reconstruction of $Z$. At $x=0$ this gives $Z=-W$ for all nearby
weak data since $a(0,1)\ne0$. Thus $B_*(x)=(Z+W+xP)/(2x)$ is
analytic in all variables. To see that the divided equations give the
exact infinite chart, let $r=(p,a,b,c,d,e)$ and compute
$$
             q(Z)-r=4x\{N+xM-\mu(B_*(x),W+x(P-B_*(x)))\}.
$$
The first three components on the left vanish identically. In
the other components the zero equations are generated by
$D-p^2z^2$ and $d-bz+vpz^2$, with an invertible two-row choice.
Indeed the sixth component is $h(D-p^2z^2)/p$, and the fifth is
the negative of the second generator. The fourth is
$u(D-p^2z^2)/p$. The two generators differ from $R_a,C_6$ by
an invertible triangular operation. Dividing through by $x$ proves
the assertion even at zero. At zero the root is unique because
multiplication by $W$ is injective. This also verifies the
infinitesimal equivalence in the reciprocal chart.

Eliminate each simple root of $R^\circ$ by the implicit function
theorem. At the central weak point $C^\circ$ vanishes identically,
so the resulting normals are exactly evaluations of $d C^\circ$
at the seven positions, up to nonzero scalar factors. Evaluation
at any six distinct projective points is injective on binary
quintics. It remains to compute the coefficient rank.

At the point of §3, with its constants $a_0,b_0$ held fixed, write
$$
 B_1=a_0\,db-b_0\,da,\qquad D_1=a_0\,dd-b_0\,dc,\qquad
 V_1=a_0\,dv-b_0\,du .
$$
Here $B_1,D_1$ are binary quadratics of variations, and $V_1$ is
a scalar. Differentiating $C_6=p(ad-bc)+(av-bu)D$ gives
$$
                d C_6=p g D_1-T_0 B_1+D g V_1 .                 \tag{5}
$$
The three variations on the right span a six-dimensional space.
Indeed the pure $t^2$ coefficients satisfy
$$
             D_1(0,1)=W_B B_1(0,1)-W_B^2 V_1 .
$$
The other four coefficients are free by the independent entries
of $M,N$. The scalar $V_1$ and the leading coefficient of $B_1$
are independent by varying the prefix and $W$ respectively.
In particular each individual normal is nonzero, since varying
$D_1$ alone by $s$ times a linear form gives $pg$ times that
linear form in $dC^\circ$, and $pg$ is nonzero at every mark.

If $u_0\ne0$, then $T_0$ is coprime to $pg$. At roots of $p$
this follows from $T_0=u_0D$ there and §3. A root of $g$ shared
with $T_0$ would give a multiple root of $S$ away from infinity.
Now (5) vanishes precisely if
$$
          pg(D_1-c_0V_1/u_0)=T_0(B_1-gV_1/u_0).
$$
The quadratic on the right must be divisible by $pg$ of degree
four, so both parenthesized terms are zero. This leaves at most
one dimension. If $u_0=0$, reduction of (5) modulo $p$ first
forces $V_1=0$. Then $gD_1=c_0B_1$. Again $g,c_0$ are coprime
since a common root would give a multiple root of $S$. Thus
$(D_1,B_1)$ is a constant multiple of $(c_0,g)$. In either case
the kernel is exactly one-dimensional, because the variation
$(B_1,D_1,V_1)=(g,c_0,u_0)$ satisfies the leading relation and
(5). This gives rank five.

Finally put $\kappa=b(0,1)/a(0,1)$. The equations
$$
                 b=\kappa a,\quad d=\kappa c,\quad v=\kappa u
$$
cut out a smooth locus of codimension five. The leading relation
of the first equation holds by definition and that of the second
follows from the last scalar equation and $q(W)$. The remaining
four coefficient constraints have independent $M,N$ pivots.
On this locus $C^\circ$ vanishes identically and all seven real
simple roots of $R^\circ$ continue, with positive $p$ and nonzero
$a$. Thus this locus lies in each of the seven local incidence
hypersurfaces. The intersection of any five with independent
normals is already smooth of the same dimension, so their germs
agree. The inverse function theorem for a full-rank pair now
identifies its intersection with an ordinary target neighborhood,
transporting the codimension-three common locus as claimed.
