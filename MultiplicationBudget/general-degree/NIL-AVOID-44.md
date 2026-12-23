# Which positions can decide the general nilpotent target?

Let $U^4=0$ and fix a real target
$$
                t^{11}+U^3 W(t),\qquad
                   W=4t^9+\sum_{i=0}^8w_i t^i
$$
modulo $1,t,U,U^2$. Work in the seven-product chart of
[NIL-MARKED-44](NIL-MARKED-44.md). Thus we include the reciprocal
position and actual arms with coincident leading coefficients.
The fourth-product guard is nonzero and the two positions are
distinct. Regularity means full rank on the 39 active rows.

**Theorem.** For general real $W$ all regular solutions in this chart
lie in the following open part.

* The pure quintic $G$ has $2b-3a^2\ne0$. Both the lower eleven-row
  and upper twelve-row solves of [QUARTIC-MARKS-44](QUARTIC-MARKS-44.md)
  are invertible and $k\ne0$. In particular the potential reduction
  in [NIL-POTENTIAL-44](NIL-POTENTIAL-44.md) is applicable.
* Both positions are finite, with strictly positive split discriminant.
  The lower polynomial $p$ of [NIL-SECANT-44](NIL-SECANT-44.md) has
  degree five, is square-free, and is coprime to the linear pivot
  $q_1$ and to the discriminant $D$. Its two selected roots are
  exactly the common complex roots of $p$ and the final polynomial
  $n$. All five linear columns in [NIL-FIVE-44](NIL-FIVE-44.md)
  are independent.

More precisely, for **each fixed** proper algebraic exception in
the space of pure shapes, there is a proper algebraic subset of
the nine $W$ coordinates outside which every regular solution
avoids that exception. The exception in $W$ can depend on the
specified set of shapes. The analogous statement holds for the
shape together with its affine line $P=Au+C$.

Consequently for general $W$ the real existence question is equivalent
to the single sign-change test of §6 on a curve given by four
equations in five variables. Its sign uses four matrices of size
four. This removes the possibility that a regular solution of a
general target was lost on a singular upper or lower solve. We have
not proved that the sign change always occurs.

All exceptions in the target below are contained in proper algebraic
sets. We use that a semialgebraic image of dimension at most eight
in nine variables has Zariski closure of dimension at most eight.

## 1. Lower data as two derivatives

Write
$$
 G=t^5+at^4+bt^3+ct^2+dt+e,\quad
 t^{11}=FG+R_4t^4+rt^3+st^2+lt+\mu,
$$
with $X=(a,b,c,d,e)$. Define the four-component polynomial
$$
 \Gamma=(R_4,r,2S,8L),\qquad
 S=s+ar/2,\quad L=l+br/2-3a^2r/8-3aS/2 .
$$
The equation $R_4=0$ cuts out an irreducible fourfold. Indeed
$R_4$ is affine in $e$ with coefficient $2b-3a^2$, which is
irreducible and does not divide the constant term, as that term
is $2cd$ at $a=b=0$.

Let $v,w$ be the five coefficients of the first and second
$U$-layers of $\mathcal G$. For the lower data of any solution
one must have
$$
 R_4=0,\qquad Mv=0,\qquad Mw+\tfrac12\,d^2\Gamma_X(v,v)=0,
                   \qquad M=d\Gamma_X .                           \tag{1}
$$
Indeed division in the nilpotent algebra through $U^2$ is pure
division at $X+Uv+U^2w$ to that order. In the moving basis the
three coefficients $r,S,L$ of the readout are unchanged through
order two. Conversely the prefix and the first two layers of
$\mathcal F$ are determined by these data, leaving only one shared
constant $\ell$ of the twelve. No division by $k$ enters (1).

Here is a dimension bound with no smoothness assumption on the
fibers of $\Gamma$. The exact tests in §7 give the following over
the complex numbers.

1. On $R_4=0$ off $X=0$ the rank of $M$ is at least three.
2. On $R_4=0$ the locus of rank at most three has dimension at most
   two.
3. On the rank-three locus in this fourfold, the set where
   $d^2\Gamma_X(v,v)$ lies in $\operatorname{im}M$ for **every**
   $v\in\ker M$ has dimension at most one.

At rank four the choices of $v,w$ contribute one dimension each.
At rank three the kernel has dimension two. Outside case 3,
the second-order condition on $v$ is one nonzero homogeneous
quadratic on this kernel, leaving at most one dimension for $v$
and two for $w$. In case 3 both have at most two dimensions.
Thus the lower data over rank three have dimension at most
$\max(2+1+2,1+2+2)=5$. Over any proper algebraic exception in
the fourfold the rank-four data also have dimension at most five.

At $X=0$ the first equation in (1) has zero derivative.
The common equations of NIL-MARKED-44 cannot have full rank.
This shape therefore has no regular solution.

## 2. Why only one parameter per lower mark matters

We prove that at fixed lower data of a regular solution, the real
choices for a single mark, before matching the cubic layer, have
dimension at most one. This includes the cases of a singular lower
solve. For the proof denote the actual two lower layers by $F_i,G_i$,
$i=1,2$, without dividing by $k$. Put
$$
 h=-1/3,\quad (\xi_1,\xi_2)=(k,n),\qquad (\eta_1,\eta_2)=(j,m),
$$
so that the unreduced old twelve has layers
$h\xi_i t^2+\eta_i t$ and the old octic has layers $\xi_i t$.
In this section $j,m$ name the actual two coefficients, not the
normalized entries of QUARTIC-MARKS-44. Put
$$
 B=2a^2-b+au-P,\quad D=u^2-4P,\quad
 J=(uB-yD)/2,\quad K=(B^2-y^2D)/4 .
$$
Write $M_i=F_i+(a+u)G_i$ in this paragraph only,
$M_0=F+(a+u)G$ and
$\phi_3=[t^3]M_0-J,\ \phi_2=[t^2]M_0-K$.
The coefficients left after stripping the known contributions are
$$
\begin{aligned}
 A_i&=[t^3]M_i-h\xi_i B-\eta_i u-2\xi_i P
                       -[i=2]hk(2j+uk),\\
 B_i&=[t^2]M_i-\eta_i B-\xi_i J-h\xi_i\phi_3
                       -[i=2]\,(hk A_1+j^2+juk+k^2P),\\
 C_i&=[t]M_i-\eta_i\phi_3-\xi_i\phi_2
                       -[i=2]\,(j A_1+k B_1).
\end{aligned}
$$
Here $[i=2]$ is zero or one. For distinct leading arms $D>0$,
matching reduces to
$$
              f_i=C_i-(B-yu)A_i/2-y B_i=0,\qquad i=1,2.              \tag{2}
$$
The other arm entries and the readouts are determined. These
formulas follow by expanding the product in (1) of
[QUARTIC-DIRECTIONS-44](QUARTIC-DIRECTIONS-44.md). The two
recovered low inputs in each layer are $A_i$ and
$(u A_i-2 B_i)/D$.

We may assume $v\ne0$. If $v=0$, both first layers and $k,j$ vanish.
In a strict mark the two first-layer arm entries vanish by (2).
This is also true at infinity by the invertible reciprocal correction
matrix. At a finite position with equal leading arms, distinct pure
$t$ coefficients still force both first entries zero, by the
degree-one row after their sum vanishes. If the two pure arms are
identical, there is a tangent kernel. Scale the half-difference of
the $U$ components and inversely scale that of the $U^2$ components,
absorbing the change at $U^2$ by a readout. If both differences
are zero one may vary one of them to first order. Otherwise,
when all first coordinates vanish, only nine source columns can
contribute to the ten first-layer rows. Both alternatives preclude
regularity.

### At least one of $k,n$ is nonzero

If $k\ne0$ use the normalized layers of QUARTIC-MARKS-44 by
dividing the first layer by $k$ and subtracting its contribution
$n$ times from the second before dividing by $k^2$.
The equations become its $f,q$ in $u,P,y$, with $P$ still free.
The quadratic $f$ in $y$ has leading coefficient $-11D/12$.
Its linear coefficient has degree at most one in $P$, and its
constant coefficient has leading term $-11P^2/12$ as a polynomial
in $P$. The discriminant therefore has degree three in $P$.
It cannot be a square in $\mathbb C(u,P)$, so $f$ is irreducible
over that field. The second polynomial is linear in $y$ with
coefficient
$$
     (-1/3-2j')u^2+(j'+40/9)P+\text{an affine term in }u ,
$$
where $j'$ is the normalized second coefficient. This uses
$[t^3]G_2^{\rm norm}=1/3-2j'$. The two displayed coefficients
cannot vanish together. Hence there is no common factor over
$\mathbb C(u,P)$. On $D\ne0$ the quadratic has unit leading
coefficient, so any common locus has dimension at most one.

If $k=0,\ n\ne0$, the same odd-degree discriminant test applies
to $f_2$, with the two leading terms multiplied by $n$. Here $f_1$
has degree at most one in $y$. Its nonvanishing for $v\ne0$
is included in the next calculation.

## 3. Vanishing first head, including $k=n=0$

Assume $k=0$. The high first rows give
$[t^4]F_1=2j$, $[t^3]G_1=-2j$. If $j\ne0$, the polynomial $f_1$
is linear in $P$, with coefficient $jy-2ju+\text{constant}$.
Its part independent of $P$ is $-2ju^2y$ plus terms of total
degree at most two in $u,y$. Thus substituting the zero of that
linear coefficient leaves a nonzero cubic in $u$. The primitive
linear polynomial in $P$ is irreducible.

If $j=0$, put $H=[t^3]F_1=-[t^2]G_1$. Then
$$
             f_1=H P/2+(\tfrac32 H u+c_1)y+c_2 u+c_3
$$
for real constants $c_i$. For $H\ne0$ this is irreducible.
For $H=0$ it is
$[t]G_1(u+y)+c_3$, and when also $[t]G_1=0$ its constant
is $-G_1(0)\ne0$ by the high first rows and $v\ne0$.
This proves the nonvanishing used above.

Now take $k=n=0$. The product equations on the two low layers are
$$
 GF_1+FG_1+rjt=0\bmod\mathbb R,\qquad
 GF_2+FG_2+F_1G_1+rmt=0\bmod\mathbb R .                            \tag{3}
$$

* For $j\ne0$, subtract $m/j$ times layer one from layer two,
  denoting the new polynomials again by $F_2,G_2$.
  The remaining $f_2$ has total degree at most two, so cannot be
  divisible by $f_1$ unless identically zero. If zero its $P$
  coefficient forces $[t^3]F_2=-[t^2]G_2=0$, and its $y$
  coefficient forces $[t^2]F_2=j^2$. Then degree seven of (3)
  gives $[t]G_2=3j^2$. The coefficient of $u$ in the remaining
  $C_2$ is $6j^2\ne0$, a contradiction.
* For $j=0,\ m\ne0$, the second equation of (2) is irreducible
  of total degree three by the calculation for $j\ne0$ applied
  to that layer. The extra $F_1 G_1$ in (3) has degree at most
  five, and leaves the high rows used there unchanged. The first
  polynomial has lower degree.
* For $j=m=0$, both equations have the displayed form involving
  $H$. If $H=0$ and $[t]G_1\ne0$, their having a common factor
  first forces the analogous second coefficient $[t^3]F_2$
  to vanish by comparing $P$. Thus in either remaining case
  a common factor would imply proportionality. Subtract the
  corresponding multiple of the first layer. The new second
  equation vanishes identically.

In the last situation, comparing $P,y,u$ and the constant shows
$[t^i]F_2=0$ for $i\ge1$ and $[t^i]G_2=0$ for $i\ge1$.
The degree-six row of (3) gives $G_2(0)=0$ and the degree-five
row gives $F_2(0)=H^2$. If $H=0$ then $F_1G_1$ would be
constant, impossible since $[t]G_1\ne0$.

For $H\ne0$ put $V=F_1/H,\ T=-G_1/H$, a monic cubic and
a monic quadratic. We have
$$
                G=VT+D_0,\qquad FT-GV=\text{constant}.
$$
If $D_0=0$ then $F=V^2$ and $FG=V^3T$. Unless $FG=t^{11}$,
this is impossible. The gcd of $FG$ with its derivative divides
$11FG-t(FG)'$, a nonzero polynomial of degree at most three,
whereas $V^2$ divides that gcd. The pure power case has $X=0$.
For $D_0\ne0$ division by $T$ gives
$$
                 V=(t+h_0)T+c_0,\qquad F=V^2+D_0(t+h_0).
$$
The coefficients of degrees ten through seven in $FG$ come
entirely from $V^3T$. Successive comparison gives
$$
 T=t^2-3h_0t/4+21h_0^2/32,\qquad c_0=-77h_0^3/96,\qquad
                         77h_0^4/512=0 .
$$
Then $FG=(t^6+D_0t)(t^5+D_0)$ has nonzero degree-six entry,
a contradiction. This finishes the one-dimensional bound on (2)
for every remaining case.

## 4. Special positions and shape avoidance

At a finite position with coincident leading coefficients,
$P=u^2/4,\ J=uB/2$. The two lower rows of degree two require
$uA_i-2B_i=0$. These identities use just the **sum** of the
low arm coefficients at equal leading coefficients. They are valid
even when the two $t$ coefficients differ. For instance one may
write the two arm differences directly, replacing $D y$ by
the leading difference times the $t$ difference.

For $k\ne0$ the first required polynomial has leading term
$-11 k u^3/12$. For $k=0,\ j\ne0$ its leading term is
$-7j u^2/2$. For $k=j=0,\ H\ne0$ its leading term is $3Hu$.
If $k=j=H=0$ and $[t]G_1\ne0$ the polynomial is a nonzero
constant. The only remaining possibility here would be
$G_1$ a nonzero constant. Equation (3) on the first layer then
forces $F=(t-2a)G+c_0$. Comparing degrees ten through six
of $FG$ gives
$$
 G=t^5+at^4+\tfrac32a^2t^3+\tfrac52a^3t^2+
                \tfrac{35}8a^4t+\tfrac{63}8a^5 .
$$
Degree five gives $c_0=231a^6/8$, and degree four gives
$33a^7/8=0$, again excluded. Thus $u$ has only finitely many
choices. The $t$ difference must be nonzero for regularity
by the equal-arm argument in §2. Once it is chosen, the two
degree-one rows determine the remaining arm differences.
The dimension is at most one.

For a mark at infinity use the reciprocal coordinates of
NIL-SECANT-44 with the actual low $U,U^2$ coefficients.
When $k\ne0$, its first scaled row has a nonzero cubic term in
$Y$ and is affine in $z$, with $Y,z$ as in that paper.
For $k=0$ its coefficient in $z$ is $-2j$, and at $j=0$
the row is $[t]G_1+Y H$. The last exceptional constant case
has just been excluded. These formulas also follow from (2)
by putting $1/u=v_0$, $P=(a-Y)/v_0$, $y=Y+v_0 z$ and
setting $v_0=0$ after multiplication by $v_0$. The reciprocal
low correction matrix is invertible. Thus the infinity choices
also contribute at most one dimension.

We have proved the promised dimension bound. Over a specified
proper algebraic subset of pure shapes, the lower data of (1)
have dimension at most five. Each lower position adds at most
one, and $\ell$ adds one. Given these choices the raw products
and all their readouts are fixed, hence so is $W$. This gives at
most eight dimensions. The zero kernel and equal-arm exclusions
above were made only at nonregular programs. This proves the
shape assertion of the theorem.

## 5. Avoiding bad lines

We can now require the open shape hypotheses in NIL-SECANT-44.
They cut out a nonempty open set by the explicit nonvanishing
checks there. The lower solve and $v\ne0$ force $k\ne0$.
At infinity the cubic branch test now gives only finitely many
lower marks for each shape. Replacing one dimension by zero in
the preceding count excludes any regular pair involving infinity
on general targets.

The equal-leading case is absent for general shapes. In normalized
coordinates the polynomials $u c_0-2c_1$ and $u d_0-2d_1$ of
QUARTIC-MARKS-44 at $P=u^2/4$ have degrees at most three and two.
At the shape of NIL-FIVE-44 their degrees are three and two and
their gcd is one, as checked in §7. This also handles genuine
products which could not have been written in the strict chart.

For a regular pair we may therefore interpolate $P=Au+C$ from
the two positions. **For a general shape no affine line makes
$p$ identically zero.** Indeed its second lower row has coefficient
on $y$ with leading term $(-1/3-2j')u^2$, nonzero on this shape
open set. If $p$ vanished identically then on both tails of $u$
the linear solve gives $y=a-A+O(1/u)$, satisfying both lower
rows. In the reciprocal coordinates $Y=a-P/u$ and
$z=u(y-Y)$, this lies on one of the implicit cubic branches.
The affine line then has to agree with that branch to first
order at infinity. Hence it is exactly its tangent line. On
all three branches of the specialized shape in NIL-SECANT-44
the resulting $p$ is nonzero, by the displayed finite cubics.
These coefficients depend only on the pure shape and the
cubic root. Taking a norm of the nonzero cubic leading term
there proves the generic assertion on every branch, including
nonreal branches.

Thus for each fixed shape and line there are only finitely many
finite strict lower marks. First choose a root of $p$, then a root
of the quadratic in $y$ with nonzero leading coefficient.
The shape and line supply six parameters, and $k,n,\ell$ supply
three more. Accordingly any prescribed proper algebraic exception
on the shape and line leaves at most eight dimensions. The example
in NIL-FIVE-44 permits simultaneously requiring degree five,
simple roots, coprimality with $q_1,D$, and the nonsingular five-row
linear map there. This proves the line assertion.

There cannot be a third common root of $p,n$ for a general target
with a regular pair. On the open set just obtained, each shared
root is exactly one linear equation in the five variables of
NIL-FIVE-44, namely the two constant interpolant entries together
with $\alpha,\lambda,\ell$. Three distinct roots therefore impose
three independent rows. For nonreal roots apply the same argument
over the complex numbers and take the algebraic closure of the
image. Its dimension is at most $6+5-3=8$.

## 6. The real sign test

Fix $W$. In the four shape variables apply the two lower solves and
the upper solve, or equivalently NIL-POTENTIAL-44. Recover $A,C$
from the two entries of the $[t^2]$ row of QUARTIC-MARKS-44.
Call the two remaining $[t]$ discrepancies $H_1,H_2$. Form $p,n$
by (9) of NIL-SECANT-44. In this section $n$ denotes the final
polynomial, not the prefix coefficient. Retain only the stated
open part, including all guards and the nonvanishing hypotheses
used above. With one additional real coordinate $u$ form
$$
 \mathcal C_W=\{(a,b,c,d,u):H_1=H_2=p(u)=n(u)=0,\ D(u)>0\} .         \tag{4}
$$
Keep only points where the four rows have rank four in the five
variables. This is a smooth real curve, possibly empty.
Make $p$ monic and put $q(T)=p(T)/(T-u)$. On the curve define
$$
        B_+=\prod_{\substack{q(v)=0,\ v\in\mathbb R\\D(v)>0}} n(v).
                                                                    \tag{5}
$$
The empty product is one. This function is continuous and locally
analytic because the roots are simple and no root crosses $D=0$.

**Criterion.** For general $W$ there is a regular real solution
exactly when some connected component of (4) contains points
with opposite signs of $B_+$. One can take the two points arbitrarily
close to a common zero on that component.

Here are the regularity details. On the good chart, two distinct
split roots of $p$ give a solution precisely when the two final
entries vanish and the two weak rows hold. The roots are smooth
functions of the shape locally at fixed $W$. All the remaining
coordinates are recovered by the explicit smooth solves. Thus rank
39 is equivalent to rank four of the two weak rows and the two
final entries in the shape variables, by reconstruction of tangent
vectors in both directions. Clearing denominators does not change
the rank at a zero. At a regular solution the four rows of (4)
are independent since $p'(u)\ne0$, and exactly one further factor
of (5) vanishes, with nonzero derivative along (4). This gives the
two opposite signs.

Conversely a sign change gives an actual second split mark by
continuity. For general $W$ any such good pair is regular. To see
this, freely choose the six shape and line coordinates and
$\alpha,\lambda,\ell$, and locally choose two distinct simple
split roots of $p$. The lower rows and positive cubic slots already
agree. Interpolate the two constant entries, then compute the nine
outputs. This is a smooth semialgebraic map between spaces of
dimension nine, using the ordered roots as finite sheets. Critical
values are contained in a proper algebraic subset by Sard's theorem
and semialgebraicity. At a regular value its derivative is invertible,
and the same tangent reconstruction proves rank 39. This step
only applies to pairs on the stated open chart. Together with
§§1–5 it proves the equivalence.

The sign in (5) is computable without a choice of root ordering.
For $h=1,D,n,Dn$ take the symmetric trace matrix
$$
  T_h=\big(\operatorname{Tr}_{\mathbb R[T]/q}(h T^{i+j})\big)_{0\le i,j<4}.
$$
Away from a zero of (5), its sign is $(-1)^b$ with
$$
 b=(\operatorname{sig}T_1+\operatorname{sig}T_D-
             \operatorname{sig}T_n-\operatorname{sig}T_{Dn})/4 .
$$
Indeed a real root contributes the sign of $h$ to the signature,
and a conjugate pair contributes zero. The formula counts exactly
the negative factors with $D>0$. Factors with $D<0$ contribute zero
even when $n$ vanishes there. Sign sampling on different components
would not prove existence. The requirement in the criterion is a
single connected component.

## 7. Reproducible homogeneous rank tests

[An independent audit](NIL-AVOID-44-CHECK.md) uses a different
prime, a different second cut and one directional determinant
in place of the augmented Hessian minors.

Run [nil_avoid44.py](nil_avoid44.py) with
[nil_five44.py](nil_five44.py), Python 3.10 or newer with assertions
enabled and `python-flint`. See the [replay](nil-avoid44-replay.txt).

Give $a,b,c,d,e$ weights $1,2,3,4,5$ respectively. Then
$\Gamma$ has row weights $7,8,9,10$. Write $I_j$ for the list
of $j$-rowed minors of $M$. The following tests use integer
polynomials reduced modulo 65521. In each indicated degree take all
monomial multiples of the generators in that weighted degree.
An omitted variable is set to zero.

| variables | generators | degree | rows | columns | rank |
|---|---|---:|---:|---:|---:|
| $a,b,c,d,e$ | $R_4,I_3$ | 30 | 2980 | 674 | 674 |
| $b,c,d,e$ | $R_4,I_4,b^3+c^2$ | 60 | 1245 | 419 | 419 |
| $b,c,d,e$ | $R_4,I_4,J$ | 60 | 1077 | 419 | 419 |

For $J$, let $z$ be the signed kernel vector of the first three
rows on the last four columns, extended by zero in the first
coordinate. Use their alternating three-rowed minors. At rank
three $z\in\ker M$, including the case $z=0$.
Take for $J$ the determinants obtained by adjoining
$d^2\Gamma_X(z,z)$ to every choice of three columns of $M$.
These are weighted homogeneous since the nonzero entries of $z$
have weights ten plus the corresponding variable weight. Case 3
of §1 forces all of them to vanish.

Each full rank over the prime field gives full column rank in
characteristic zero. Thus every weighted monomial of the indicated
degree belongs to the corresponding ideal. The first test forces
$a=b=c=e=0$ by pure powers, and a three-rowed minor is nonzero
at the unit $d$ point. This excludes rank below three off the origin.
The next two tests force all four remaining variables to vanish
on the respective slices. Since the sets are cones for positive
weights, cutting by $a$ and $b^3+c^2$ to obtain only the origin
proves dimension at most two before cutting. Cutting by $a$ alone
in the last test proves dimension at most one. These dimension
bounds use only the fact that adding one equation can lower local
dimension by at most one at the origin. The script also verifies
the high coefficient comparisons of §§3–4 and the coprimality used
in §5 over the rationals.

~~~text
python -B nil_avoid44.py
~~~
