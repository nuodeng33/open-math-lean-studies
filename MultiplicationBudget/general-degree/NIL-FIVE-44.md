# Five simultaneous real positions and ten locally distinct quintics

Work in the seven-product chart of
[QUARTIC-DIRECTIONS-44](QUARTIC-DIRECTIONS-44.md) at $U^4=0$.
Write $t=Z$ and prescribe
$$
   t^{11}+U^3 W(t),\qquad W(t)=4t^9+\sum_{i=0}^8w_i t^i
   \pmod{\langle1,t,U,U^2\rangle}.
$$
A shape means the monic quintic $G$ in the pure part of the second
factor of the final product. Its four free coordinates are $a,b,c,d$
in decreasing degree, with the constant fixed by pure division.
The answer below concerns **all nine** lower cubic coefficients.

## Theorem

There is a rational $W_*$ and a real shape $G_*$ at which the
five positions from [QUARTIC-MARKS-44](QUARTIC-MARKS-44.md)
simultaneously satisfy the last cubic test. The discriminant at
each is strictly positive. Every one of the ten unordered pairs
gives a regular seven-product program.

There are neighborhoods of $W_*$ and $G_*$ with the following
properties in this chart.

* Each sufficiently close real $W$ has ten regular marked solutions
  near this shape, counted up to exchange of the two positions.
* On the complement of ten smooth hypersurfaces in this neighborhood
  the solutions use **ten different shapes**. In particular a single
  real open set has at least ten distinct pure quintics giving regular
  solutions. Each $W$ on this open set has a neighborhood in the full
  39 active target coordinates with ten regular programs, after
  choosing an ordering for each pair.
* For a specified set of three, four or five positions the coincidence
  of their pair solutions at one shape is locally a smooth condition
  on $W$ of codimension one, two or three respectively.

Distinctness refers to the normalized factor $G$ in this chart.
The argument gives no bound on the number of shapes outside the
chosen neighborhood. It leaves coverage of arbitrary general $W$
open.

## 1. Linear interpolation on the five roots

Use the notation of QUARTIC-MARKS-44. Write $m=j'$, $s=s_0$ and
$h=-1/3$. After the two lower linear solves choose the affine
polynomial $P=Au+C$. The five-position polynomial there is
$$
 p=f_0q_1^2-f_1q_1q_0+f_2q_0^2 .
$$
The $f_i,q_i$ are the coefficients of the two lower errors in
$y-(a-A)$. Suppose $p$ has degree five and is square-free and
coprime to $q_1$ and $D=u^2-4P$. In the quotient by $p$ set
$$
 y=a-A-q_0/q_1,\qquad
 Z=(uc_0-2c_1)/D,\qquad Z'=(ud_0-2d_1)/D .
$$
Here $c_i,d_i$ and $\phi_3,\phi_2$ are the **individual** mark
expressions. In this algebra define
$$
    T_\alpha=(c_0d_0-DZZ')/2,\quad
    T_\lambda=7\phi_2/3+(c_0^2-DZ^2)/2,\quad T_\ell=\phi_3 .
$$
The constant cubic test at a position is exactly the corresponding
value of the single linear equation
$$
       L_0+L_1 u-\alpha T_\alpha-\lambda T_\lambda-\ell T_\ell
                     =\phi_2 \pmod{p}.                             \tag{1}
$$
The left-hand affine polynomial stands for the required constant
coefficient in $F_3+(a+u)G_3$. When the five columns on the left
are independent in the quotient, **one five-row solve gives a
solution at all five positions simultaneously**. This works over
the field of definition of the lower data. The example below proves
independence for generic lower data as well. Over that field it
gives a rational construction of the common output. Real splitting
must still be checked separately.

Take $g=1+7\lambda/3$, $\widehat g=1-\lambda/3$. Use the four
positive slots of (4) of QUARTIC-MARKS-44, each affine in $u$,
and set the constant slot equal to $L_0+L_1u$. Write this vector
of polynomials as $F_3+(a+u)G_3$. The common output is
$$
 W=F G_3+G F_3+\alpha(F_1G_2+F_2G_1)+2\lambda F_1G_1
                      +r(\widehat g t+\ell)+s g .                  \tag{2}
$$
The same construction at any five nearby simple real split roots
is smooth. Equation (1) can also be imposed at a selected subset
of roots only.

## 2. A rational choice and the actual rank tests

Take
$$
 G_*=t^5-t^4+t^3-t-1,\qquad F=t^6+t^5-t^3+3t+4,\qquad
               A=31/100,\quad C=-2/5 .
$$
Here $r=-5$, $s=3$, $j=-671/516$, $m=-783751277/183184128$.
The five-row determinant and the two required layer matrices are
nonsingular, $\alpha>0$ and $1+77\lambda/9>0$ by rational arithmetic.
The signs of the monic $p$ change across each interval
$$
     (-7,-6),\quad (-5,-4),\quad(0,1),\quad(1,2),\quad(3,4).
$$
This gives five distinct real roots. Also $D=(u-2A)^2-4(A^2+C)$
is positive everywhere. The [replay](nil-five44-replay.txt) lists
the exact $W_*$ computed by (1)–(2). In increasing order from degree
zero through eight the approximate coefficients are
$$
 (1.36878,\ 2.62382,\ 1.56619,\ 4.51549,\ -1.28093,\
     -0.41385,\ 0.19283,\ 0.45510,\ 1.17710).
$$

For the original chart recover $k=\sqrt[3]\alpha$, $n=\lambda/k$.
The shared coordinates in the order of QUARTIC-DIRECTIONS-44 are
$$
     k,\ kh,\ kj,\ n,\ nh,\ nj+k^2m,\ g,\ \ell,\ a,\ r,\ s.
$$
At each mark use
$M_1=kc_0$, $K_1=kZ$, $M_2=nc_0+k^2d_0$, $K_2=nZ+k^2Z'$.
The two low pure readouts are the coefficients of $t,1$ in
$F+(a+u)G$. Writing $T_i=[1]\big(F_i+(a+u)G_i\big)$, the low $U,U^2$
readouts are $kT_1$ and
$nT_1+k^2T_2-(M_1^2-DK_1^2)/4$.

The [checker](nil_five44.py) tests the full 39 rows and variables
for each pair. It multiplies output and target by
$16(u_1-u_2)^2$ and uses the physical arm squares in the nilpotent
table. A common factor of four is thus cleared at each intermediate
product. Every residual has degree at most five in any one variable.
Indeed each intermediate block has degree at most two in each
individual coordinate. The cleared final multiplication can introduce
one more factor of a position. Thus the coefficients
$(300,-300,200,-75,12)/60$ at offsets one through five give the
exact first derivative at a zero, by degree-five interpolation.

Work modulo 1583. The five distinct roots in increasing residue order
are $783,801,831,884,1476$. We have $k=305,n=914$. The ten determinants,
in lexicographic order on pairs, are
$$
      88,\ 93,\ 235,\ 763,\ 620,\ 287,\ 784,\ 54,\ 364,\ 600 .
$$
The product of these ten determinants is symmetric in the five
roots. Indeed swapping the two positions leaves the cleared rows
unchanged and swaps two blocks of fourteen columns. Equivalently one
may take the product over ordered pairs. All evaluation denominators
are units in the specialization. In characteristic zero this product
belongs to $\mathbb Q(k)$. If $\alpha$ is a rational cube, its rational
cube root reduces to the unique cube root in this finite field.
Otherwise $X^3-\alpha$ is irreducible over $\mathbb Q$ and reduction
at the indicated root defines the required specialization on the
localized coefficient ring. Thus nonvanishing proves that *every*
pair is regular in characteristic zero, without assigning individual
real roots to residues.

## 3. Nearby shapes and the collision sets

Near the example the twelve linear rows (6) of QUARTIC-MARKS-44
recover $F_3,G_3,\alpha,\lambda,\ell$ from the shape and $W$.
The $[t^2]$ row recovers $A,C$ by the strict fourth-product guard.
There are two remaining weak equations $H_1,H_2$ from the affine
$[t]$ row. Label the five positions by their disjoint real intervals
after shrinking the neighborhoods. Let $E_i$ be the difference
in (1) at the $i$th position. These are smooth functions of the
shape and $W$. For each $i<j$ the system
$$
                       H_1=H_2=E_i=E_j=0                           \tag{3}
$$
describes exactly that pair locally. The five lower roots exhaust
all finite positions, and the polynomial has degree five so there
is no position at infinity. All the strict tests used for regular
recovery persist. The nonsingular lower solve also rules out
a regular exceptional branch at $k=0$, as in
[NIL-SECANT-44 §5](NIL-SECANT-44.md).

The derivative of (3) in the four shape coordinates at fixed $W$
is invertible. Indeed an element of its kernel would reconstruct by
the displayed smooth solves a tangent vector in the kernel of the
full 39-row derivative. The shape is itself read off from the program,
so a nonzero vector could not reconstruct to zero. The determinant
test excludes it. In particular $H_1,H_2$ have rank two in the
shape variables and the weak solutions at fixed $W$ form a smooth
surface there. The curves $E_i=0$ on that surface meet pairwise
transversely at the example. After shrinking neighborhoods (3) has
a unique nearby shape for each pair and each $W$. All these marked
solutions are regular by openness.

On the total weak locus, with $W$ varying too, independent coordinates
are the four shape parameters, $A,C$, and $L_0,L_1,\alpha,\lambda,\ell$.
Indeed (2) is the forward map using $L_0+L_1u$ for the constant
entry. The preceding linear solves recover these coordinates smoothly
and conversely. The five $E_i$ have independent derivatives in the
last five coordinates, by (1) and the invertible evaluation matrix
at five distinct roots. On (3) the three remaining errors therefore
have independent derivatives. This locus is locally the graph of a
single shape over the nine entries of $W$. Consequently imposing
any one, two or three further errors is a smooth condition of
codimension one, two or three on $W$.

Two different pairs at the same shape require at least three
positions at that shape. Conversely any triple gives coincident
pair solutions by uniqueness. This proves the theorem by removing
the ten triple hypersurfaces. The real open sets also lift to the
actual seven-product equations for sufficiently close multiplication
tables and active coordinates by the same implicit functions. The
distinct normalized quintics persist by continuity at a target where
they are already distinct.

## Reproduction

Use Python 3.10 or newer with `python-flint` and assertions enabled.

~~~text
python -B nil_five44.py
~~~
