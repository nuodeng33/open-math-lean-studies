# Separating two nearly coincident products removes two further rows

This note uses the notation and the exact Laurent identities of
[RESIDUE-THREE](RESIDUE-THREE.md). The new feature is that the mark separation goes to
zero in the limiting equations. Dividing the second square test
before taking the limit allows this. Two low residue conditions which
could no longer be solved at that coincidence are supplied instead
by a real choice of divisor.

**Theorem.** For every general real centered monic $N$ of degree 56,
there are genuine programs of history 39 with a monic twelve $D$
in their four-product space, and a true seven-product output $Y$
of the same six-product space, satisfying
$$
 \begin{gathered}
 Z=\pi_D N,\qquad R=\rho_D N=\rho_D w_*,\quad w_*\in W,\\
 U_{\rm rem}=Z-Y\in\mathcal T_{11}
       =\langle X^{11},X^{10},X^9,X^7,X^6,X^5,X^3\rangle .
 \end{gathered}                                                     \tag{1}
$$
The quantity $U_{\rm rem}$ is a polynomial defect.
Thus the actual eight-product output
$$
               D(Y-\pi_D w_*)+w_*=N-D U_{\rm rem}
$$
agrees with $N$ through degree **24**, and independently has
the exact entire remainder of $N$ modulo this $D$.
The seven remaining coordinates of the defect range over a set
with nonempty interior in $\mathcal T_{11}$ at each general fixed
$N$. Both signs of the eleventh residue relative to $h$ can be
required, with either sign of the large first shift. It is essential
that $D$ can move.

Every $N$ admits the construction up to a possible coincidence of
the two positions. At such a coincidence the output belongs to the
actual same-degree closure, with the same exact identities for the
limiting spaces. [The separation argument](RESIDUE-SEPARATION.md) removes the collision qualification on existence. The argument here does not show simultaneous vanishing
of the seven remaining entries.

## 1. The two rows after 17, 16 and 15

Keep the larger second operand of RESIDUE-THREE and its symbols
$S,H,T,D,L,k,l,z,x_3,y_3,z_5,g,J,M_i,\Delta,F',G'$.
Use $D=H(L+j)+f+t$, $f\in\langle X^4,X^2,X\rangle$.
Write $l_0=(d,e)$, $k=(U,V_1)=(u-2d,v-2e)$.
Once the three equations of RESIDUE-THREE (7) hold,
the two rows at 14,13 of $Z-F'G'$ are precisely
$$
                    (M_6,M_7)+l_0 M_4 .                          \tag{2}
$$
Indeed in $C(J\Delta-u')$ their values are
$(M_6,M_7)+(2u+d,2v+e)M_4$. For the other terms
$-x^2 C+(u'+x^2)\Delta-b\Delta^2$ the entries are
$(2u,2v)$ times the corresponding sixteenth coefficient.
To check this, the terms $-x^2 TS$ and $x^2 TS$ cancel.
The other contributions through degree thirteen are multiples
of $H^2$, $HS$, $T\psi$, and $S^2$, all monic 16 with
second and third drops $2u,2v$. In $C$ all entries above
degree twelve outside $TS$ come only from its $H^2$ term.
The sixteenth coefficient just used is $-M_4$, proving (2).

Both entries of (2) divided by $s^6$ are analytic in $1/s$.
Their limit is
$$
                       -2x_3 z-2z_5(z-gk).                      \tag{3}
$$
For a direct check, the coefficients at $-6,-7$ of $JS$
at order $s^3$ are $-2(z-g l_0)$, from the series
$-2 W_0 A S/D^2$ in RESIDUE-THREE (3).
The same rows of $J$ at order $s$ are
$-2(z-g(l_0+k))$, from $-2W_0/A$. The contribution of
$yJ\psi$ has order at most five. The order-six part in
$JC_-$ vanishes, by $(LF-1)DW_0 F^5$ capped at $-8$ with
$F=A/D$ and the smaller caps of the other terms.
In $M_4/s^6$ the limit is $-2g(x_3+z_5)$.
Combining gives (3). These limit formulas for the expression
(2) hold even before imposing the three earlier equations.

On the limiting conditions $c=c_*=0$ and $l\cdot m=0$ use
$z_5=-2x_3/(1+r)$. Then (3) becomes
$$
           \frac{-2x_3}{1+r}\left((r-1)z+2gk\right).            \tag{4}
$$
With $k,z$ independent it vanishes precisely at $r=1$ and
$g=0$ when $x_3\ne0$. At the desired point $g=c_*-a=-a$.
In particular we now need $a=c=0$ at the limit. This explains
why retaining the old guard $a\ne c$ cannot prove the result.

## 2. Coordinates through collision

Write the two shifts of $P$ as $sA,B$ in the basis
$(H,L,X^2,X)$ without an additional constant. As before let
$\ell=-r(c-a)$, requiring $r\ne0$. Use the second square equation
$$
 q(A')=q(A+B/s+\ell S_{\rm cross}/s)
             -4\operatorname{coord}(AB)/s-4\ell\gamma/s^2,
                   \qquad A'_L=2c-a-b_L/s .                    \tag{5}
$$
Here $G=D S_{\rm cross}+[\gamma]_{\mathcal B}\bmod V$,
$S_{\rm cross}$ has octic coefficient one, and $b_L$ is the
quartic coefficient of $B$. The shift by $-b_L/s$ in (5)
is required at finite $s$. The first three entries of (5)
determine $A'_H$ near $+1$ and the two entries at $X^2,X$,
analytically through $1/s=0$. At $c=a$ one has precisely
$A'=A-B/s$, since this solves those entries with the right
positive square root. Therefore the other three residuals
vanish identically on $c=a$. Divide by $4(c-a)$ analytically.
At $1/s=0$ this gives the same two equations. Namely
$$
                    i-ck=r(m-i),\qquad -hc=r\,l\cdot(m-i).
$$
They solve for $i,c$ with nonzero determinant near the data
chosen below, even at $a=c$.

More explicitly define the new two shifts by
$$
 sA+\ell U_1,\quad B+\ell U_2
               =\frac{sA+B+\ell S_{\rm cross}\ \pm sA'}2
$$
in corresponding order. Both $U_i$ extend analytically at
$c=a$ for each fixed nonzero $s$, and
$$
       (U_1+U_2)_H=1,\qquad (U_1-U_2)_L=-2s/r .
$$
The divided product
$$
       G_0=U_1(D+B)+U_2(D+sA)+\ell U_1U_2
$$
is monic twenty and satisfies $G_0-G\in V$ by the divided
equations, also at $\ell=0$. At coincidence this is an
available **limiting** basis element. To see it keep
$sA,B,U_1,U_2$ fixed, vary $\ell$ to nearby nonzero values,
and use the displayed divided expression. Programs using
$G_0$ by its coefficients, including all old readouts and
the correction $\pi_D w_*$, converge. For nonzero $\ell$
all products are already genuine.

## 3. The divisor supplies the two missing equations

Set $r=1$, $c=c_*=a=0$. Require the limiting data
$$
 m=\alpha(U,-V_1),\quad \alpha U V_1\ne0,\quad
 h\ne U V_1,\qquad \theta\ne0,\qquad \delta<0 .
$$
These can be arranged at **every** fixed $N$ as in RESIDUE-THREE
§6 by taking $U V_1/h>0$, and using large $|\alpha|$.
Here one may first choose $j$ so $\theta\ne0$, as
$\partial_j\theta=-4$ by [RESIDUE-SCALAR](RESIDUE-SCALAR.md) §2.
The three entries of $f$ and the constant $t$ have not been
used. Then $i=z=m/2$ and $l\cdot z=0$. Take the limiting
$\tau=\theta/3$, so $d_\tau=\delta-\theta^2/3<0$.
All readout equations are those of RESIDUE-THREE §1 with
the same scaling.

Use $R_a,R_b,R_c,R_g$ for the four blocks of the six-vector
of the actual $R$ in [RESIDUE-PAIR](RESIDUE-PAIR.md) §1. More precisely, for now
use $R=\rho_D N$ even when the scalar equation
$\Phi=\operatorname{res}(R/H)=0$ has not yet been imposed. Subtract $\Phi X^7$ first to make that equation hold and
take the six coordinates as before. This convention just
makes the equations analytic in all nearby variables.

Provided $R_a\ne0$, take $\nu=R_a/\tau$ at the limit.
The first three readout equations determine $B_H=\tau$
and $i'=R_b/\nu-\tau i$. Keep $b_L$ freely fixed.
One of the remaining equations uniquely sets $\omega$, since
$n=(z,0)$ with $z_1\ne0$. By (10) of RESIDUE-PAIR the other
two now require exactly
$$
       \det(i,R_c)=0,\qquad
           R_g-J_0(i,R_b)+R_a J_0(i,i)=0 .                     \tag{6}
$$
Here $J_0$ is the symmetric bilinear pairing of two-vectors.
We solve these two conditions and $\Phi=0$ together in three
of the four unused divisor variables.

Introduce an independent large positive scale $p$ and set
$$
       f=b_4 p^8 X^4+b_2 p^{10}X^2+p^{11}X,\qquad t=b_0 p^{12}.
$$
Write $a_i=[X^i]\operatorname{rem}(X^{56},
X^{12}+b_4X^4+b_2X^2+X+b_0)$. In a fixed neighborhood of the
data below, $R_i/p^{56-i}$ converges analytically to $a_i$ by
ordinary monic division. Thus $\Phi/p^{49}\to a_7$.

To see the other two leading equations, write $R_a=R_{11}/h$.
The columns in the six-coordinate solve other than the first
are the five fixed polynomials $HX^2,HX,LX^2,LX,X^3$,
together with $H$ and $E$. Only the first column depends on
the large parameters. Writing $H=(L+j)Q+J_0'$ by division
gives $Q=\psi+\text{constant}$ with
$$
                  \rho_D H^2=H J_0'-Q(f+t).
$$
Thus, writing $R_c=C^0+R_a C^1$ and $R_g=G^0+R_a G^1$,
one obtains
$$
\begin{aligned}
 R_b&=(R_{10},R_9)+O(R_a),\\
 C^0&=(R_6,R_5)+O(p^{48}),\qquad G^0=R_3+O(p^{51}),\\
 C^1&=(b_2p^{10},p^{11})+O(p^8),\qquad G^1=O(p^{11}).
\end{aligned}                                                      \tag{7}
$$
For example the growing part of $C^1$ comes from eliminating
the sixth and fifth slots of $Q f$ after the $H$ pivot.
The constant term $t$ gives only old directions. The omission
of $\Phi X^7$ has no effect on the displayed pivots. To define
$C^0,G^0$ precisely, eliminate the rows below 11 of
$R-\Phi X^7$ by the ten fixed columns on the corresponding
ten pivots, ignoring rows 11 and 7. For $C^1,G^1$ do the same
to $-\rho_D H^2$.

Divide the first equation of (6) by $\det(i,C^1)$ to
obtain $R_a+\det(i,C^0)/\det(i,C^1)=0$. This denominator
is asymptotic to $i_1 p^{11}$ with $i_1\ne0$.
In the second equation eliminate the growing $R_a G^1$
using this first relation. After division by $p^{45}$
and $p^{53}$ respectively the two equations tend analytically
to $a_{11}/h=0$ and $a_3=0$. Indeed
$\det(i,C^0)/\det(i,C^1)=O(p^{40})$, so its product with
$G^1$ is $O(p^{51})$. The remaining $R_b,R_a$ terms have
orders at most 47 and 45. These are invertible row operations
for each large finite $p$.

## 4. Two real solutions of the monomial equations

Put $(b,c,f_0)=(b_4,b_2,b_0)$ in this section only.
Ordinary remainder gives
$$
 \begin{aligned}
  a_7&=-10b(6bcf_0+b+2c^3),\\
  a_{11}&=-4(5b^3c-3cf_0^2-f_0),\\
  a_3&=2(5b^4c-24bcf_0^2-8bf_0-10c^3 f_0-5c^2).
 \end{aligned}
$$
Use the local change of variables $x=b/c^3$, $v=cf_0$, $t_*=c^{11}$,
with $x,c$ nonzero. The equations $a_7=a_{11}=0$ solve successively
$$
              v=-(x+2)/(6x),\qquad t_*=(4-x^2)/(60x^5).
$$
Then $a_3/c^2=(7x^2-40x+12)/(6x)$. The quadratic has two
simple positive roots, one in $(0,1/2)$, the other in $(5,6)$.
For each take the unique real eleventh root of $t_*$, nonzero.
This proves real nonsingularity of the three-equation solve.
At these solutions
$$
      a_5/c^4=-(14x^2+200x-181)/15,\qquad
      a_9 c^3=-(x+2)(4x^2-23x+46)/(54x^3).
$$
In particular $a_5$ has opposite nonzero signs at the two choices,
and $a_9\ne0$.

Consequently for every sufficiently large finite $p$ we obtain
an exact nonsingular solution of (6) with $\Phi=0$ at fixed $N$.
On this solution
$$
       R_a=-p^{40}(a_5+o(1)),\qquad
       \det(i,R_b)=p^{47}(i_1 a_9+o(1)).
$$
Both nonvanish. Thus $R_a=R_{11}/h$ has the two asserted signs.
Fix $p$ now. It is finite and chosen before taking $s$ large.
No coefficient called bounded in the $s$ limit is required to stay
bounded in $p$.

## 5. Transversality at finite $s$ and removal of the coincidence

At $s^{-1}=0$ the nine mark and readout equations and the one
scalar divisor constraint solve successively for the following ten
coordinates, with nonsingular pivots at the points just constructed.

* The three divided low square equations determine $i,c$.
* The top three readout equations determine the octic and two low
  entries $B_H,i'$ of the second shift.
* After eliminating $\omega$ by one low readout coordinate, (6)
  and $\Phi=0$ determine $b_4,b_2,b_0$. The nonzero coefficient of
  $\omega$ is $z_1$ in the divided readout equations.

Use variables $c_*,l\cdot m$ in place of the corresponding two lower
entries of $H$, as in RESIDUE-THREE §6. The remaining coordinate of
$m$ is supplied by $\alpha$. The limiting equations (1) of that note
allow $c$ in place of $l\cdot m$. Take $r,a$ also as independent
variables. The letter $\tau$ here and in the next paragraph denotes
the freely prescribed limiting value of $B_H$, with
$\nu=R_a/\tau$. This is an invertible change on the stated open set.
For $s^{-1}\ne0$ the computed $B_H$ can differ from $\tau$.

For the five remaining quotient equations use the following order.

1. The limits of $M_3/s^5,M_5/s^5$ solve for $c_*,c$, giving
   $c_*=c=0$. Their transverse derivatives are nonzero by
   RESIDUE-THREE §§5–6 since $\det(k,m)\ne0$, $x_3\ne0$ and
   $r=1$. Indeed $Q_0=8z_1z_2$ at the point.
2. In the two equations (4), differentiate in $r,a$ while keeping
   the preceding zeros. The two columns are nonzero multiples of
   $z$ and $k$ respectively, which are independent. They give
   $r=1,a=0$.
3. Now $E_{16}/s^6$ has limit $(\theta-3\tau)x_3^2$.
   The derivative in $\tau$ at the indicated root is $-3x_3^2$
   since $\theta$ is independent of the three solved low entries
   of $H$ and of $f,t$.

All equations used are analytic through $s^{-1}=0$, after the
displayed divisions. Thus the implicit function theorem solves
them at every sufficiently large $|s|$, keeping $N$ unchanged.
Equations (2) and RESIDUE-THREE (7) impose all five quotient
rows exactly. The six old readouts give the usual pivot rows.
The resulting remaining defect is supported on $\mathcal T_{11}$.
In particular at this stage there is a solution in the extended
ordered chart for every fixed target.

Here are details justifying generality and actual different marks.
The independent controls before these five additional rows are
the nine coordinates of the constrained divisor and the three
parameters $s,r,\nu$ of RESIDUE-THREE. Near the collision we may
instead retain $b_L$ freely and solve for a further divisor
coefficient as in §3. More precisely start with the ten independent
head-compatible divisor coordinates, add the nine variables
$i,c,B_H,i',a,b_L,\omega$, and add $s,r,\nu$. Subtract nine
mark and readout equations, the one scalar divisor equation and
the five quotient equations. The nonsingular solves above leave
seven free parameters for each fixed target, which may be taken
to be $d,e,j,\alpha,p,s,b_L$. Use $p$ as the coordinate for
$[f]_1=p^{11}$ on the positive side.
If needed the linear decomposition of $m$ near the construction
uses $(U,-V_1)$ and any complementary vector on which $l$ is nonzero.

The resulting local family over all $N$ maps into the ordered
55-dimensional parameter space of RESIDUE-PAIR §5, extended
through collision, times the seven independent defect entries.
The extension replaces the two four-coordinate lists of the
second operand shifts by
$$
            \ell,\ U_1,U_2,\quad (U_1+U_2)_H=1
$$
instead, using $P,G_0$ as the two independent product directions.
It is smooth at $\ell=0$ since $G_0$ has degree twenty. The full
upper coefficient map in these coordinates is nonsingular generally
because away from $\ell=0$ the change is invertible and history 39
is dominant with ordinary regular points.

The 62 coordinates so obtained recover the seven free parameters
and $N$ smoothly even at the collision. Indeed read $D,H,L$ from
the upper chart, $N$ from its output plus $D$ times the recorded
defect, $\alpha$ from $m$, and $p$ from the low divisor coefficient.
The first operand shift gives $s$ and the second gives $b_L$.
Equivalently the third free mark coordinate satisfies
$r=-2s/(U_1-U_2)_L$, with nonzero denominator at all the finite
points used. The two old readout corrections are triangular changes
as in RESIDUE-PAIR. Thus the map between these equal-dimensional
spaces has a smooth left inverse and hence open image locally.
In particular the coincident solutions cannot occupy a relatively
open subset of the full family.

All ordinary nonzero choices of signs, the rational formulas,
and the implicit branches used here are semialgebraic locally.
For the generic conclusion one may take the semialgebraic locus
of all finite solutions on the indicated nonzero derivative
guards. The subset at $\ell=0$ has dimension at most 61 by the
preceding coordinate count. Alternatively its image in the
extended chart times the defects has dimension at most 61
directly by the displayed coordinate list. For general $N$
its fiber has dimension at most six. Both sign choices of
$R_{11}/h$ from §4 and of $s$ from §5 supply seven-dimensional
open pieces for each $N$, so a general fixed target has actual
solutions with $\ell\ne0$ in all four cases.

Finally the map from these extended coordinates $(z,U_{\rm rem})$ to
$(N,U_{\rm rem})$ has rational determinant nonzero generally by setting
the defect to zero in the determinant as in RESIDUE-PAIR §5.
Its exceptional locus again has dimension at most 61. Therefore
the seven remaining coefficients have independent variation in
the actual real solutions for general $N$. This does not justify
taking the defect zero at a fixed target.

## 6. Checks

Run [residue_five.py](residue_five.py) with SymPy. See the [local replay](residue-finite-replay.txt). In addition to the full formal
tests of RESIDUE-THREE it checks the required signed orders for
(3), the five ordinary monomial remainders and the three rational
eliminations in §4. The two limits are taken in order, so no
choice of a relative asymptotic rate is involved.
