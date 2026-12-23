# A scalar potential and a one-variable derivative test at seven products

Use the nilpotent target of [NIL-MARKED-44](NIL-MARKED-44.md).
Write $W=4t^9+\sum_{i=0}^8 w_i t^i$.
Here we work on the open chart of
[QUARTIC-MARKS-44](QUARTIC-MARKS-44.md) with its two linear
pivots invertible, $k\ne0$, and the fourth-product guard nonzero.
No genericity assumption on $W$ is needed. The other note retains a
division-free version of the marking at repeated factors and works
without these two pivots.

**Reduction.** The two lower-layer solves are the first derivative
and half the second derivative of the same pure factorization along
one coordinate. A scalar potential gives the upper solve by two
gradient equations, linear in $\lambda=kn,\alpha=k^3$. The same
gradient gives the line of candidate positions. The weak data still
require two scalar equations on the four shape variables. For one
strict finite mark its three additional equations reduce to two
derivatives of one scalar and a constant comparison involving a
quadratic form. Thus a real one-mark curve can be tested with **five
equations in six variables** without separately recovering the
intermediate arms. Transverse double points in the weak surface
give the regular solutions. This criterion leaves open whether a
real crossing exists for every general $W$.

## 1. Pure coordinates and the potential

Introduce a temporary target $Y=t^{11}+\epsilon W$. For a monic
quintic $G=t^5+at^4+bt^3+ct^2+dt+e$ impose the pure division
$$
               Y=FG+rt^3+st^2+l t+\mu .
$$
Thus the fourth coefficient of the remainder vanishes.
Define
$$
 \begin{gathered}
 H_0=t^2+3at/2,\qquad
 T_0=t^3-at^2/2+(3a^2/8-b/2)t,\\
 S=s+ar/2,\qquad
 L=l+br/2-3a^2r/8-3aS/2 .
 \end{gathered}
$$
The remainder is $rT_0+S H_0+Lt+\mu$.
Use $a,r,S,L$ as local coordinates on the shape at fixed
$\epsilon$, around $\epsilon=0$.

Here is the pivot check. On the five coefficients of $G$ the
derivative of $(a,[t^4]\,(Y\bmod G),r,S,L)$ is nonsingular exactly
when the lower eleven-row matrix of QUARTIC-MARKS-44 is.
A kernel vector has $\deg\delta G\le3,\ \delta s=0$ and
$\delta l=-r\delta b/2$. Hence
$$
 G\delta F+F\delta G+r\delta j\,t=0\bmod\mathbb R,\qquad
 [t^4]\delta F=2\delta j,\qquad \delta j=-\delta b/2 .
$$
This is the homogeneous eleven-row solve. Conversely the high rows
of that solve force $\deg\delta F\le4$ and
$[t^4]\delta F=-\delta b$, giving exactly the original kernel.
In this description $G$ need not be parametrized by solving its
fourth remainder coefficient for $e$.

Write
$$
 \begin{array}{ll}
 B=b-a^2/2, & \gamma=c-ab+a^3/3,\\
 \eta=d-ac-b^2/2+a^2 b-a^4/4, &
 C=\gamma+3aB/2,\quad D_0=\eta-a\gamma/2+a^2B/8-B^2/4 .
 \end{array}
$$
The scalar potential is
$$
 I=\sum_{G(z)=0}\int_0^z FG\,dt,\qquad
 V=I-a\mu+rB^2/4,\qquad
 M_W=\sum_{G(z)=0}\int_0^z W\,dt .
$$
These sums of polynomial primitives count roots with multiplicity.
At simple roots the moving-endpoint terms in $dI$ vanish.
Newton sums give
$$
 dI=M_W\,d\epsilon+a\,d\mu+B\,dl+\gamma\,ds+\eta\,dr .
$$
The identity extends through multiple roots since the sums are
polynomial in coefficients before imposing the remainder condition.
Changing to $a,r,S,L$ gives
$$
 V_L=B,\quad V_S=C,\quad V_r=D_0,\quad V_\epsilon=M_W,\quad
 V_a=-\mu+(ar+3S/2)B-rC/2 .                                       \tag{1}
$$

## 2. A single pure flow for both lower layers

All undifferentiated expressions below are evaluated at $\epsilon=0$.
Put $D=\tfrac23\partial_a$, holding $r,S,L,\epsilon$ fixed.
The factors and the two normalized lower coefficients of the twelve
are
$$
 \begin{aligned}
 F_1&=DF,\quad G_1=DG,\quad F_2=D^2F/2,\quad G_2=D^2G/2,\\
 j&=a-Db/2,\qquad m=1/6-D^2b/4 .
 \end{aligned}                                                       \tag{2}
$$
The symbol $m$ is $j'$ of QUARTIC-MARKS-44. To check (2), differentiate
$rT_0+S H_0+Lt+\mu$ once and twice. The changes modulo constants
are $r(-t^2/3+jt)+s t$ and $2rmt$ respectively. Also $[t^4]F=a^2-b$
at zero, recovering both extra coefficient rows on differentiation.

Take $z_1=kU+nU^2,\ z_2=k^2 U^2$. For any coefficient function $J$
write
$$
 \mathcal E J=(\partial_\epsilon+2r\partial_L)J+
                   \lambda D^2J+\alpha D^3J/6,\qquad
 \widehat J=J+z_1 D J+z_2 D^2J/2+U^3\mathcal E J .                \tag{3}
$$
This is ordinary substitution to order three, since $z_1^2=z_2+
2\lambda U^3$ and $z_1^3=\alpha U^3$. The substitution sends
$a$ to $a+2z_1/3$, $L$ to $L+2rU^3$ and $\epsilon$ to $U^3$,
leaving $r,S$ fixed. Local invertibility in §1 makes the substitution
unique with those prescribed coordinates.

## 3. The two gradient equations

Define
$$
 \begin{aligned}
 Z&=M_W+2rB-2L-2aS-r(a^2-a w_8)/2,\\
 X&=D^2V-8L/9+aS-ra^2/36,\qquad
 X_1=D^3V/6-ra/162=(X_a-S)/9,\\
 \Psi&= Z+\lambda X+\alpha X_1 .
 \end{aligned}
$$
Hold $\lambda,\alpha$ fixed when taking partial derivatives. The
upper solve is equivalent to
$$
                              \Psi_L=\Psi_a=0 .                     \tag{4}
$$
Its determinant in $\lambda,\alpha$ equals
$(X_L X_{aa}-X_a X_{aL})/9$. Where $X_L\ne0$ this is
$(X_L^2/9)\partial_a(X_a/X_L)$. In particular the pivot depends
only on the pure shape. One can instead use $X,X_1$ as the two
local coordinates replacing $a,L$, keeping $r,S$ fixed. Then
$\lambda=-Z_X,\ \alpha=-Z_{X_1}$, and $\Psi_r,\Psi_S$ are the
derivatives of $Z$ at fixed $X,X_1$.

For the verification put $P_0=M_W+2rB+\lambda D^2V+\alpha D^3V/6$.
By (1),
$$
 \mathcal E B=(P_0)_L,\quad \mathcal E C=(P_0)_S,\quad
 \mathcal E D_0=(P_0)_r-2B,\quad \mathcal E V_a=(P_0)_a .
$$
The first equation of (4) is exactly $\mathcal E b=2+4\lambda/3$.
Consequently the moving basis of NIL-MARKED-44 is
$$
 H=\widehat H_0+g U^3,\qquad T=\widehat T_0+(2t+\tau)U^3,\qquad
                g=1+7\lambda/3 .
$$
The remaining upper conditions are
$$
 [U^3][T]\,(\widehat F-T^2)=0,\qquad \mathcal E\mu=r\tau+Sg .        \tag{5}
$$
Here $[T]$ refers to the moving basis $T,H,t,1$.
The first determines $\tau$ with coefficient $-2$. The old constant
is $\ell=\tau+ag/2$. The second is precisely the required cubic
constant in the remainder, since the substitution already supplies
the shift $2rU^3$ in $L$.

To see (4) explicitly, the coefficient of $t^3$ in $F-T_0^2$
at $\epsilon=0$ is $2aB-C-a^3/24$. The extra variation from division
of $\epsilon W$ at fixed $G$ is $w_8-4a$, and subtracting the extra
terms in $T^2$ adds $2a-2\tau$. Thus the first row of (5) is
$$
        \mathcal E(2aB-C-a^3/24)+w_8-2a-2\tau=0.
$$
Insert this in the second row using
$\mu=-V_a+(ar+3S/2)B-rC/2$.
The result, with $(P_0)_L=2+8\lambda/9$, is
$$
               (P_0)_a=(2-\lambda)S+
                              r(a+a\lambda/18+\alpha/162-w_8/2),
$$
which is $\Psi_a=0$. No division by $r$ was used.
All reductions were reversible. In particular the two-by-two pivot
agrees in nonvanishing with the original twelve-row pivot once the
lower matrix is invertible.

## 4. The other two gradient components recover the line

Read $F,G$ in the moving basis as in NIL-MARKED-44, with the two
factors now given by (3). Their coefficients at $H$ in layer three
have the formulas
$$
 \begin{aligned}
 [U^3][H]\,(\widehat F-T^2)&=w_7-\Psi_r,\\
 [U^3][H]\,(\widehat G-TH)&=3\Psi_S/2-w_8/2+\alpha/6.
 \end{aligned}                                                      \tag{6}
$$
In particular the line of position products $P=Ax+C_0$ in the
shifted coordinate $x=u+a$ is
$$
 b_* C_0=w_7-\Psi_r,\qquad b_* A=3\Psi_S/2-w_8/2+\alpha/6,
       \qquad b_*=1+77\lambda/9 .
$$

For a direct calculation the pure coefficients at $H_0$ of
$F-T_0^2$ and $G-T_0 H_0$ are respectively
$-D_0+a^4/192$ and $aB+C+13a^3/24$.
For the first add to its $\mathcal E$ term the correction
$w_7-a w_8/2+a^2/2-2B$. Indeed the quotient of $W$ by $G$
starts in degrees four, three and two with
$4,w_8-4a,w_7-a w_8+4(a^2-b)$.
Subtracting $2T_0(2t+\tau)$ eliminates degree four. The
$H_0$ coefficient of the remainder is the degree-two term plus
$a/2$ times the degree-three term. For the second pure expression
the correction is $-4a-\tau$ from $-H_0(2t+\tau)-gT_0$.
Using (5) now gives (6).

There remain two weak checks in (2) of NIL-MARKED-44. They use
the ordinary moving-basis $t$ coefficients. All calculations so
far, for a fixed shape, are affine in the target entries before
forming these two checks. In particular after multiplying the checks
through by the indicated guard, they have degree at most two in
the nine target entries.

## 5. Osculation at one position

At a weak point take $x,y\in\mathbb R$ and set
$$
 P=Ax+C_0,\qquad z=(P+xy)/2,\qquad \Delta=x^2-4P>0 .
$$
Make one pure subtraction at $\epsilon=0$,
$$
 \begin{aligned}
 J&=T_0-zt,\qquad N=H_0+yt,\\
 F+xG-J^2-xJN-PN^2&=A_0 J+B_0' N+\psi t+\chi .
 \end{aligned}                                                      \tag{7}
$$
This has degree at most three by $2z=P+xy$. In differentiating
(7) keep **$x,y,P,z$ fixed**, even though $P$ was obtained from a
line depending on the chosen shape. Define the scalar
$$
       K=\frac{-P(DA_0)^2+x(DA_0)(DB_0')-(DB_0')^2}{\Delta}.
$$
The three extra equations for a genuine position are
$$
             D\psi=0,\qquad D^2\psi=0,\qquad
        \chi_* = 2\lambda K+\tfrac12\alpha D K,                     \tag{8}
$$
where
$$
          \chi_*=\mathcal E(F(0)+xG(0))-\tau A_0-g B_0'.
$$
The first two equations are stationarity to second order of the
same function on the one-parameter curve $r,S,L$ fixed.
The constant $\chi_*$ uses the full third-order substitution.

Indeed in the nilpotent subtraction replace $T_0,H_0$ by $T,H$
and the two factors by (3). The first two layers of the moving
coefficients in (7) are obtained by differentiating once and
twice, with the factor $1/2$ at order two, since the explicit
basis corrections start in layer three. The weak conditions
already cancel layer three in the $J,N,t$ coefficients.
Thus the $t$ coefficient needs just the first two equations of (8).
The layer-three constant on the left is computed by setting $t=0$,
since then the product terms vanish and the two basis elements
contribute $\tau U^3,g U^3$.

Write the two roots of $p^2-xp+P$ as $p_+,p_-$. In the first layer
the two added arm constants $d_+,d_-$ solve
$$
 d_++d_-=D A_0,\qquad p_-d_++p_+d_-=D B_0'.
$$
Their product is exactly $K$. In layer two the solutions are
$Dd_+/2,Dd_-/2$ since the matrix is held fixed. The product of
the added low components therefore has cubic constant
$2\lambda K+\alpha D K/2$, proving the last assertion.
This gives the entire strict one-mark test by scalar differentiation
of pure quantities. The variable at infinity can instead be tested
as in §4 of NIL-MARKED-44.

## 6. A rational verification

[nil_potential44.py](nil_potential44.py) uses Newton sums through
degree twelve, the five-coordinate pure derivative and rational
power series through order three. It checks the differential (1),
both lower solves, and compares (4)–(6) to the original twelve-row
calculation for two shapes. At each shape it checks the leading
target and its nine translates by individual monomials. The upper
map and the two numerators of the line are affine, so these ten
values compare the full maps at the indicated shapes. The general
identities follow from the polynomial calculations above.

~~~text
python -B nil_potential44.py
~~~

See the [replay](nil-potential44-replay.txt). Use Python 3.10 or newer
with `python-flint` and assertions enabled.
