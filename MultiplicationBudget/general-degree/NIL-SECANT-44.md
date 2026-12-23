# A real cubic at infinity and a fold in the nine cubic coefficients

Work in the seven-product chart of
[QUARTIC-DIRECTIONS-44](QUARTIC-DIRECTIONS-44.md) and use
[QUARTIC-MARKS-44](QUARTIC-MARKS-44.md) for its layer equations.
Put $t=Z$ and $U^4=0$. Match
$$
     t^{11}+U^3 W(t),\qquad W=4t^9+\sum_{i=0}^8 w_i t^i
     \pmod{\langle1,t,U,U^2\rangle}.
$$
The term **shape** below always means the pure monic quintic $G$ in
the second factor of the final product. The first four free shape
parameters are $a,b,c,d$, as in §1. A general choice means outside a
proper algebraic subset in the specified parameters.

## Results and scope

1. For every general real shape there is a real analytic family of
   positions with $u$ arbitrarily large on **both** tails, realizing
   the required pure, first and second layers. Any two distinct
   positions in this family work together on those layers. The
   construction leaves the cubic layer to be read out. It uses a
   real cubic, followed by a local two-by-two solve with nonzero
   diagonal pivots. The point $v=1/u=0$ itself is one real product.
   This assertion allows the affine line $P=A u+C$ to be determined
   by the two positions. The zero counts for a *prescribed* line
   in QUARTIC-MARKS-44 thus present no contradiction.
2. Take general real $(a,b,c,d,\alpha,\lambda,\ell)$ and **any**
   real root of this cubic. The secant of two positions $v_1,v_2$
   on this branch gives nine real output coefficients. It extends
   through the repeated position $v_1=v_2=0$ and has an invertible
   derivative there in the nine variables
   $$
      a,b,c,d,\alpha,\lambda,\ell,\quad
      \sigma=v_1+v_2,\qquad \pi=v_1v_2.
   $$
   In particular these are smooth local coordinates *on the target*
   near the corresponding value $W_*$. Interpolation at a repeated
   point here means taking a derivative. It is only used to
   describe an analytic continuation of the output map.
3. There exist a neighborhood of $W_*$ and a neighborhood of the
   chosen shape $G_*$ with the following property. Within these
   neighborhoods regular real solutions of the marked chart, including
   the reciprocal chart of §2, exist **exactly** for
   $$
                            \sigma^2-4\pi>0.                         \tag{1}
   $$
   The shape is unique there and every such solution on the chosen
   branch is regular. The two positions can be interchanged.
   The exclusion permits arbitrary other program parameters, including
   coefficients escaping to infinity. For the usual two finite
   positions take also $\pi\ne0$ on the existence side. A zero
   $\pi$ in (1) uses one reciprocal position at zero.
   The proof of exclusion even allows a pair of equal leading
   arm coefficients in a product at a finite position.
   The two products have distinct projective positions throughout
   the real chart in this statement.

Thus these are genuine local folds in the nine coefficients. On
the open side there are solutions for general vectors with all
nine entries nonzero. On the other side the entire indicated
neighborhood of pure shapes is unavailable. A different shape
outside it may still give a regular solution. The existence problem
for every general real $W$ remains open.

## 1. Shared lower data

Use the following notation to make the substitutions unambiguous.
The pure parts solve
$$
 G=t^5+a t^4+b t^3+c t^2+d t+e,\qquad
 t^{11}=F G+R,\quad \deg R\le3,\qquad (r,s)=(R_3,R_2).
$$
The fourth remainder coefficient is affine in $e$ with slope
$2b-3a^2$, assumed nonzero. All subscripts on pure polynomials in
this display refer to powers of $t$. Set $h=-1/3$. With $k\ne0$,
$n\in\mathbb R$, define
$$
 z_1=kU+nU^2,\qquad z_2=k^2U^2,\qquad
 \alpha=k^3,\qquad\lambda=kn .
$$
Their products are $z_1^2=z_2+2\lambda U^3$, $z_1z_2=\alpha U^3$
and $z_2^2=0$. The upper three rows fix the prefix as
$$
\begin{split}
 g=1+7\lambda/3,\qquad \widehat g=1-\lambda/3,\qquad
 H&=t^2+z_1t+gU^3,\\
 T&=t^3+z_1(ht^2+jt)+z_2 m t+U^3(\widehat g t+\ell).
\end{split}
$$
Here $m$ denotes the scalar $j'$ of QUARTIC-MARKS-44.
The fourth-product guard is $b_*=1+77\lambda/9\ne0$.
For the two factors of the last product write
$\mathsf F=F+z_1F_1+z_2F_2+U^3 F_3$ and similarly for $\mathsf G$.
The output is $\mathsf F\mathsf G+rT+sH$ modulo the free readout.

The lower matching equations are
$$
\begin{aligned}
 GF_1+FG_1+r(ht^2+jt)+st&=0 \pmod{\mathbb R},\\
 GF_2+FG_2+F_1G_1+rmt&=0 \pmod{\mathbb R}.
\end{aligned}
$$
The unknown polynomials $F_1,F_2$ have degree at most five,
$G_1-\tfrac23t^4,G_2$ at most three. Add
$[t^4]F_1=2j-2a/3$ and $[t^4]F_2=2m+1/9$.
The two matrices agree. Use the eleven columns
$t^iG$ for $0\le i\le5$, $t^iF$ for $0\le i\le3$ and $rt$,
in degrees 1 through 10, then the indicated last row. Assume
invertibility. The high rows give
$$
 [t^3]G_1=2a-2j,\quad [t^5]F_2=0,\quad [t^3]G_2=1/3-2m.           \tag{2}
$$

## 2. A real position in reciprocal coordinates

At one position put $v=1/u$, $x=vP$, $Y=a-x$,
$y=Y+vz$, $b_0=2a^2-b$, and define
$$
 D=1-4vx,\qquad B=Y+v b_0,\qquad
 J=(b_0+4xY-zD)/2,\qquad
 K=(2b_0Y+4xY^2-2zYD+v(b_0^2-z^2D))/4 .
$$
The notation $D,B,J,K$ in this section means respectively
$v^2D_u,vB_{\rm old},vJ_{\rm old},vK_{\rm old}$ in §2 of
QUARTIC-MARKS-44. Define
$[F_i,G_i]_j=[t^j]\big(vF_i+(1+av)G_i\big)$ and use $[F,G]_j$ for
the same operation on the pure parts. Write
$$
 \phi_3=[F,G]_3-J,\qquad\phi_2=[F,G]_2-K,
$$
$$
\begin{aligned}
 C_0&=[F_1,G_1]_3-hB-j-2x,\\
 C_1&=[F_1,G_1]_2-jB-J-h\phi_3,\\
 C_2&=[F_1,G_1]_1-j\phi_3-\phi_2,\\
 D_0&=[F_2,G_2]_3-m-h(2jv+1),\\
 D_1&=[F_2,G_2]_2-Bm-hC_0-vj^2-j-x,\\
 D_2&=[F_2,G_2]_1-jC_0-C_1-m\phi_3.
\end{aligned}
$$
The two requirements on $Y,z$ are the scaled lower errors
$$
 f=C_2-(b_0-z)C_0/2-yC_1=0,\qquad
 q=D_2-(b_0-z)D_0/2-yD_1=0.                                     \tag{3}
$$
For nonzero $v$ these are $v$ times the original errors since
$B_{\rm old}-yu=b_0-z$. They remain polynomial at $v=0$.

To see directly why this is a chart at zero, set
$$
 N=H+yt+K_1z_1+K_2z_2,\qquad
 C=2T+(b_0-z)t+E_1z_1+E_2z_2 .
$$
The required product before the old linear readouts is
$$
 \frac14\left((1+\sqrt D)N+vC\right)
          \left(C+\frac{4x}{1+\sqrt D}N\right)
           =xN^2+\tfrac12NC+\tfrac v4 C^2 .                       \tag{4}
$$
It gives $v$ times the old position product for $v\ne0$.
Here $C$ is a polynomial. Later the letter $C$ in $P=Au+C$
denotes a scalar. The use of $z_1,z_2$ simply changes the two low
linear inputs by an invertible real transformation.

In the unrestricted reciprocal chart take $v,x,y$ and the coefficient
of $t$ in $C$ independent, followed by the four low coefficients and
the six free readouts in $T,H,t,1,U,U^2$. The pure fourth slot sets
$y+v[t]C=a+vb_0-x$, precisely the displayed choice with $z=b_0-[t]C$.
The two next pure slots fix $\phi_3,\phi_2$ and the remaining pure
slots fix the $t,1$ readouts. For either pair $(J_0,J_1)=(C_0,C_1)$
or $(D_0,D_1)$ solve
$$
     K_i+v E_i=J_0,\qquad 2xK_i+E_i/2=J_1 .
$$
These are the coefficients in degrees three and two of the
corresponding layer of (4) after subtracting known terms.
The determinant is $D/2$. Degree one gives (3) and the two low
readouts match the constants. In particular there is no division
by a vanishing arm separation at $v=0$.

At $v=0$, by (2),
$$
 f_z=-2j,\qquad q_z=M=-1/3-2m .
$$
Take $M\ne0$. Then
$$
 \Phi(Y)=(f+2jq/M)(0,Y,0)
$$
is a cubic of leading coefficient $-11/3$. Indeed $q(0,Y,0)$
has degree at most two. The degree-three terms of $f(0,Y,0)$ are
$-Y^3$ from $K$ and $-8Y^3/3$ from $-YC_1$.
Each simple real root gives $z=-q(0,Y,0)/M$ and the two pivots
$\Phi'(Y),M$ are nonzero. The implicit function theorem gives a
real analytic position for all sufficiently small signed $v$.
Here $D>0$. The specialization in §6 verifies that the cubic
is generically square-free. Since it is odd in degree there is
always at least one real branch under the stated generic assumptions.

## 3. Secants and the nine output coordinates

Let $L(v,t)$ be the cubic layer of the completed product (4), after
the indicated readouts. Define
$$
 \mathcal C(A,B,C,D')=
 \frac{AD'+CB-2xAC-2vBD'}{1-4vx}.
$$
The coefficients of $L$ in decreasing order of $t$ follow from (4)
by collecting powers of $U$.
$$
\begin{aligned}
 [t^4]L={}&v(2\widehat g+2\lambda h^2),\\
 [t^3]L={}&2v\ell+\widehat g+g+2\alpha hmv+2\lambda h(2jv+1),\\
 [t^2]L={}&\ell+2xg+B\widehat g+\alpha(2jmv+m+D_0h)
                    +2\lambda(j^2v+j+x+C_0h),\\
 [t]L={}&B\ell+Jg+\phi_3\widehat g+\alpha(C_0m+D_0j+D_1)
                         +2\lambda(C_0j+C_1),\\
 [1]L={}&\phi_3\ell+\phi_2 g+
        \alpha\mathcal C(C_0,C_1,D_0,D_1)
        +\lambda\mathcal C(C_0,C_1,C_0,C_1).
\end{aligned}                                                       \tag{5}
$$
For the last row use $K_i=(J_0-2vJ_1)/D$ in the preceding solve.
Then the mixed contribution from two pairs is
$(AC-D K_iK_j)/(2v)=\mathcal C(A,B,C,D')$ for $v\ne0$ and
extends by the displayed regular formula. The other rows also
follow by multiplying (4) of QUARTIC-MARKS-44 by $v$.
In particular the same-branch secant only uses a degree-four
polynomial in $t$ at each mark.

Write $L(v,t)=\sum_{i\ge0} L_i(t)v^i$. Take its remainder
$A_0(t)+v A_1(t)$ under the rule $v^2=\sigma v-\pi$ for small
$\sigma,\pi$. This is analytic by convergent series division,
or by summing the two interpolants via a small complex circle
enclosing both roots. To first order,
$$
 A_0=L_0-\pi L_2+O(2),\qquad
 A_1=L_1+\sigma L_2-\pi L_3+O(2).                                 \tag{6}
$$
For distinct real roots use the two actual completed products
$\widehat V(v_i)$ and solve
$\widehat V(v_i)=\mathsf G+v_i(\mathsf F+a\mathsf G)$.
The lower layers already agree with these identities. The cubic
parts have $G_3=A_0,\ F_3=A_1-aA_0$. The resulting cubic layer is
$$
 W=(F-aG) A_0+G A_1+
       \alpha(F_1G_2+F_2G_1)+2\lambda F_1G_1+
       r(\widehat g t+\ell)+s g .                                \tag{7}
$$
Its ninth coefficient is four. Formula (6) gives the last two
derivative columns of (7) as $G L_2$ and $-(F-aG)L_2-G L_3$.
The first seven columns are ordinary derivatives of (7) at
$(\sigma,\pi)=(0,0)$ with the chosen root varied implicitly.
The exact determinant test of §6 proves invertibility for general
parameters on every branch. Thus (7) is a local diffeomorphism.

### Regularity in the full program

At a pair of distinct small real positions the map to
$(\sigma,\pi)$ has nonzero determinant $v_1-v_2$ up to sign.
It remains to check the other rows of the full chart. This is a
square system with the 11 shared and two sets of 14 coordinates of
QUARTIC-DIRECTIONS-44, using (4) in place of the old position
product. Consider a tangent vector preserving the pure, first,
second and leading cubic slots to first order. All the eliminations
remain valid for this vector, as can also be seen by using numbers
with a square-zero first-order increment.

The first two leading layer rows give the coefficients $-k/3,-n/3$
in $T$. The cubic leading slot gives $g=1+7kn/3$.
The parameters $k,n$ are recovered smoothly from $\alpha,\lambda$
since $k\ne0$. The pure $[t^{10}]$ row identifies the common
coefficient $a$ with $[t^4]G$. Pure division then fixes $e,F,r,s$.
The two eleven-row solves fix $F_i,G_i$ for $i=1,2$ and $j,m$.
The lower matching at each position has the pivots of (3) and (4)
and determines all its remaining entries. The same argument applies at
$v=0$ since the pure and leading
coefficient comparisons are polynomial there after clearing only
$v_1-v_2$, and the correction determinant is $D/2$.
Thus the tangent vector is determined by the nine indicated
increments. If it also preserves the nine lower cubic entries,
the inverse derivative in (7) makes all nine increments zero.
This proves rank 39. It applies to the nilpotent chart and hence,
by the physical lift of QUARTIC-DIRECTIONS-44, to sufficiently
close multiplication tables and coefficients with the same strict
guards.

## 4. Two simultaneous finite-position tests

For this section use the **original unscaled** notation
$u,P,y,B,D_u,J,K,c_i,d_i,\phi_i,f,q$ of §§2–3 of
QUARTIC-MARKS-44. Once $W$ and the shape are given, the twelve
linear rows of (6) there determine $F_3,G_3,\alpha,\lambda,\ell$.
Their determinant is assumed nonzero. The $[t^2]$ row then determines
an affine function $P=Au+C$ because its coefficient on $P$ is
$b_*\ne0$. For the reciprocal position the corresponding relation
after multiplication by $v$ is $x=A+Cv$. The constant
cubic requirement is
$$
 [1]V_u^{(3)}=\Lambda(u)=[1]\big(F_3+(a+u)G_3\big).
$$
For the analytic target (7), the recovered line $A+Cv$ is exactly
the remainder of $x(v)$ from §2 modulo $v^2-\sigma v+\pi$.
Likewise $v\Lambda(1/v)$ is the remainder of $[1]L(v,t)$.
This follows first for distinct real positions, then throughout
the small analytic parameter domain. At the origin in (6) the
values are
$$
         A=a-Y(0),\quad C=-Y'(0),\qquad
         \Lambda(u)=u[1]L_0+[1]L_1 .                              \tag{8}
$$

At fixed $u$ write $d_y=y-(a-A)$ so that
$$
 f=f_0+f_1 d_y+f_2 d_y^2,\qquad q=q_0+q_1 d_y,\qquad
                      f_2=-11D_u/12 .
$$
Let $L_{\rm old}$ denote the constant cubic entry predicted by
(4) of QUARTIC-MARKS-44. Its $d_y^2$ coefficient is
$D_u(g/4-8\lambda/9)$, since
$(uc_0-2c_1)/D_u$ has slope $-4/3$ in $y$.
Therefore
$$
 R_0+R_1d_y=D_u\big(L_{\rm old}-\Lambda-(11\lambda-9)f/33\big)
$$
is polynomial and affine in $d_y$. The two necessary equations after eliminating $d_y$ are
$$
 \begin{aligned}
 p(u)&=f_0q_1^2-f_1q_0q_1+f_2q_0^2=0,\\
 n(u)&=R_0q_1-R_1q_0=0 .
 \end{aligned}                                                      \tag{9}
$$
Both have degree at most five. In fact $f_0,q_0$ have degree at
most one, and $f_1,f_2,q_1$ at most two. At $d_y=0$, $J,K$ and
the $c_i,d_i$ are affine in $u$. For example
$$
 D_uc_0d_0-(u c_0-2c_1)(u d_0-2d_1)
    =-4P c_0d_0+2u(c_0d_1+c_1d_0)-4c_1d_1 .
$$
Thus $\deg R_0\le3$, and varying $d_y$ once gives $\deg R_1\le4$.
This proves the degree claim. No nonzero assumption on $q_1$ is
needed for necessity.

### Coincident leading arm coefficients

At a finite position a genuine product, modulo its six readouts,
can be written with arms
$$
 T+p_i H+b_i t+c_i' U+d_i' U^2,\qquad i=1,2 .
$$
Constants in an arm can be absorbed into the readouts.
Here $u=p_1+p_2,\ P=p_1p_2$. For distinct $p_i$ going back and
forth to the discriminant chart is invertible, up to arm order.
When $p_1=p_2$ the necessity of (9) still holds. Indeed derive
the tests for a *single* product, using its own pure and layer
coefficients as the desired ones. Its pure coefficient of degree
four minus $P$ gives $B$, its two next pure entries give
$\phi_3,\phi_2$ after subtracting $J,K$, and its actual constant
cubic is used in place of $\Lambda$. With these data (9) is
polynomial in the two arms, since $D_u$ has cleared the denominator
and elimination used no division by $q_1$. One can expand in any
fixed shift of $y$. The identities extend from $p_1\ne p_2$ by
polynomial continuity. This reasoning varies the outputs with
the arms before applying the identities to a solution. It does
not assume persistence of a solution for a fixed target. The
$[t^2]$ row recovering $P$ and the leading coefficient comparisons
are polynomial identities by the same argument.

## 5. Why changing nearby shapes cannot cross the fold

First, the missing case $k=0$ cannot give a regular solution under
the lower matrix hypothesis. Without dividing by $k$, the first
layer obeys that same eleven-row system with right hand side
proportional to $k$. Thus its two factor polynomials and the linear
layer of $T$ vanish when $k=0$. At a finite mark, the two coefficients
of $U$ in its arms then sum to zero by the degree-three row.
The degree-two row forces both to vanish unless $p_1=p_2$, and the
degree-one row does the same unless $b_1=b_2$. When the two pure
arms agree and their linear coefficients differ, scale half the
difference in their $U$ components by a parameter and the half
difference in $U^2$ by its reciprocal. The change in the product
is a multiple of $U^2$ since $U^4=0$ and the mixed term is fixed.
Its readout absorbs the change, giving a nonzero tangent kernel.
At $v=0$ use the low coordinates in the actual basis $U,U^2$.
The matrix with determinant $D/2$ already forces the two linear
coefficients to vanish. In the remaining cases all first-layer
coordinates, including readouts, vanish. The ten output rows
in that layer would then depend to first order on only nine
columns, namely three common and three per mark. This again
precludes regularity.

At $W_*,G_*$ the two polynomials (9) have degree at most three.
Indeed along the chosen branch the two original marked conditions
are exact, and the affine interpolations (8) are their first-order
jets in $v$. Equivalently, for two distinct small nonzero real marks
both reversed polynomials $v^5p(1/v),v^5n(1/v)$ are divisible by
$v^2-\sigma v+\pi$. The remainder coefficients are analytic in
the parameters and vanish on an open set, so divisibility persists
at the repeated root zero. The two finite cubics at that point have
nonzero Sylvester determinant by §6. Hence they have no common
finite root, real or complex.

Now suppose $W'\to W_*$, $G'\to G_*$ along regular solutions.
The lower and upper solves and the guard give continuous values
of $\alpha,\lambda,\ell,A,C$ and the coefficients of $\Lambda$.
The preceding paragraph rules out even one bounded subsequence
of finite positions. Thus both reciprocal positions tend to zero.
Each has $x=A+Cv$ and hence $Y\to Y(0)$. In (3) the second row is
affine in $z$ with coefficient tending to $M\ne0$. Consequently $z$
has the required limit and both positions lie on the same implicit
branch. The analytic inverse of (7) now forces the exact seven
parameters and unordered pair of roots of
$v^2-\sigma v+\pi$. Distinct real roots give exactly (1).
This sequential argument gives genuine neighborhoods, including
a neighborhood of the shape alone without any compactness assumption
on the arms. It also shows that crossing the fold while staying
among regular programs of this chart would require leaving that
neighborhood of shapes.

## 6. Exact nonvanishing checks

The [verification script](nil_secant44.py) uses only Python integers
and the standard library. The specialized values are
$$
       (a,b,c,d,\alpha,\lambda,\ell)=(-2,2,0,1,1,1,1).
$$
In the field of 127 elements one gets $e=-1$, lower determinant 30,
upper determinant 42, $M=100$, and
$$
          \Phi(Y)=117+124Y+71Y^2+81Y^3 .
$$
The upper matrix has columns for $F_3,G_3$ in ascending powers
followed by $\alpha,\lambda,\ell$. Its ten rows come from the
cubic output in ascending powers, followed by the two $[t^3]$
conditions in (6) of QUARTIC-MARKS-44.
The guard $1+77\lambda/9$ and $2b-3a^2$ are units here.
The following values use increasing order for finite cubic
coefficients and increasing target order $w_0,\ldots,w_8$.

| $Y$ | determinant of (7) | $p(u)$ | $n(u)$ | Sylvester determinant |
| ---: | ---: | --- | --- | ---: |
| 31 | 58 | 121, 62, 124, 72 | 5, 25, 66, 42 | 113 |
| 51 | 102 | 95, 61, 0, 87 | 88, 41, 28, 76 | 117 |
| 99 | 75 | 8, 102, 69, 95 | 27, 68, 3, 65 | 83 |

To obtain these calculations, carry a first differential in the
seven free parameters through pure division and the two lower
linear solves. At $v=0$ the equation $f+2jq/M$ has no $z$ term.
Use its derivative to lift the cubic root to the first differential
ring and then solve for $z$. In each positive degree of $v$ through
three, the same two pivots determine the next coefficients.
The script checks that both residual jets vanish including their
first differentials. It then forms (5)–(7). For (9) it evaluates at
six values of $u$ before interpolation and checks the last two
coefficients vanish. The Sylvester rows are the coefficients of
$p,up,u^2p,n,un,u^2n$.

All entries are rational functions on the simple cubic root cover.
The specialization has three distinct roots and every required
determinant is a unit at each of them. Thus the norms of these
determinants over the cubic algebra are nonzero rational functions
in characteristic zero, even if that algebra is reducible. Their
nonvanishing, the simple-root condition, and the displayed pivot
conditions hold simultaneously on a nonempty Zariski open set of
the seven parameters. This is the claimed genericity for **every**
root. In particular the real statement does not require all three
roots to be real. The argument uses finite arithmetic only for
nonvanishing. Real existence of a branch follows from the odd degree.

~~~text
python -B nil_secant44.py
~~~

See the [replay](nil-secant44-replay.txt).
