# Real six-product programs near a quartic composition

Let $t=X^4+aX^2+bX$ and remove the free readout
$E=\langle 1,X,X^2,t\rangle$. Write
$$
 H=t^8+\sum_{i=2}^7 a_i t^i,\qquad
 W=3t^6+p t^5+m t^4+w t^3+u t^2+v t+z .
$$

**Two regions with an unrestricted coefficient.** Fix a compact
range of $a,b$. There exists $\delta>0$ such that
$$
 \begin{gathered}
 Y=H+\theta X U_1(t)+\theta^2 X^2 U_2(t)+\theta^3 X^3 W \pmod E,\\
 0<|\theta|<\delta,\qquad |a_i|<\delta,\qquad
 U_i\in\langle t,\ldots,t^6\rangle,\quad \|U_i\|_\infty<\delta
 \end{gathered}                                                     \tag{1}
$$
admits a regular real B program whenever $(p,m,w,u,v)$ is within
$\delta$ in maximum norm of either row
$$
       (-1,100,1,0,1),\qquad (-1,100,1,51,50).
                                                                    \tag{2}
$$
**Every real $z$ is allowed with the same $\delta$.** Thus $Y_3$
can be freely prescribed after choosing the other coefficients. In
the second case the same assertion holds for an arbitrary fixed
bound on $\|U_2\|_\infty$, with $\delta$ allowed to depend on it,
using the union of the A closure and the regular B image.
All four free readouts are arbitrary. These are full-dimensional
regions when the range of $a,b$ has interior. Rows 30 and 29
determine $a,b$, row 28 determines $a_7$, and the coefficient
at $X^3t^6$ determines $3\theta^3$. The remaining entries are
independent in the quartic basis.

**Tangent directions at any composition.** Fix any $H$ with
$a_7=0$. For general real $(p,m,w,u,v,z)$ put
$$
                         \rho=p^2+12(m-2a_6).
$$
If $\rho<0$, then
$$
    H+\epsilon\big(XU_1(t)+X^2U_2(t)+X^3W\big)\pmod E                \tag{3}
$$
has at least two distinct regular B inverses for all sufficiently
small $\epsilon\ne0$ of either sign. Here the $U_i$ are arbitrary
in $\langle t,\ldots,t^7\rangle$, with the size restriction uniform
on compact sets of these polynomials. The proof also allows small
perturbations of $H$ and the normalized directions. Generality in
this paper permits exclusion of a proper algebraic subset.

For $\rho>0$ we give a test in degrees 34 and six. In the limiting
equations with a common first-order scale the possible missing $z$
values are in a single bounded interval, as stated in §4. At $H=t^8$
both B and C fail that test in the first row of (2) with $z=1$
and in the second row throughout $20\le z\le10000$.
The B solutions of (1) use mixed products of two larger layers.
This separates two limiting tests within B. Failure of the first
test gives no failure of density at degree 32.

For the related [third-order contact calculation](QUARTIC-CONTACT-32.md)
the first layer is retained throughout. The [A calculation](NEGATIVE-A-32.md)
also gives eight regular witnesses at the first row of (2) with
$z=1$, using the same nonzero first layer principle.

## 1. Common first-order scale

Use the [ordered six-product charts](../degree32/function-field-abc/J15/README.md)
with pure parts
$$
 \begin{gathered}
   D=t^2+dt+e,\qquad M=t^3+c t^2+f t+g,\qquad
   N=qt^2+nt+k,\qquad V=v_1t+j,\\
   {\rm B}:\quad D(M^2-N^2+\beta)+V(M+N),\\
   {\rm C}:\quad D(M^2-N^2+\alpha D+V)+\beta M .
 \end{gathered}                                                     \tag{4}
$$
In C set $k=0$ by absorbing the change of $N^2$ into
$\alpha D+V$. Use the six pure equations in degrees seven down to
two to match $H$. For the third layer use increments of $D,M,N,V$
equal to $1,t+\ell,q,0$, respectively. The resulting polynomial
variation of (4) must equal $W$. The constant 1 in the increment of
$D$ follows from the leading third-layer row, whose pivot is 3.

Here is the lift. Add terms in $\epsilon X^i$ for $i=1,2,3$.
Products of the small basis vectors vanish in the limiting
multiplication table as $\epsilon\to0$. In each of layers one and
two the $D,M$ increments have degrees at most one and two, the
$N$ increment is $q$ times the $D$ increment plus an independent
constant, and $V$ has one independent constant. The third layer
has the form above. Indeed denote the two linear leading terms
of the lower $D$ increments by $k_1,k_2$, the two quadratic
leading terms of the lower $M$ increments by $m_1,m_2$, and the
last $D$ increment by $g_*$. At nonzero scale the coefficient of
$t$ in the last $M$ increment is
$$
               g_*+\epsilon(k_1m_2+k_2m_1-2k_1k_2).
$$
This is the degree-seven relation of the ordered charts expanded
in the quartic basis. The fourth-product pivot divided by
$\epsilon$ tends to $g_*=1$. The construction of
[J14 §2](../degree32/function-field-abc/J14/README.md) for the
octic and twelve applies. It uses no division by the fifth
coefficient of the octic.

Both lower layers use the same seven-column linearization.
With $T,G$ the derivatives of (4) under changes in $D$ (moving
$N$ with slope $q$) and in $M$ respectively, the columns are
$$
 T,\ tT,\ G,\ tG,\ t^2G,\ \partial_N Y,\ \partial_V Y
$$
in rows $1,\ldots,7$. At a simple solution of the pure and third
equations with this matrix nonsingular we can match arbitrary
lower layers. The derivative in the 27 unknowns is block triangular
with invertible diagonal blocks. The implicit function theorem gives
genuine regular programs of (3) for small nonzero scale. Distinct
simple solutions persist separately. The same proof works in the
basis $\theta X,\theta^2 X^2,\theta^3X^3$ if the first-layer target
is zero and its source entries are set to zero at the limit. The
matrix is then block triangular in the order first, pure and third,
second, as in [A-THIRD §3](../degree32/function-field-abc/DIRECT-MF-19/A-THIRD.md).

## 2. Reduction to a conic

Write $L=3d+p$, $Q=2q$, $h(d)=3d^2+2pd-4(m-2a_6)$.
Both charts give
$$
 \begin{split}
 Q^2&=h(d),\qquad L^2-3Q^2=\rho,\\
 L e&=-4a_5+3a_6(d-p)+5d^3/2-dm-dp^2/2+mp+2w .                \tag{5}
 \end{split}
$$
We define the other tests by small polynomial operations.
The [exact script](quartic_conic32.py) verifies the eliminations.

In B put $P=M+N=t^3+A t^2+B t+C$, so $B$ here is a scalar.
Let $J=[H/P]_+$ and $K=[J/D]_+$, with polynomial parts at
infinity. Then
$$
   M-N=K,\quad V=J-DK,\quad
   \beta=a_2-[t^2]PJ,\quad q=A+d/2 .
$$
The pure equations are precisely these monic divisions. The
third-layer output is
$$
 {\cal U}=P\{K+(t+r-2q)D\}+(t+r)J+\beta,\qquad r=\ell+q.
$$
The rows five through three of $\mathcal U-W$ give $r=A+(d+p)/2$
and (5). Use $A=(Q-d)/2$. Substituting $e$ into rows two through
zero leaves polynomials because each $e$ coefficient has a factor
$L$. Row two gives $QC$ polynomial in the other variables, and the
coefficient of $C$ in row one is divisible by $Q$. Call row one
and $Q$ times row zero after substituting $C$ and reducing modulo
$Q^2-h$ respectively $f,g$, reusing these two letters locally.
Then
$$
    f=(L/2)B^2+b_1 B+c_1,\qquad
    g=-Q B^3+b_2 B^2+c_2 B+d_2,\qquad
    f_v=-1,\quad f_z=g_v=0,\quad g_z=-Q .                     \tag{6}
$$
These equations remain necessary at $Q=0$ when $L\ne0$,
since they follow by substituting the actual product $QC$. Away
from $LQ=0$ they suffice.

In C the pure equations successively solve $c,f,g,\alpha,v_1,j$
from (4), with constant nonzero pivots. The third-layer variation is
$$
 {\cal V}=M^2-N^2+2\alpha D+V-QDN+(t+\ell)(2DM+\beta).
$$
The rows five through three give $\ell=p/2$ and (5).
Put $T_i=[t^i]\bigl(\mathcal V-W\bigr)$. After using (5),
$T_0-eT_2$ solves for $\beta$ with slope $L/2$, and
$T_2$ is monic quadratic in $n$, independent of $\beta$.
The remaining equation is
$$
 F=-4L(T_1-dT_2)=0 .
$$
This is a sextic in $d$ with leading coefficient $-19$ independent
of $Q,n,\beta,z$. A real $d$ with $h>0,L\ne0,F=0$ works if
$D_C=L^2\operatorname{disc}_n T_2>0$.

The two charts are related by two identities. Put
$\Delta_B=\operatorname{disc}_B f$ and let $H_1$ be the coefficient
of $B$ in the remainder of $(L/2)^2g$ modulo $f$. Then
$$
 D_C=4\Delta_B-2F,\qquad 8H_1=-L^3 E_0-QF .                       \tag{7}
$$
Here $\Delta_B$ is independent of the sign of $Q$ and $E_0$ is a
polynomial independent of $Q,v,z$. The script obtains $E_0$ from
the even part of $H_1$. In particular a root of $F$ in the allowed
interior gives a C solution whenever $\Delta_B>0$ there.

## 3. Regularity and counts for fixed H

For B use the degree $(2,3)$ homogeneous resultant
$$
 {\cal R}(d,Q)=\operatorname{Res}_B(f,g)=R_0(d)+Q R_1(d)
                      \pmod{Q^2-h(d)} .
$$
Assign weights 1 to $d,Q,p$, 2 to $B,m$, then $3,4,5,6$ to
$w,u,v,z$, and $8-i$ to $a_i$. The weights of $f,g$ are 5 and 7.
Consequently the resultant has weight $3\cdot5+2\cdot7-6\cdot2=17$.
Setting all labels to zero and $d=1,Q=\pm\sqrt3$ gives
$$
 {\cal R}=\frac{-465+266Q}{256}<0,\qquad
 \Delta_B=\frac7{16},\qquad H_1=\frac{-54+19Q}{8}<0 .            \tag{8}
$$
Hence on both ends $Q/d\to\pm\sqrt3$ the resultant has a pole
of order 17, with sign opposite to $d$. On $L^2-3Q^2=\rho\ne0$
the coordinate $L+\sqrt3 Q$ identifies the complex affine conic
with the punctured line. The resultant has 34 zeros counting
multiplicity. Equivalently $R_0^2-hR_1^2$ has degree 34.

Here are the exclusions for general labels, with $H$ held fixed.

* At $L=0$ the actual equation (5) is excluded by $w$. In B
  the resultant on that fiber also does not vanish generically.
  Indeed $Q\ne0$, and the coefficient of $B$ in $f$ has slope
  one in $w$. For each of the finitely many roots of $f$ the
  equation $g=0$ determines $z$. No common root at infinity
  is possible since the cubic coefficient is nonzero.
* At $Q=0$ we have $L\ne0$. The reduced $g$ has degree at most one
  in $B$ there and is nonzero for general $u$. In fact its slope
  is $-L(d^4+8dw+16u)/16$ when $H=t^8$, and the coefficient
  of $u$ in that slope stays $-L$ for any $H$ by the weights.
  Since $v$ translates $f$, the resultant is generically nonzero.
  In C, $F_v=4L$ excludes $Q=0$. At $L=0$ the polynomial $F$
  has a nonzero constant coefficient of $w^2$ by (7) and the
  weights, so it is also generically nonzero.
* At $LQ\ne0$ the simple-root condition for $f$ at a common
  root holds generically. With $p,m,w,u$ fixed, one may vary a
  point on the conic, then the double root determines $v$ and
  $g=0$ determines $z$. Similarly $H_1=0$ determines $v$ by (7)
  and $g=0$ at a root of $f$ determines $z$. These two exceptional
  subsets have dimension at most one in the $(v,z)$ plane.
  Otherwise a common root is unique and is real for real data.
* For fixed $H$, the pure and third coefficient maps to
  $(p,m,w,u,v,z)$ are polynomial maps of six parameters. These
  are $(A,B,C,d,e,\ell)$ in B and $(q,n,\beta,d,e,\ell)$ in C
  after the pure eliminations. They are dominant by the nonzero
  counts on the conic and the sextic construction above. Thus the
  preimages of general labels are regular in characteristic zero.
  The lower-layer determinant in §1 is also nonzero at all those
  points. Indeed its highest weighted part comes from $H=t^8$
  by scaling the monic ingredients according to their degrees.
  At that $H$ the first five parameters in each list all equal
  to one give determinants $352$ and $167/2$, respectively.
  A proper algebraic subset in the source cannot cover general
  labels of the same dimension.

Thus each B resultant zero contributes exactly one simple root.
In detail, the simple $B$ root of $f$ is a local parameter
elimination and the second factor of the resultant is nonzero.
The derivative of the remaining equation along the conic is
nonzero by regularity. In C each of six sextic roots contributes
two $Q$ choices and two $n$ choices. The sextic and quadratic
roots are simple by the triangular pivots and regularity. Hence
the complex counts are **34 and 24** for these limiting systems.
They are not counts of the full degree-32 maps.

## 4. Real tests and one interval

If $\rho<0$ then on each sign of $Q$ the coordinate $d$ runs
through the real line. By (8) each sign gives an odd number of
real B solutions for general labels. This proves (3).

If $\rho>0$, there are two branches given by the signs of $L$,
each parametrized by $Q\in\mathbb R$. For general labels
**both** limiting systems lack real solutions exactly when
$$
 \begin{gathered}
       L \mathcal R(d,Q)<0\quad\text{everywhere on the real conic},\\
       F(d)<0\quad\text{whenever }h(d)\ge0 .                       \tag{9}
 \end{gathered}
$$
Indeed on a branch the first inequality holds at both ends by
(8). If it fails anywhere there is a B root. If it holds
throughout, $f$ has two distinct real roots at every point.
For a double root or a conjugate pair the product of their $g$
values is nonnegative, contradicting
$\mathcal R=(L/2)^3g(B_-)g(B_+)$. Thus $\Delta_B>0$, so that
every allowed root of $F$ gives real C solutions by (7).
Since $F$ is negative at both infinities and its roots at
$h=0$ are excluded, this proves (9).

Fix all labels except $z$. The second test in (9) is independent
of $z$. In the first, for every point with $Q\ne0$, the two
$g$ values must have opposite signs. They are affine in $z$
with the **same** nonzero slope $-Q$, so this restricts $z$
to a bounded open interval or the empty set. At $Q=0$ there
is no $z$ dependence. Intersecting all tests gives an interval,
open by (8) uniformly for bounded $z$ and compactness of the
rest of the conic. These strict tests imply absence even without
genericity, since $L\ne0$ and the eliminations are necessary
at $Q=0$. The converse for nongeneric specializations is unnecessary. The strict interval itself is defined without deleting
exceptional labels.

## 5. A genuine separation between limiting equations

Take $H=t^8$ and either row of (2). Then $h=3d^2-2d-400$
is strictly negative at $L=0$. In both rows the exact script
isolates six real roots of $F$, all strictly inside $h<0$.
The B norm polynomial $R_0^2-hR_1^2$ has no real root in
the first row at $z=1$, and in the second at each of
$z=20,10000$. Thus (9) holds there and, by the interval argument,
in the second row for **all** $20\le z\le10000$. No $Q=0$
solution was dropped. A solution of (6) there forces the
homogeneous resultant to vanish even when the degree of $g$
drops. Both strict tests persist on a neighborhood of the
corresponding compact sets.

For the second row at $z=1/8$ the B norm is irreducible over
the rationals of degree 34 with four real roots, all with $h>0$.
It is coprime to $LhR_1$. Recover $Q=-R_0/R_1$, then $B$ by
the linear remainder with slope $H_1$. All conjugate points have
nonzero $H_1$ and nonzero transverse determinant. For an exact
check use the reduction modulo 13
$$
          (d,Q,A,B,C,e)=(10,6,11,10,2,2).
$$
Here $R_1$ is a unit, $H_1=12$, and the transverse determinant
is 7. Each rational function used in that reduction has unit
denominator. Irreducibility and the nonzero leading coefficient
modulo 13 transfer nonvanishing to all characteristic-zero roots.
Their simplicity gives regularity. This proves the B test at
$z=1/8$ including its lower layers.

## 6. Why B covers both full lines in (1)

Use the limiting ring $\mathbb R[t,y]/(y^4)$ with $y=\theta X$.
At nonzero scale the relation is
$y^4=\theta^4 t-a\theta^2y^2-b\theta^3 y$, so the table
converges uniformly on the indicated compact range. For this
step take $H=t^8$ and $U_1=U_2=0$. The output is $t^8+y^3 W$.
In the B chart allow a **nonzero** first layer. We use
[the fifteen equations](../degree32/function-field-abc/DIRECT-MF-19/CUBIC-COVER.md)
with all six terms of $W$ present. To specify the calculation,
write
$$
 \begin{aligned}
  P&=t^3+A t^2+B t+C+y(i+jt-kt^2/2)\\
   &\quad +y^2(l+m't-nt^2/2)+y^3(r+(g-3kn)t),\\
  D&=t^2+dt+e+y(v'+kt)+y^2(w'+nt)+y^3g,\qquad q=A+d/2 .
 \end{aligned}
$$
The script orders the unknowns as
$(A,B,C,d,e,i,j,k,l,m',n,v',w',g,r)$.
Do the divisions $Y=PJ+R$, $J=DK+V$ with respect to $t$.
Set $\beta=R_{02}$, with subscripts ordered by $y,t$.
Require $P-K-2qD,V,R-\beta D$ to lie in
$\langle 1,t,y,y^2\rangle$. This gives the fifteen residuals
specified in the cited page. Lower terms of $W$ do not change
the two leading carries or the pivot $1+10kn$ of the fourth
product.

For clarity about the lift, before elimination let the two
quadratic coefficients of the lower layers of $P$ be independent.
The leading pure equation of $P-K-2qD$ solves for $q$, and the
two lower-layer quadratic slots give $-k/2,-n/2$. The seventh
physical row fixes the third-layer linear slot to $g-3kn$.
The four allowed slots of $P-K-2qD$ give the independent lower
part of $2N$. The four allowed slots of $V$ and one $\beta$
give the other readouts. These twelve eliminations from the full
27 variables have constant nonzero pivots. This is also the
[physical division argument](../degree32/function-field-abc/DIRECT-MF-19/CUBIC-LIFT.md)
at the limiting table. Thus invertibility on the fifteen rows
suffices for the full derivative. A simple real solution with
$1+10kn\ne0$ gives a regular real six-product B inverse at every
sufficiently small nonzero scale and for nearby normalized data.

### Compactifying both real lines

In the limiting ring, replacing $t,y$ by
$\lambda t,|\lambda|^{2/3}y$ and dividing by $\lambda^8$
divides the six labels by $\lambda,\ldots,\lambda^6$.
This preserves regularity and the guard, including for negative
$\lambda$. The negative sign is only a formal reflection of
the limiting variable. Put
$$
 b_1=1/10,\quad b_2=1,\quad b_3=-1/1000,\quad
 b_4=u/10^4,\quad b_5=-v/10^5 .
$$
For each row use the following four compact arcs. Each tuple lists
the six transformed labels.
$$
 \begin{array}{c|l|c}
     \text{mode and sign}&\text{labels}&\text{range}\\ \hline
     0,+ &(b_1,\ldots,b_5,s)&0\le s\le1\\
     0,- &(b_1,\ldots,b_5,-s)&0\le s\le1/8\\
     1,+ &(b_1s,\ldots,b_5s^5,1)&0\le s\le1\\
     1,- &(b_1s,\ldots,b_5s^5,-1)&0\le s\le3/2 .
 \end{array}
$$
Use $\lambda=-10$ for mode zero and $\lambda=-10/s$ for
mode one. These cover the real $z$ axis because $(3/2)^6>8$.
At $s=0$ in mode one the limiting labels are also certified.

The [tube calculation](quartic_lines32.py) verifies all four
arcs for each row. Different intervals may use different real
solutions. For a physical target set $L_*=|\lambda|$, rescale
$X=L_*^{1/4}\widehat X$, and divide the output by $L_*^8$.
Then
$$
 \widehat t=t/L_*,\quad \widehat\theta=\theta L_*^{-5/12},\qquad
 \widehat a=a L_*^{-1/2},\quad \widehat b=b L_*^{-3/4}.
$$
The six labels are divided by $L_*^j$ rather than signed powers.
Undo the formal reflection on each limiting solution before
lifting. The perturbations from $a_j,U_{1,j},U_{2,j}$ carry
powers $j-8,j-22/3,j-20/3$ of $L_*$, respectively. All these
exponents are negative in (1). The six-label perturbations other
than $z$ shrink too. The implicit function theorem and a finite
subcover of the compact arcs therefore supply the same positive
$\delta$ for every $z$, including arbitrarily fast divergence as
$\theta\to0$. Inverse dilation recovers (1).

### Verification of a closed interval

The [integer data](quartic-lines32.json) list mode, sign, $u,v$,
endpoints in units $2^{-16}$ and fifteen approximate center
coordinates in units $10^{-14}$. The script checks consecutive
endpoints. It maps each interval affinely from $[-1,1]$ with
variable $h$ and prescribed labels $y(h)$. Write $f(x,y)$ for
the residual vector. In the following computation $y$ denotes
the label vector, separate from the ring variable above.

Four Newton steps at $h=0$ propose $x_0$ and a midpoint inverse
$B_0$. Starting at $x_0$ add coefficients to a degree-18 polynomial
$x(h)$ by taking the negative midpoint of $[h^k]B_0f(x(h),y(h))$
using the preceding terms. Form the complete polynomial Jacobian
$J(h)=f_x(x(h),y(h))$ by forward differentiation. Use a matrix
polynomial $B(h)$ of degree five, taking $B_k$ from the negative
midpoint of $\sum_{i=1}^k B_{k-i}J_i B_0$. No inverse or truncated
equation is accepted on this basis alone.

For a polynomial matrix let $|\!|\cdot|\!|$ denote the sum of
maximum row-sum norms of its coefficients. For a vector polynomial
let $r_f$ be the maximum, over rows, of the sums of absolute
coefficients. Use $r=2^{-36}$ and $M=|\!|B|\!|$. On
$\|x-x(h)\|_\infty\le r$ let $C$ bound the largest sum of absolute
second derivatives in any residual row. To compute it, majorize
each center polynomial by its sum of absolute coefficients plus
$r$ and a formal variable, and each label by its sum of absolute
coefficients. Replace subtraction by addition and take all
constant multipliers in absolute value. Twice the quadratic
coefficient in the formal variable bounds the desired sum by
the product rule.

Using 160-bit balls the script checks
$$
       |\!|I-BJ|\!| + M C r + M r_f/r <1 .
$$
The complete degrees of the polynomials in this test are retained.
At each $h$, the map $x\mapsto x-B(h)f(x,y(h))$ is therefore a
contraction into the ball. Its derivative bound also proves that
$B(h)$ and the true derivative are invertible there. The script
checks $k\ne0$ and $1+10kn\ne0$ on the entire tube. The first
condition verifies that this solution uses a nonzero first layer.
In 52 intervals the displayed bound is below $0.849$, and the
absolute values of $k$ and of the guard exceed $0.25$ and $0.18$
respectively in the scaled equations.

## 7. Arbitrarily bounded second layer in the second row

At $H=t^8$ and $U_1=0$ the
[A equations](../degree32/function-field-abc/DIRECT-MF-19/A-THIRD.md)
apply to every $U_2$ in (1). In the notation of that page use
$j=1/2,g=0$ and positive scale one. For $(p,m,w,u,v)$ in
the second row of (2) the three residuals of (3) there vanish,
$m_0=-1$, and the third-block determinant in variables $j,g,t_0$
is $236523/16$ with the last row multiplied by $-m_0$ and the
first two in left-minus-right order. The two transverse blocks
have determinant
$$
       \det\begin{pmatrix}-2&-3/2\\-1&z-7/8\end{pmatrix}
                    =\tfrac14-2z .
$$
The matrix here is evaluated at zero second layer. The determinant
is independent of that layer by the cited triangular calculation.
The first block can be set to zero and the second solved affinely
for every given $U_2$. The [script](quartic_conic32.py) recomputes
the two derivatives and the third determinant. Hence for every
$z\ne1/8$ there is a simple limiting A root satisfying the
[closed-image condition](../degree32/function-field-abc/DIRECT-MF-19/H-RANK.md).
At $z=1/8$ take any of the four real B roots in §5 and apply
the last paragraph of §1. The specified A root is singular there.
This makes no assertion about other A roots at that value.

For the A lift with $t=X^4+aX^2+bX$, the basis is
$1,y,y^2,y^3$ with $y=\theta X$. The change to the actual
seven rows of [A-LIFT §2](../degree32/function-field-abc/DIRECT-MF-19/A-LIFT.md)
uses only these basis powers, the absence of a constant term in
$t$, and the top two centered slots. In particular the pure
coefficients can be perturbed. To see the scale explicitly,
the two transverse coordinates of a triple there multiply by
$\theta^2,\theta$ respectively and its third coordinate by
$\theta^3$. The proportionality condition and
$2B A_* = m_0 P_*$ acquire the same factors on the two sides.
The simple-root continuation therefore gives interior in the
full closure, including for perturbed first-layer targets.

The lift is uniform on compact $z,U_2$ sets by finite covering.
For $|z|\to\infty$ take $L_*=|z|^{1/6}$ in §6. Every allowed
$U_2$ now tends to zero after normalization, and the normalized
$z$ is either sign of one. These limits are covered by mode
one at zero. This proves the final assertion of (1).

## Reproduction

Run the scripts with assertions enabled. The first needs SymPy
and the other two need python-flint. In [the direct check](quartic_raw32.py)
all 52 centers are substituted into the full 27 output rows and
the 27 by 27 derivative determinants are checked away from zero.
This checks the elimination at the proposed centers. The interval
argument supplies the exact roots along the lines. See the
[recorded output](quartic-conic32-replay.txt).

~~~sh
python -B quartic_conic32.py
python -B quartic_lines32.py
python -B quartic_raw32.py
~~~

These are classical calculations and interval certificates.
They do not settle the other limiting directions or the full
real closure problem.
