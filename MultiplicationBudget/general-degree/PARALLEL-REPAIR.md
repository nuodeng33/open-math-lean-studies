# Exact preservation of the lower factor in two real products

This is a simultaneous result at a **prescribed** four-product space.
It applies before choosing the last product. Take $H,L,T,V,U$ and
$\mathcal B$ as in [MARKED-CURVE](MARKED-CURVE.md), with $S=X^2$.
Write $u=H_6-2L_2$, $v=H_5-2L_1$ and $h=\mathrm{res}(H/L)\ne0$.
All data are real. Set
$$
       D=\langle LS,LX,X^3\rangle,\qquad
       D'=\langle HS,HX,LS,LX,X^3\rangle .
$$
Let $F,G\in V^2$ be **arbitrary** monic polynomials of degrees
24 and 20, respectively.

**Theorem.**

1. Two real products of degree 24 can always supply $G$ exactly
   and $F+E$ for some $E\in D'$, using old linear combinations
   freely. The choices can be made real analytic over the data.
   Any such prescribed pair $F,G$ can be supplied exactly with
   three parallel products. This cost is sharp in the worst case.
2. Under two explicit generic inequalities in §3, the two products
   can instead supply $G$ exactly and $F+E$ with $E\in D$.
   Their pencil positions can have **any sufficiently large
   separation**. No restriction is placed on the three low entries
   of $G$. The third product for the correction now needs only the
   first two gates and has degree at most six.
3. For **every** centered monic $Y$ of degree 44 there are weak
   data $Y=FG+E_0$, $E_0\in V$, satisfying the inequalities in
   part 2. Thus, keeping $G$ and $E_0$ fixed, a real seven-product
   program has output $Y+GE$ with $E\in D$. All rows 27 through
   44 agree and the full error has the specified three-dimensional
   form. On this construction the error is unbounded as the
   separation grows. No same-degree approximation follows from it.

The simultaneous lifting statement concerns two prescribed classes,
even when neither has a real single-product representative. For the
original problem one must achieve $E=0$ on **some** weak data, or
meet the same-degree closure criterion. See [the sign test for
a second position](SECOND-POSITION.md).

## 1. A regular zero of a product map

Let $\mu:U\times U\to\mathbb R^6$ give the $\mathcal B$ coordinates
of a product modulo $V$. Its diagonal is
$$
 q(a,b,c,d)=(a^2,2ac,2ad,2bc-ub^2,2bd-vb^2,2cd-hb^2).
$$
Here the ordered basis of $U$ is $H,L,S,X$ and that of the six
classes is $H^2,HS,HX,LS,LX,X^3$. Every vector in $\mathbb R^6$
is a single real value of $\mu$, even with the first operand's
$H$ coefficient set to one. Indeed $\mu(H,L)=0$. At this pair
hold the first operand's $H$ coefficient and the second operand's
$L$ coefficient fixed. The six derivative columns, up to a permutation,
are
$$
                    H^2,\ HS,\ HX,\ L^2,\ LS,\ LX .
$$
The fourth is $-u LS-v LX-h X^3$ modulo $V$, giving invertibility.
Thus the image contains a neighborhood of zero. Divide the second
operand by the positive input scaling used to reach that neighborhood.

Here is a uniform analytic version, applicable to any bilinear map
with such a regular zero. In the six variations $s$ the equation
after inverting the derivative is $s+B(s,s)=\epsilon k$, with
$B$ symmetric bilinear and $k$ the transformed target.
Put $b=1+\|B\|_F^2$, $a=1+\|k\|_2^2$ and
$\epsilon=1/(8ab)$. The right hand side of
$s=\epsilon k-B(s,s)$ maps the closed ball of radius $1/(4b)$
strictly inside itself and has Lipschitz constant at most $1/2$
there. This uses $\|B\|_F\le b$ and $\|k\|_2\le a$.
The unique fixed point is real analytic in the data by the
implicit function theorem. The chosen radius is continuous and
the fixed point is interior, so the local analytic choices agree.
Rescale the second operand as above. An alternative explicit
two-square-root construction and a description of the general
fiber are in [POLAR-CUBIC](POLAR-CUBIC.md).

## 2. Lifting the entire lower factor

Use the unique coordinates modulo $V$
$$
       F=T^2+TP+M,\qquad G=TW+N,
       \qquad P,W\in U,\qquad W=(1,f,g,j),
$$
with $M,N$ on $\mathcal B$. This follows from
[PENCIL-44](PENCIL-44.md). Write $C=T+P/2$. Choose $A,B\in U$
by §1 such that
$$
                AB\equiv CW-G\pmod V,\qquad A_H=1 .
$$
Put $b=B_H$, $\alpha=P_H^2/4-M_1$, with one-based indices.
Choose $s^2=1+b^2+\alpha^2$ and
$t^2=(s^2-\alpha)/(1-b^2/s^2)$, taking both roots positive.
Use the two products
$$
           P_\pm=(C\pm tW)^2-(s A\pm t B/s)^2 .                  \tag{1}
$$
Each difference of squares is one product of real available inputs.
Their difference divided by $4t$ gives $CW-AB\equiv G$.
Their mean is $C^2-s^2 A^2+t^2(W^2-B^2/s^2)$.
It has exactly the required $T$ entries and the discrepancy in
the $H^2$ coordinate is
$\alpha-s^2+t^2(1-b^2/s^2)=0$. All old terms can be corrected
independently by free readout. This proves the first assertion.
One further application of §1 supplies any discrepancy modulo
$V$, using only old inputs.

For sharpness take $L=X^4$, $H=X^8+X^6+X^3$ and
$$
               F=T^2-(H^2+X^3)/4,\qquad G=TH-LX/4 .
$$
A monic representative of a degree-24 product in this plane
would require $q(a,b,c,d)=(t^2+1,0,0,0,t,1)$ by completing
the square as in §3. Then $a\ne0$ forces $c=d=0$. The fourth
row forces $b=0$ and the last row is impossible. The degree-20
direction would require a product $(T+B)H$ modulo $V$,
since the $T$-cross entries force the other operand to be $H$
modulo constants. But $BH$ for $B\in U$ cannot supply $-LX/4$.
Thus there is no single-product direction at all. In any
two-gate extension supplying the plane, even allowing successive
gates, the first gate would have to supply such a direction.

## 3. Preserving all three additional square coordinates

Write the square test for $F+tG$ as
$$
  q(P+tW)-4(M+tN)=
     \big(p(t),A(t),B(t),x(t),y(t),z(t)\big),\quad
      p=t^2+p_1t+p_0,\quad
      D(t)=(A(t),B(t))=d t^2+e t+i .
$$
Here $D(t)$ denotes a two-vector, distinct from the space $D$ of
allowed discrepancies. In this section individual symbols such
as $A$ are the displayed entries. We have $d=(2g,2j)$.
A real product representative is obtained by choosing an input
difference $Z$ with this square, the two inputs being
$T+(P+tW\pm Z)/2$. At any $p(t)>0$ the first three conditions
simply give
$$
          Z=\left(\sqrt p,\,s\sqrt p,\,
                       \frac{A}{2\sqrt p},\,\frac{B}{2\sqrt p}\right)
$$
for an unknown real $s$. Let $U_0=(u,v)$ and put
$$
 \begin{aligned}
    J(t)&=\frac{A(t)B(t)/(2p(t))-z(t)}h
            = f^2 t^2+\eta t+O(1),\\
    C(t)&=(x(t),y(t))+U_0 J(t)
            = f d t^2+k t+O(1).
 \end{aligned}                                                     \tag{2}
$$
The expansions use the top coefficient $q(W)$.
The discrepancy of the square vector in the last three rows is
$$
    \big(s D(t)-C(t)+U_0[J(t)-p(t)s^2],\ h[J(t)-p(t)s^2]\big).       \tag{3}
$$
In particular **the same discrepancy at two different positions**
means the same correction $E$ to $F$ at both. The correction
coefficients are $-1/4$ times (3). The difference of the two
product representatives then gives $G$ exactly modulo $V$.

Our two generic conditions are
$$
           \det(d,e)\ne0,\qquad
           k=\lambda e+\beta d,\quad \lambda\ne f.                 \tag{4}
$$
The decomposition in (4) is unique. For fixed $P,W,M$ with
$d\ne0$, the middle entries of $N$ can prescribe $e$ and $k$
independently, giving nonemptiness. Replacing $F$ by $F+cG$
merely translates the position. It changes $e$ by $2cd$ and
$k$ by $2cfd$, preserving both conditions.

Take positions $t_\pm=m\pm R$ with $m$ bounded, $R$ large and
positive. Subscripts denote evaluation at these positions. Solve
$$
               D_+s_+-D_-s_-= C_+-C_- .                           \tag{5}
$$
This is a linear system in two unknowns. In the variable $w=1/R$,
put $s_\pm=l\pm w b$. Divide (5) by $2R$ to obtain
$$
       (2md+e)l+\big(d+w^2 D(m)\big)b
            =2m f d+k+O(w^2).
$$
The right hand side is analytic in $m,w^2$ near $w=0$, by
polynomial division in (2) and the symmetric difference of the
proper rational parts. The columns are independent at zero.
Hence $l,b$ are analytic in $m,w^2$ there, with values
$$
                  l=\lambda,\qquad b=2m(f-\lambda)+\beta
                  \quad\text{at }w=0 .
$$
The last requirement for equality in (3) is
$$
   \frac{p_+s_+^2-p_-s_-^2-J_++J_-}{2R}=0 .
$$
It too is analytic in $m,w^2$. Its limiting left side is
$$
 \begin{aligned}
 (2m+p_1)\lambda^2+2\lambda\big(2m(f-\lambda)+\beta\big)
                    -2mf^2-\eta
      =-2(\lambda-f)^2 m +p_1\lambda^2+2\lambda\beta-\eta .         \tag{6}
 \end{aligned}
$$
By (4) this has a unique simple real zero. The implicit function
theorem supplies the required midpoint for every sufficiently
large $R$. Both $p_\pm$ are positive and both input pairs are
real. Subtraction and an old readout give $G$ and $F+E$.

The error is explicit. In the order $LS,LX,X^3$,
$$
        \lim_{R\to\infty}\frac{-4E}{R^2}
           =(\lambda-f)\big(d-(\lambda+f)U_0,\ -h(\lambda+f)\big). \tag{7}
$$
It cannot vanish under (4). If the last coordinate vanished,
then $\lambda+f=0$ and the first two would give $d=0$.
For an exact third correction, any
$E=c LS+d' LX+e' X^3$ with $(c,d')\ne(0,0)$ is
$(L+aS+bX)(cS+d'X)$ modulo $V$, choosing
$a d'+b c=e'$. For $c=d'=0$ use $e' S X$.

## 4. Targets and verification

Use [ONE-DIRECTION](ONE-DIRECTION.md) to obtain weak data for
an arbitrary centered monic real $Y$ after a small weighted
dilation. Test (4) in the entire box of that proof, using the
product $A$ there in place of $F$ by translation and old readout.
The [local check](parallel_repair.py) proves
$$
        -0.006<\det(d,e)<-0.004,\qquad
                      -0.11<\lambda-f<-0.10 .
$$
Thus §3 applies. Undo the dilation on the two positions and
on the actual circuit. A scalar change of input with normalization
of the monic factors preserves both the space $D$ in its restored
frame and exact equality of the lower factor. Position differences
scale by a fixed positive constant (their weight is four), so the
entire assertion for sufficiently large separations persists.
Equation (7) and injectivity of multiplication by $G$ prove the
escape statement. [Verification log](parallel-repair-replay.txt).
