# Two necessary inequalities at square centers for six products

We combine [the quartic windows](QUARTIC-WINDOWS-32.md) with
[the square labels](SQUARE-ZERO-32.md). The conclusions below
are stable under limits of failed tests. In particular, if a
limit violates one of the necessary conditions, then throughout a
neighborhood, at each fixed center, general directions have regular
six-product lifts.

## 1. Labels and quantifiers

In the algebra $U^4=0$, write
$$
 \begin{aligned}
 P(l)&=l^4+Al^2+Bl+D,\\
 S&=P(l)+U^3(3l^2/2+bl+c),\\
 R&=U^3(wl^3+xl^2+yl+z).
 \end{aligned}
$$
Discarding the free readouts from $S^2+R$, the pure and cubic-layer
labels in QUARTIC-WINDOWS-32 are
$$
 \begin{aligned}
 (y_6,y_5,y_4,y_3,y_2)&=(2A,2B,A^2+2D,2AB,2AD+B^2),\\
 (p,m,w_{\rm B},h,j,k)&=(2b,2c+3A,w+2Ab+3B,\\
 &\qquad x+2Ac+2Bb+3D,y+2Bc+2Db,z+2Dc),\\
 L&=3d+2b,\qquad \mu=2c-A+b^2/3,\\
 q^2&=L^2/12-\mu=3d^2/4+bd+A-2c .
 \end{aligned}                                                    \tag{1}
$$
In particular the pure labels in slots three and one differ.
The free pure terms are $2BDl+D^2$. At scale $t>0$, multiply
$A,B,D$ by $t^2,t^3,t^4$ and $b,c,w,x,y,z$ by $t,t^2,\ldots,t^6$
respectively. This is just the substitution $l'=tl$, $U'=t^{2/3}U$
with output multiplier $t^8$.

Call a tuple of the nine labels a **miss** if both simplified
systems (1) of QUARTIC-WINDOWS-32 have no real solution. In the
following the hypothesis is membership in the **closure of the
misses**, taken in the full nine-dimensional space. In particular
any of the equalities or sign conditions below need only hold at the
limit. By §§1–2 of the cited paper we necessarily have $\mu\ge0$.
At every exterior $L\ne0$, $L^2>12\mu$, we have
$$
 \begin{gathered}
 \Delta\ge0,\quad \Phi\le0,\qquad
 T=\frac{S_{\rm B}}{|q|}+\frac{\Phi}{2|L|^3}\ge0,\qquad
                      |K-k|\le\sqrt\Delta\,T .                  \tag{2}
 \end{gathered}
$$
Here $S_{\rm B}$ denotes the polynomial S of the window test,
unrelated to the square root. These are closed consequences at each
fixed exterior point by continuity. The first two signs continue
to finite turns by taking limits from the exterior.

If any necessary condition fails, all tuples in some neighborhood
have a real B or C solution. At **each** fixed center in this
neighborhood the map in (1) between the six direction labels and
the cubic-layer labels is triangular invertible. Section 3 of
QUARTIC-WINDOWS-32 gives regularity for all these solutions outside
a proper algebraic subset of the direction labels. Its physical
argument applies with the first-layer variables zero at the limit.
At each such regular direction the implicit function theorem gives
a neighborhood in center, normalized target and table, and true
programs for all sufficiently small nonzero physical scales.
The radius can depend on the regular direction. This argument
imposes no common radius at the discarded singular directions.

## 2. A constant shift of the square root

Suppose $D>0$ and $A=B=b=w=x=y=0$. Then necessarily
$$
 \boxed{
    c>0,\qquad r=D/c^2\le1/7,\qquad
    \frac z{c^3}+2r\ \ge\
    \frac{28-9r-(28+33r)\sqrt{1-3r}}{27}>0 .}                     \tag{3}
$$
Indeed $\mu=2c$ and
$$
 \Delta=\frac{d^2}{16}(7d^4-40cd^2+64c^2-48D).
$$
For $c=0$ this is negative at small nonzero d. For $c>0$ the point
$d^2=20c/7$ is exterior since $20/7>8/3$ and gives $r\le1/7$.
At $d^2=4c$ the lower endpoint $K-\sqrt\Delta\,T$ divided by
$c^3$ is the right side of (3). Positivity follows from
$$
      (28-9r)^2-(28+33r)^2(1-3r)=27r^2(168+121r).
$$
For an actual miss $r<1/7$ and the endpoint inequality is strict.

## 3. A one-sided condition on the cubic remainder

Suppose now that $A=B=D=b=0$ and
$$
                       w,y\ge0,\qquad wy\ge2x^2 .                \tag{4}
$$
Then $c\ge0$ and **$z\ge0$**. If $c=0$ we must have
$w=x=y=z=0$. For $c>0$ normalize to $c=1/4$ with
$t=1/(2\sqrt c)$, using the rescaled labels below. With $\kappa$
from QUARTIC-WINDOWS-32 §4, necessarily
$$
 \boxed{
   \frac{w^4+x^2+y^2}{52}\le z\le\frac{\kappa}{8}-\frac{w+y}{36},
 \qquad
 0\le w<1/21,\quad 0\le y<1/200,\quad |x|<1/90 .}              \tag{5}
$$
The bound on $z$ is strict on the left unless $w=x=y=0$.
In that symmetric case the exact open interval of misses is
$0<z<\kappa/8$.

To handle $c=0$ first, $\Phi\le0$ for all $d\ne0$ and
$\Phi(0)=8w^2$. Thus $w=0$ and then $x=0$ by (4).
The linear term $12dy$ in $\Phi$ forces $y=0$.
Both endpoints in (2) tend to zero as $d\to0$ by homogeneity,
which proves $z=0$.

### 3.1. The negative turn

Take $c=1/4$ and $a_0=\sqrt{2/3}$. At $d=-a_0$ the two turn
conditions give
$$
 \begin{aligned}
 0&\le\Delta=1/54+w^2+2x-2a_0w/3-6a_0y,\\
 0&\ge\Phi-2\Delta=-17/9+14a_0w-12x+6w^2 .
 \end{aligned}
$$
By (4), $2x-6a_0y\le w/(12a_0)$, so
$w^2-13a_0w/24+1/54\ge0$. This quadratic is negative at both
$1/21$ and $1/3$. If $w\ge1/3$ the second turn inequality forces
$x\ge w(w/2+2/5)$. On this range $2x-12a_0x^2/w$ is decreasing.
Putting $v=w/2+2/5$ gives
$$
      \Delta\le1/54+w^2+2wv-12(4/5)wv^2<0 .
$$
The final polynomial has strictly negative coefficients in
$w-1/3$. Hence $w<1/21$. Now $2x\le4w/9+9y/8$ in the first
turn condition gives $y<1/200$. The bound on $x$ follows by (4).

### 3.2. The exterior coordinates

For either sign of $d$, put
$$
  u=2|q/d|,\quad a=(u^2-1)/2=1-1/d^2,\quad
  W=w/d^3,\quad X=x/d^4,\quad Y=y/d^5 .
$$
The exterior corresponds to $0<u<\sqrt3$. Define
$$
 \begin{aligned}
 N&=1+2a+4a^2+(8-16a)W+48X+96Y+16W^2,\\
 S_*&=(1+a)^2+2W+4X,\\
 P_*&=-10-8a-a^2-(20+2a)W-12X+12Y+8W^2,\\
 K_*&=7+18a+33a^2+4a^3+(42-84a)W+(252+72a)X+360Y\\
 &\qquad +(72-48a)W^2+288WY+64W^3,\qquad
 T_*=27 S_*+2uP_* .
 \end{aligned}                                                     \tag{6}
$$
These are $16\Delta/d^6$, $8S_{\rm B}/d^4$, $\Phi/d^6$ and
$432K/d^6$ respectively for the first four entries. Equation (2)
now requires $N,T_*\ge0$ and
$$
 \frac{d^6}{432}\left(K_*-\sqrt N\,T_*/u\right)
 \le z\le
 \frac{d^6}{432}\left(K_*+\sqrt N\,T_*/u\right).                   \tag{7}
$$

### 3.3. A tilted lower test

Choose $d\ge1$ by $u=1+2W$. This is unique since
$\sqrt{3-2/d^2}$ is strictly increasing and $1+2w/d^3$
is nonincreasing. Equivalently $d^2=(1-2W-2W^2)^{-1}$.
The function $W(1-2W-2W^2)^{-3/2}$ is increasing and exceeds
$1/21$ at $W=1/24$. Thus
$$
 0\le W<1/24,\quad |X|<1/90,\quad 0\le Y<1/200,\qquad WY\ge2X^2 .
$$
After this substitution $0<K_*<16$ by (6). In detail its
coefficients in $W,X,Y$ are positive, its value at the three
upper bounds is below 16, and the lower test at
$X=-1/90,Y=0$ is positive.

The exact polynomial inequality we use is
$$
     R_*=\frac{(uK_*)^2-NT_*^2}{1728}
            \ \ge\ \frac{W^4+X^2+Y^2}{4}.                       \tag{8}
$$
Here are the details including a small univariate certificate.
Expand the left side after $u=1+2W$ to define ten polynomials
of $W$ by
$$
 R_*=pW^4+q_0W^2X+rWY+(v+d_0X)X^2+
                   (e+fX+gY)XY+(h+iY)Y^2 .
$$
Set $p'=p-1/4$, $a'=2r+v-1/4$, $h'=h+i/200-1/4$.
All eleven entries below are positive on $0\le W\le1/24$.
$$
 \begin{gathered}
 p',\quad r,\quad -d_0,\quad -f,\quad -g,\quad -i,\quad h',
 \quad e+f/90+g/200,\\
 4p'(a'+d_0/90)-q_0^2,\quad
 4p'h'a'-h'q_0^2-p'e^2,\quad
 2f(e-f/90)-4h'd_0 .
 \end{gathered}                                                     \tag{9}
$$
The [script](square_windows32.py) verifies this by writing
each polynomial on the indicated interval in its own degree
Bernstein basis. For $\sum_{k=0}^n c_k W^k$ the $j$th control
is $\sum_{k=0}^j c_k\binom jk/(24^k\binom nk)$. The integer parts
of a thousand times the smallest controls in (9), in order, are
$$
  87,\ 3500,\ 186777,\ 492000,\ 240000,\ 32000,\ 55590,\ 21200,\
  1168,\ 47064,\ 9713760 .
$$

Subtract the claimed lower bound from $R_*$ and use $WY\ge2X^2$.
For $X\ge0$ the mixed term in $XY$ is nonnegative and the remaining
quadratic in $W^2,X$ is positive definite by the ninth entry of
(9). For $X\le0$ replace the mixed coefficient by $e+fX$, increasing
it and therefore lowering the expression. The quadratic in
$W^2,X,Y$ is positive definite if
$$
       4p'h'(a'+d_0X)-h'q_0^2-p'(e+fX)^2>0 .
$$
This holds at $X=0$ by the tenth entry. Its derivative in X is
negative on $[-1/90,0]$ by the last entry. This proves (8).

Using $uK_*\ge\sqrt N\,T_*$ from (8), rationalizing the left
endpoint of (7) gives
$$
 z\ \ge\ \frac{4d^6R_*}{u(uK_*+\sqrt N\,T_*)}
      \ \ge\ \frac{d^6(W^4+X^2+Y^2)}{2u^2K_*}.
$$
Now $u\le13/12$, $K_*<16$ and $d^6<4/3$ imply the lower bound
in (5).

### 3.4. Reflection at the symmetric upper minimum

Choose $d<0$ so $u=u_*$, the minimizer from §4 of
QUARTIC-WINDOWS-32. Only $1/2<u_*<3/5$ is needed for the
following estimates. Here $8/11\le d^2\le25/33$ and
$-3/8\le a\le-8/25$. Write $W=-W_0$, $Y=-Y_0$, so that
$$
 0\le W_0\le1/12,\qquad 0\le Y_0\le1/80,\qquad W_0Y_0\ge2X^2 .
$$
Denote the values at $W=X=Y=0$ by $N_0,K_0,T_0$ with subscripts
in place of stars. By (6) and $48X-96Y_0\le3W_0$, one has
$N\le N_0$. Moreover $N_0=1-u^2+u^4$ gives
$1\le\sqrt{N_0}/u\le2$. Writing $X_+=\max(X,0)$, direct bounds give
$$
 \begin{aligned}
 K_*-K_0&\le(-68+90/12+288/80)W_0+230X_+-360Y_0,\\
 T_*-T_0&\le-29W_0+96X_+ .
 \end{aligned}
$$
For the second inequality the $W_0$ coefficient before the square
term is $-54+(40+4a)u$, and the square term is $16uW_0^2$.
Since $T_*\ge0$ we may replace $\sqrt N$ by $\sqrt{N_0}$ for
the upper test. Relative to $K_0+\sqrt{N_0}T_0/u$, the increase is
at most
$$
 -85W_0+422X_+-360Y_0\le-20W_0-17Y_0 ,
$$
using $422^2<8\cdot65\cdot343$ and (4). The symmetric upper test
in (7) equals $\kappa/8$ because the symmetric $m$ is $1/2$.
Finally $20|d|^3,17|d|>12$, proving the upper bound in (5).

## 4. Intersecting the small-parameter endpoint condition

Consider $w\ge0$, $y>0$, $z>0$ under (4), still normalized to
$c=1/4$. The two endpoint conditions
$$
 \mathcal P(s)=3/16-s/16-xs^2/2-3zs^3=0,\qquad s=w/(16y)
$$
are **compatible** with a simultaneous miss. For an exact
rational example take
$$
      w=1/100,\qquad x=0,\qquad y=1/4000,\qquad z=1/1500 .
$$
Here $s=5/2$, $wy>2x^2$, and the script checks the miss by the
degree-34 and sextic tests of QUARTIC-WINDOWS-32. Under the
normalization in §3 the variable $s$ is multiplied by $4c$ if
one starts with an arbitrary positive $c$.

A necessary interval for a simultaneous limit of misses satisfying
these endpoint conditions is
$$
   \boxed{\quad s_*<s<7/2,\qquad 3-s_*=6\kappa s_*^3,\quad s_*>0.\quad}
                                                                    \tag{10}
$$
Indeed $w>0$ and
$$
 z=\frac{3-s}{48s^3}-\frac{x}{6s},\qquad |x|\le\frac{w}{\sqrt{32s}} .
$$
If $0<s\le7/5$, even using $|x|\le1/90$ gives
$z>0.076/8$, contrary to (5). For $s>7/5$ the absolute value
of $x/(6s)$ is at most $w/(24\sqrt2\,s^{3/2})<w/36$.
The upper bound in (5) gives $3-s<6\kappa s^3$.

For $7/2\le s\le16$, positivity of $z$ would require
$1-3/s<\sqrt{2s}/21$. The reverse strict inequality holds at both
endpoints and hence throughout by concavity of
$1-3/s-\sqrt{2s}/21$ on this interval. For $s\ge16$ let
$a=w\sqrt s>0$. Then
$$
       \frac z{w^4}
       \le\frac{-13/16+\sqrt2\,a}{48a^4}
       \le\frac9{1024}(16/13)^3<\frac1{52},
$$
contradicting (5). This proves (10).

The lower endpoint is sharp as an infimum. Fix any $s_*<s<3$ and
take $x=0$, $y=w/(16s)$, $z=(3-s)/(48s^3)$ with sufficiently
small $w>0$. At $w=0$ the symmetric gap is strict and persists
in a neighborhood by QUARTIC-WINDOWS-32 §4. Thus all these choices
give actual misses. The equation $\mathcal P(s)=0$ concerns an
endpoint of the A calculation. It gives no exclusion of the
remaining A solutions.

## 5. A finite exceptional set in the last coordinate for B

Here is a more precise regularity statement for cases detected by
the exterior B test alone. Fix **all** labels but $z$ in (1).
For all but finitely many $z$, every exterior real B solution gives
a regular lift.

Indeed use the curve $q^2=L^2/12-\mu$, $Z^2=\Delta$ where
$Z=F_b$ in QUARTIC-WINDOWS-32. On $LqZ\ne0$ the pure and third
equations eliminate with nonzero pivots up to the final equation
$$
       k=K-\left(\frac{S_{\rm B}}q+\frac{\Phi}{2L^3}\right)Z .
$$
Every irreducible curve component over the complex numbers has
points over infinity on its projective completion, since the
projection to $d$ is finite with finite fibers. At each such point
$q/d\to\pm\sqrt3/2$ and $Z/d^3\to\pm\sqrt7/4$. The leading
coefficient of order six on the right is nonzero for all sign
choices by the strict comparison at infinity in §2 of the window
paper. Thus the right side is nonconstant on each component.
Its derivative in the local coordinate $d$ is nonzero away from
a finite set. The excluded exterior points $Z=0$ are also finite.

The transverse determinant $J_1$ of that paper has weight 11.
After division by $d^{11}$ its leading value comes from $d=1$
with all lower-weight target coefficients fixed at zero except the
output constant $k$, which is irrelevant for reconstructing the
gates after $q,Z$ are chosen. The replay checks that the product
of the values for the four choices of signs is
$-8482489/78732$. Thus $J_1$ is a nonzero rational function on
each component, with only finitely many exterior zeros.
Projecting all the exceptions to $k=z+2Dc$ proves the assertion.
This vertical statement uses existence in B at an exterior point.
For a solution obtained only by the C test, the general-direction
statement in §1 still applies.

## Replay

Use Python 3.12, SymPy 1.14 and python-flint 0.9. Run
`python -B square_windows32.py` with assertions enabled in the
same directory as [quartic_windows32.py](quartic_windows32.py).
The [transcript](square-windows32-replay.txt) records the checks.
All inequalities are for the two specified limits. A simultaneous
miss of these tests gives no failure of six-product density.
