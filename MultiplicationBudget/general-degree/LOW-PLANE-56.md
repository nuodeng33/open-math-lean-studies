# All directions on the three lowest active rows of degree 56

Work in the eight-product history numbered **56** in
[EIGHT-FLAGS](EIGHT-FLAGS.md). This is the word
$$
                 4.1,\quad5.5,\quad10.4,\quad
                      14.14,\quad14.14:24,\quad28.28
$$
after the quadratic and quartic. Here are two regular real
programs at $X^{56}+X^3$. Their free fourth-degree readout
has opposite cubic slopes. Their free fifth-degree readout
has positive cubic slope in both cases.

**Theorem.** Fix the centered monic polynomial $Y$ at degree 56.
Let $R=\max_{j=3,4,5}|Y_j|^{1/(56-j)}$. This one history has
a regular real program whenever
$$
      R>0,\qquad |Y_j|\le 2^{-100}(R/64)^{56-j}
                                    \quad(6\le j\le54).
$$
The low quadratic readout is arbitrary. In particular every
$X^{56}+\Pi_5$ is attainable. At the origin use just the monomial
chain with the same pivots, subtracting the earlier 28 from a
second 28 to form the 24. This strengthens the
[two-coordinate exterior](QUARTIC-56.md) by leaving the fifth
coefficient free as well. The estimates have different constants.

## 1. Parameterization by 55 ordinary real coefficients

Use $z_0,\ldots,z_{54}$ and write $[i]_W$ for the linear
combination of an ordered list beginning at $z_i$.
Put $t=z_0,u=z_1,a=z_2$, and set
$$
 \begin{gathered}
 Q=X^4+tX^3,\quad L=X^5+uX^3,\quad U=(L,Q,X^2,X),\\
 H=X^{10}-tX^9+(2u-t^2-a(a+t))X^8+[3]_{(X^7,X^6,X^3)},\\
 T=(H+[6]_U)(Q+[10]_{(X^2,X)}),\qquad V=(H,U),\\
 M=T+[12]_V,\quad R=H+[17]_U,\quad
 N=[21]_V,\quad K=[26]_V,\quad \kappa=z_{31},\\
 A=M^2-N^2+\kappa(R^2-K^2),\qquad B=MR-NK,\\
 W=(B,T,V,1),\qquad W_+=(B,T,V),\\
 F=A+[32]_W,\qquad G=A+[40]_{W_+},\qquad
                         Y=FG+[47]_W .                            \tag{1}
 \end{gathered}
$$
Lists inside lists are expanded. The absence of degree 13
in $T$ is automatic from the ninth entry of $H$. Hence the
output is always centered and monic of degree 56.

The first two products give $X^2,Q$ since
$Q=X^2(X^2+tX)$. For the third, multiply
$(Q+(u+t^2)X^2)(X-t)$ and correct its quadratic term.
For the fourth use
$$
      (L+aQ+bX^2+cX)(L+a'Q+b'X^2+c'X),\qquad a'=-t-a .
$$
Put $v=u+at$, $v'=u+a't$. In the two factors the cubic
coefficients are $v,v'$. The ninth and eighth entries are
$$
   a+a'=-t,\qquad v+v'+aa'=2u-t^2-a(a+t).
$$
Row seven gives $b+b'=z_3-av'-a'v$. Choose the
difference by
$$
                      b'-b-(a'-a)(u+t^2)=1 .
$$
Row six gives $c+c'=z_4-ab'-a'b-vv'$. Under
$c\mapsto c+s,\ c'\mapsto c'-s$ the change modulo
$\langle1,X,X^2,Q,L\rangle$ is exactly $sX^3$, since
$XQ=L+tQ-(u+t^2)X^3$. This fixes row three after reduction.
All remaining corrections are freely available. These choices
give a polynomial reconstruction without any guard.

Gate five is $T$. For $\kappa>0$ use gates six and seven
$$
                  (M\pm\sqrt\kappa R)^2-(N\pm\sqrt\kappa K)^2 ,
$$
each computed as the product of the sum and difference of
the indicated two operands. Their half sum and their
difference divided by $4\sqrt\kappa$ are $A,B$. Thus gate
eight can form $FG$. All the final readouts in (1) are
available. The basis vectors $L,Q$ in $W$ have readout
indices 50 and 51. Changing these by $a_5,a_4$ changes
exactly the last three relevant coefficients by
$$
         (\Delta Y_5,\Delta Y_4,\Delta Y_3)
                        =(a_5,a_4,u a_5+t a_4).                   \tag{2}
$$

## 2. Exact verification on two boxes

Run [low_plane_56.py](low_plane_56.py) with python-flint and
assertions enabled, beside [the two integer rows](low-plane-56-seeds.txt).
See [the replay](low-plane-56-replay.txt). The script first
checks gates 1-4 and the two product identities at gates 6-7
as exact polynomial identities over the rationals. It uses
the same formula for $H_8$ in the symbolic check and the
coefficient map tested below.

Divide the integers by $10^{17}$ to obtain proposals, then use four midpoint Newton
steps with 320-bit balls. The final dyadic center $z_*$ is
tested with radius $r=2^{-72}$ in maximum norm. If $\Phi$
is the list of coefficients at degrees 0 through 54 in (1)
minus the prescribed center, and $P$ is the midpoint inverse
of its derivative at $z_*$, the checks give
$$
       \|P\|_\infty<2^{14},\qquad
       \|P\Phi(z_*)\|_\infty<r/8,\qquad
       \sup\|I-PD\Phi\|_\infty<1/8                                \tag{3}
$$
on each entire box. To differentiate in one coordinate add
$X^{64}$ to it and read the coefficient block with offset 64.
The ordinary degree bound 56 means no higher order in the
perturbation can contribute to that block.

Every point in either box has all coordinates bounded by
six, $\kappa>1/2,\ z_{32}-z_{40}>1,\ 2a+t\ne0$ and the
following strict bounds:
$$
 \begin{array}{c|cc}
 &100t&100u\\\hline
 +&(26,27)&(95,96)\\
 -&(-17,-16)&(17,18)
 \end{array}
$$
The map $z\mapsto z-P\Phi(z)$ is a strict contraction into
the box, and the derivative of $\Phi$ is invertible there.
These same conclusions hold under any centered monic target
change of maximum norm at most $2^{-100}$ on all free rows:
the derivative does not change and the center step increases
by at most $2^{-86}<r/8$. Thus both programs extend as
regular local real analytic inverses. In particular no
assumed convergence of the initial floating search is used.

## 3. Application to an arbitrary high block

Here is a direct use of both signs. Fix arbitrary real
$Y_{54},\ldots,Y_6$. For normalized low coordinates
$(a,b,c)$ with $\max(|a|,|b|,|c|)=1$, first take the
higher active rows zero. At least one branch has $t b\le0$.
Choose that branch and solve
$$
          \lambda^{53}+t b\lambda+u a\lambda^2-c=0 .               \tag{4}
$$
For $c\ne0$ a root of the sign of $c$ exists by continuity.
At that root, writing $p$ for the left side of (4),
$$
            \lambda p'(\lambda)
                          =51\lambda^{53}-tb\lambda+2c ,
$$
so the derivative is positive. For $c=0,b\ne0$ take
$tb<0$, and the signs at zero on its two sides give a
nonzero root on each half-line. The same derivative test
works there. When $b=c=0$ solve $\lambda^{51}=-u a$.
This too gives a nonzero simple root.

For the actual large output triple write
$(Y_5,Y_4,Y_3)=(R^{51}a,R^{52}b,R^{53}c)$, $R>0$.
Use the inverse from 搂2 with active rows $6,\ldots,54$
set to $Y_j/(R\lambda)^{56-j}$, retaining its original
rows at 3,4,5. Now $t,u$ in (4) are the corresponding
analytic functions of these small high entries. The equation
still has a nonzero solution near the original one by the
implicit function theorem in $\lambda$ at $1/R=0$.
Indeed (4) is exactly the needed equation after dilating
the polynomial by $(R\lambda)^{56}Y(X/(R\lambda))$ and
using (2) for the fifth and fourth entries. The low rows
at $0,1,2$ are arbitrary independent readouts.

The local solutions are analytic on neighborhoods of the
normalized triples, with $R$ held fixed for the local
inversion. Compactness of their unit boundary gives a finite
subcover and a common sufficient lower bound for $R$. Thus
for any fixed high block all sufficiently large weighted low
triples are actual regular outputs of this single history.
The bound is uniform on compact sets of high blocks. At
each point the construction produces a local right inverse
on the full centered monic target by varying the triple and
the high entries together. To see regularity in the original
coordinates of (1), each normalized parameter can be rescaled
by the power given by its degree deficit in the displayed
monic products, including weight zero on the $H$ coefficient
of $K$. The readout changes are in the same coordinates.
Differentiation of the local right inverse gives full rank.

## 4. Uniform constants and convex exceptions

For the explicit theorem take $R>0$ as above and put
$(a,b,c)=(Y_5/R^{51},Y_4/R^{52},Y_3/R^{53})$. Let
$\lambda=\delta v$ with $\delta=\pm1$ and $1/64\le v\le 2$.
The required scaled high entries in §3 then lie throughout in
the verified boxes. With the sign of the chosen center making
$t b\le0$, consider
$$
      g(v)=v^{53}+t(v)b v+\delta u(v)a v^2-\delta c .
$$
The actual $t(v),u(v)$ include the higher entries. Their derivatives
obey $|v t'|,|v u'|<2^{-79}$ by (3), since the inverse norm is
at most $2^{15}$ and the logarithmic derivatives of the higher
entries are bounded by $50\cdot2^{-100}$ in maximum norm.

If $|c|\ge2^{-10}$, take $\delta=\operatorname{sgn}(c)$.
Then $g(1/64)<0<g(2)$. At any zero,
$$
 v g'=51v^{53}-t b v+2\delta c+v^2 t'b+\delta v^3 u'a>0.
$$
If $|c|<2^{-10}$ take $\delta a\le0$. Now $|a|=1$ or $|b|=1$,
so $g(1/2)<0<g(2)$ since $u>0.17,\ |t|>0.16$.
At any zero in this smaller interval
$v^{53}\ge0.16/4-2^{-10}$ and the same derivative is positive.
This proves the quantitative bound with a nonzero simple root
in every case.

At fixed high entries let $K_{56}$ be the section of the full
closure of **this history**. All prelimit readout planes (2)
are available. Through a limiting point one still obtains a
full affine plane by taking a subsequence of plane directions
in the compact Grassmannian and approximating vectors of the
limiting plane. Hence any connected component of its complement
is convex, by staying on one strict side of each such plane.
The theorem makes each component bounded. The gap for all
histories is contained in this complement. Convexity of its
three-dimensional components does not follow from this inclusion.

For proposals only, the numerical search fixed the half
difference between the two $B$ coefficients in $F,G$ at one,
letting row 3 be read off after matching the other rows.
A nonzero cubic value was normalized to one by its signed
real $53$rd root. Neither restriction is part of (1) or
of the proof by (3).
