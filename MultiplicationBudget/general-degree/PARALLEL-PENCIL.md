# A real pencil test for two parallel products and a final product

Fix the available space V before the three products. It contains
$1,X$ and has maximum degree d. The first two new products are
parallel, meaning that all four input lines come from V. The final
product and the readout may use everything then available.
Write $P_i=\mathbb R[X]_{\le i}$, $W=\{f\in V:f(0)=0\}$.
Let $V^2$ denote the linear span of products of elements of V.
We consider a target of degree $r>3d$ and divide by its nonzero
leading coefficient to get a monic polynomial Y.

All congruences below are modulo vector spaces. Write $[C]$ for
the class of a polynomial C modulo V. Call a nonzero projective
direction in $V^2/V$ attainable if it has a representative that is
a single real product from V. Equivalently $C\equiv FG\pmod V$
for some $F,G\in W$, with any nonzero scalar absorbed in F.
In a basis w of W the equivalent matrix test is
$$
 w(X)^\top M w(X)\equiv C\pmod V,\qquad
 M=M^\top,\qquad \iota_+(M),\iota_-(M)\le1 .                       \tag{1}
$$
A product is a difference of two squares and conversely.
A real two-dimensional vector subspace of the quotient
can be supplied by the two parallel gates exactly when its projective
line contains two distinct attainable real directions. Call this
the pencil test. An arbitrary invertible real change of basis of
the two-dimensional space reparametrizes the same pencil by an
invertible real projective map.

## 1. Two alternatives for the final inputs

**Independent classes.** Choose a monic $C\in V^2$ of degree c, with
$d<c\le2d$ and $d<r-c\le c$. Set
$$
              B=[Y/C]_+,\qquad E=Y-CB,                              \tag{2}
$$
by polynomial division. Require $E\in V$ and $B\in V^2$.
If $[C],[B]$ are independent and pass the pencil test, then Y is
attainable. Conversely these tests capture every realization for
which the final input classes modulo V are independent.

Indeed the highest degree of the readout before the last gate is at
most $2d$. Since $r>3d$, both last inputs must have degrees greater
than d, and their degrees add to r. Normalize each to monic degree
and absorb the output scalar. The readout on the two parallel products
can be written $\beta C_0+\gamma B_0+E_0$ with $E_0\in V$, where
$C_0,B_0$ are the normalized inputs, since their two classes span
the same plane as those products. Now
$$
  C_0 B_0+\beta C_0+\gamma B_0+E_0
           =(C_0+\gamma)(B_0+\beta)+E_0-\beta\gamma .
$$
Ordering the two degrees gives C and B. Their classes have not changed
and the remainder has degree at most $d<c$, so the quotient in (2)
is exact. In the reverse direction take any products giving two
attainable directions in the pencil. They generate precisely
$V+\langle C,B\rangle$, so the last gate may multiply C by B and
the old space may supply E. No assertion that either C or B by itself
is a product is needed.

**Dependent classes.** Both final classes are nonzero. If dependent,
they force equal degrees $e=r/2>d$ and agree after monic normalization.
Thus r must be even and $e\le2d$. Put
$$
 s=2d-e,\qquad H=[\sqrt Y]_{>s},
$$
using the monic formal Laurent root at infinity and keeping only the
indicated powers. Take $R=H+L\in V^2$, $L\in P_s$, and $D\in W$.
Form
$$
                     T=R^2-D^2-Y.                                  \tag{3}
$$
Require $T\in V^2$. If $[R],[T]$ are independent use the pencil test
on this pair. If dependent require $R$ to be in V plus a sum of two
real products from V. Equivalently use (1) for R with both inertia
bounds enlarged to two.

To see necessity take the mean R and half-difference D of the final
inputs. Then $D\in V$ and its constant can be dropped by changing
only the old readout, since its square changes by an element of V.
The final readout is in the space after the parallel gates, so T also
belongs to that space. We have $\deg(R^2-Y)\le2d$ and hence
$\deg(R-\sqrt Y)\le2d-e$ by division by the Laurent sum $R+\sqrt Y$.
This proves the asserted truncation. Conversely if the classes are
independent a successful pencil gives the same space with R and T
available. If dependent, any two products furnishing R also furnish T.
In either case use $(R-D)(R+D)-T$. This includes redundant earlier
directions. For $e=2d$ one may set $R=[\sqrt Y]_+$ outright as any
constant shift changes T only by a multiple of R and a constant.

These alternatives cover the entire parallel architecture in the stated
range. If one requires **particular** degrees or additional guards on the
two parallel gates, impose them on the chosen distinct directions and
their product representatives. In the dependent case of the second test,
one must likewise check the requested types of the products furnishing R.
The unrestricted inertia-two condition alone does not enforce such types.

## 2. Monic equal-degree pencils

Suppose the old space has a monic top member Q of degree d and set
$V^- = V\cap P_{d-1}$, $S=V^-\cap W$. Suppose that the two requested
parallel products must both have degree $2d$. For any two-dimensional
plane of classes containing a degree-$2d$ member choose an affine pencil
$$
                  C+tT,\qquad \deg C=2d,\quad C\ \text{monic},
                      \quad d>\!0,\quad \deg T<2d.                   \tag{4}
$$
The two classes of C and T are independent. Normalize each higher
product to monic degree. The condition is that (4) be attainable for
**two distinct real parameters t**. When (2) has $c=2d$ use
$T=B$ if $\deg B<2d$ and $T=B-C$ otherwise. When both final factors
have the same degree, swapping them replaces $t$ by $1-t$.
For (3) choose the basis in (4) by eliminating the highest coefficient.
An all-lower plane has no two degree-$2d$ directions.

For each t the exact test for (4) is
$$
       (Q+F)^2-(C+tT)\equiv G^2\pmod V,\qquad F,G\in S.              \tag{5}
$$
Indeed the factors are $Q+F\pm G$. Their constants can be removed
since the correction is in V. Changing Q by any element of $V^-$
or changing representatives of C and T does not affect this test.
First solve the affine linear equations
$$
          2QF\equiv C+tT-Q^2\pmod {V+(V^-)^2}.                       \tag{6}
$$
If solvable, this leaves only
$\dim\ker(S\to\mathbb R[X]/(V+(V^-)^2),F\mapsto QF)$ scalars for F.
Test (5) with the square map on S, i.e. a positive semidefinite matrix
of rank at most one modulo V. The use of that sign is necessary:
a conjugate pair of factors can give a real product but the opposite
sign for the quadratic term. Two conjugate nonreal values of t do
not count as two attainable directions either. A double real root
provides just one direction, and exchanging the factors in it does
not furnish a second.

## 3. Sparse square tests in the first two repeated patterns

The following two reductions are in real coordinates. The first is for
the prefix of [SEVEN-42](SEVEN-42.md), the second for the sole
degree-44 pattern of [SEVEN-FLAG](SEVEN-FLAG.md). They are tests at
a fixed pencil, and make no coverage claim.

### Degree 42

Here $d=12$ with monic $Q$ of degree 12, and
$$
      S=\langle T_6,C_4,X^2,X\rangle,\quad
      T_6=X^6+bX^5+cX^3,\qquad C_4=X^4+aX^3 .
$$
The map in (6) is injective since $Q S$ has distinct leading
degrees strictly greater than 12 and $(V^-)^2\subset P_{12}$.
Modulo V use the five classes
$$
   T_6 C_4,\ T_6 X^2,\ T_6 X,\ C_4 X,\ X^3 .
$$
They are independent by their degrees after reducing by old pivots.
They span the square image because $Q$ is made by the preceding
degree-six square-pair gate, so $T_6^2$ reduces to the other products,
$C_4^2-T_6 X^2$ has degree at most seven, and $C_4 X^2$ has
degree six. Read the coordinates of $T_6^2$ as $m_1,\ldots,m_5$,
of $C_4^2$ as $(0,1,\beta,\gamma,\delta)$, and of $C_4X^2$
as $(0,0,0,\epsilon,\zeta)$. Take the coordinates $R_j$ of the
left side of (5) after checking membership in the displayed span.
For $G=A T_6+B C_4+uX^2+wX$ the square equations are
$$
 \begin{aligned}
 R_1&=m_1A^2+2AB,\\
 R_2&=m_2A^2+2Au+B^2,\\
 R_3&=m_3A^2+2Aw+\beta B^2,\\
 R_4&=m_4A^2+\gamma B^2+2\epsilon Bu+2Bw,\\
 R_5&=m_5A^2+\delta B^2+2\zeta Bu+2uw-a u^2 .
 \end{aligned}                                                       \tag{7}
$$
For $A\ne0$ take one scalar $k=A^2>0$ and fix $A=\sqrt k$ up to
global sign. The first three equations determine $B,u,w$ in order,
and the last two are tests in k alone. If $A=0$, require $R_1=0$,
$R_2=B^2\ge0$, and $R_3=\beta B^2$. For $B\ne0$ the fourth equation
solves w in terms of u and the last is at most quadratic in u.
For $B=0$ require $R_4=0$ and $2uw-a u^2=R_5$, always solvable.

### Degree 44

Use $V^-=\langle1,X,X^2,q,s\rangle$ with q and s monic of degrees
four and eight, and $Q=sq$. Suppose
$$
     s-q^2\equiv UqX^2+V_1 q X+W_1 X^3
                         \pmod{\langle1,q,X^2,X\rangle}.
$$
These formulas apply when q has no cubic term. The six classes
$s^2,sX^2,sX,qX^2,qX,X^3$ span the square image and are independent
modulo V. The sole issue in (6) is the class $Qq$. The other three
products $Qs,QX^2,QX$ have degrees $20,14,13$. In the displayed
relation one has
$$
              Qq=s^2-U QX^2-V_1 QX-W_1sX^3\pmod{V+s\langle X^2,X\rangle}.
$$
Here $sX^3$ has degree eleven, so (6) is injective whenever $W_1\ne0$.
For the six coordinates of (5), take $G=A s+B q+uX^2+wX$. The test is
$$
     \left(A^2,2Au,2Aw,2Bu-U B^2,2Bw-V_1B^2,2uw-W_1 B^2\right).       \tag{8}
$$
When $A\ne0$, the first three entries again fix $A,u,w$ up to global
sign. Only B remains. When $A=0$, the first three entries vanish.
For $B\ne0$ the fourth and fifth determine $u,w$ and only the last
equation remains. For $B=0$ require entries four and five zero; the
last entry can be arbitrary. No division by $U,V_1$ or $W_1$ occurs
in this square test.
