# One determinant suffices at 56

Use the centered real model, [TWIN-X](TWIN-X.md) and
[TWO-MINORS-56](TWO-MINORS-56.md). Write
$$
 \begin{gathered}
  T=[N^{1/4}]_+,\qquad S=[\sqrt T]_+,\qquad A=T-S^2,\qquad
  W=[\sqrt N]_+,\qquad B=W-T^2,\\
  C=[(N-W^2)/(2T)]_+,\qquad
  (a,b)=(A_6,A_5),\quad (p,q)=(B_{13},B_{12}),\quad (c,d)=(C_{13},C_{12}),\\
  v=(C\bmod S)_6,\qquad w=(C\bmod S)_5,\qquad H=ad-bc .
 \end{gathered}
$$
Here $w$ is the raw remainder, before the subtraction in (1) of
TWO-MINORS-56.

**Theorem.** Every target with $H=0$ belongs to the same-degree
real closure of history 48. In particular the entire space
$N+\Pi_{25}$ belongs to this one closure. This includes
$(S^2+F)^4+\Pi_{41}$ for every centered monic seven $S$ and
$F\in\Pi_4$. There is no further real-root test. See §6 for the
stronger degree-46 conclusion.
On a dense relatively open subset of $H=0$ there is a neighborhood
in the full space lying in this closure. All targets in that
neighborhood with $H\ne0$ admit regular exact programs of 48.

The order of the limits matters. We couple the positive number
$L$ of TWO-MINORS-56 to the signed number $e$ of TWIN-X by
$L^2e^5=s\ne0$. Each of the two half-differences has a new
leading system, solved simultaneously on the same first five
products. The finite displacement in degree twelve will supply
the missing scalar.

## 1. A coupled pair of corrections

Use $R,M$, the moving columns $Q_e,L_e,M_e$ and the scaled
reduction of TWIN-X §§2–3. To avoid collision of names, the
prefix variables $(p,o,\rho,a)$ of that note are written here
$(p_0,o,\rho,a_0)$. Denote the scaled variable by $y=eX$.
Let $R_e$ be a centered monic fourteen analytic at zero, allowed
to depend on the prefix variables provided that its scaled
polynomial equals $y^{14}$ at zero identically in these variables.
Take $M$ monic of degree seven, $Z$ another monic seven, and
$$
               \mu_i=L^2 m_i Z+f_i,\qquad f_i\in\Pi_{11}.
$$
The two $m_i$ are nonzero real numbers. Write brackets with a
subscript for coefficients after the scaled pivot reductions
$14,7,5,3,2,1,0$ of TWIN-X. In particular the seventh entry is
eliminated by the actual moving $\widehat M$.

Use the first five products of that note with $R_e$. Use its
same $D_i$ for the two half-differences, this time imposing
$$
  w_i[D_i^2]_j=[e^{12}\mu_i(y/e)]_j,\qquad
                   j=4,6,8,9,10,11,\quad i=1,2.                    \tag{1}
$$
The right sides are analytic at zero and specialize to
$[s m_i y^7]_j$. In particular they need not vanish in rows
8, 9 and 10. Put $\lambda_i=s m_i/w_i$ at zero. Suppose the
system on the common prefix and the two squares with
$$
 [D_i^2-\lambda_i y^7]_j=0,\qquad
       \Gamma_i=[D_i^2]_{12}/\lambda_i,\qquad
                  w_i(0)=s m_i/\lambda_i>0                         \tag{2}
$$
has a simple real solution, with the usual prefix pivots nonzero.
The change of scalar from $w_i$ to $\lambda_i$ has nonzero
derivative. Thus the implicit function theorem solves (1)
together with all prefix equations. Use the side
$\operatorname{sgn}e=\operatorname{sgn}s$ so that $L^2=s/e^5>0$.

For two distinct positions $a_i$ use the products
$$
  (R_e+a_iM_e)^2-\left(\sqrt{w_i(e)}\,e^{-6}D_i(eX)\right)^2 .
$$
After old corrections these supply the monic 28s
$$
 P_{i,e}=(R_e+a_iM_e)^2-\mu_i-\Delta_{i,e},\qquad
 \Delta_{i,e}=\sum_{j=12}^{20} w_i(e)e^{j-12}[D_i^2]_j X^j
       =s m_i\Gamma_i X^{12}+O(e).                                  \tag{3}
$$
Indeed the scaled $\mu_i$ has no row at 14, and reduction by the
remaining pivots does not reach row 12. The correction at every
higher row is retained, and the coefficient at degree $j\ge13$
is $O(e^{j-12})$. The two products still differ at degree 24
by $-2(a_2-a_1)\beta_0 e^3$ with $\beta_0$ the tenth-row shape
coefficient up to sign as in TWIN-X. This gives genuine products
with the same first five spaces and the required pivot history.

## 2. Six certified common shapes

At zero the coefficient array of a scaled half-difference is
$$
    (0,1,x,V,j,l,p_0l,k_0+2ol,\alpha_0 k_0+ol,\beta_0 k_0,-\beta_0 k_0)
$$
using the prefix $\alpha_0,\beta_0$ of TWIN-X. Omit the position
index temporarily. The same two eliminations as there give
$$
 \begin{aligned}
 l&=p_0(j+xV)-V^2/2-xj,\\
 r_*&=Vj+(x+p_0)l-2o(j+xV)-\lambda/2,\\
 k_0&=\alpha_0 r_*-j^2/2-(V+p_0x+2o)l+o(j+xV).
 \end{aligned}
$$
The term $-\lambda/2$ is essential. The five remaining equations
are $j-V+\rho l=0$ and the reduced coefficients of
$D^2-\lambda y^7$ at $4,9,10,11$. The two copies and the two
remaining common prefix equations are square in
$$
 (p_0,o,\rho,a_0,x_1,V_1,j_1,\lambda_1,x_2,V_2,j_2,\lambda_2).
$$
All elimination pivots through the fifth product are those of
TWIN-X (9)–(10). In particular one first solves for its two
quartic entries $b,c$ using the unit pivots at zero and checks
the pivot in $n$. Giving $R_e$ lower terms depending on the
controls does not change this limiting system or linearization.

Put
$$
          \ell=\Gamma_1-\Gamma_2,\quad
          \mu=(\Gamma_1+\Gamma_2)/\ell,\quad
          \chi=\operatorname{sgn}(\ell\lambda_2).
$$
Run [one_minor_56.py](one_minor_56.py) with
[the six proposals](one-minor-seeds.txt) and the local
[twin_x.py](twin_x.py). It imports the dual-number class and
ordinary quotient, then forms the modified equations by convolution.
With 384-bit balls and six midpoint Newton proposals it checks
a contraction in maximum norm on a closed box of radius $2^{-108}$.
The midpoint preconditioned center step has norm less than one
eighth the radius and the derivative of the fixed point map has
norm below $1/8$ on the whole box. It also checks the eliminated
pivots, both $\lambda_i$, $\ell$ and the following signs.
In the first table $|\mu|>1$ in both rows. In the second table
we use two pairs of rows with opposite signs of $\lambda_1\rho$.
See [the run log](one-minor-56-replay.txt).
$$
 \begin{array}{c|c|c}
 \operatorname{sgn}(\lambda_1\lambda_2)&
       \chi & \operatorname{sgn}((\Gamma_1+\Gamma_2)\rho)\\\hline
 -&+&-\\
 -&-&+
 \end{array}
 \qquad
 \begin{array}{c|c|c}
 \operatorname{sgn}(\lambda_1\lambda_2)&
 \operatorname{sgn}(\mu\chi-1)&\operatorname{sgn}(\lambda_1\rho)\\\hline
 +&+&-\\
 +&-&-\\
 +&+&+\\
 +&-&+
 \end{array}                                                       \tag{4}
$$

## 3. Matching all rows except the one determinant

First suppose $apc\ne0$ and $\beta=q/p-b/a\ne0$. Choose a
nonzero $m$ and set
$$
  r=m/a,\quad k=p/(2m),\quad \theta=-c/m,\quad
  \xi=(3\theta a/2-v)/(2m),\qquad
  \omega=\xi/\theta .
$$
Write $a_1=\omega-J,\ a_2=\omega+J$ for the positions with
$J^2=\omega^2+k>0$, and use either sign of $J$.
Thus $a_1a_2=-k$ and $a_i^2=2\omega a_i+k$.
Set $\Delta=2J$ and
$$
      m_i=-2a_i/\theta,\qquad
      \overline g=(a_2g_1-a_1g_2)/\Delta ,\qquad
      \eta=s(a_2\Gamma_2-a_1\Gamma_1)/\Delta .
$$
The bar applies to any two quantities indexed by the positions.
Use $M=S+rA+U_0,\ U_0\in\Pi_4$ and $Z=S-1/(2r)$.
The finite correction from (3) changes the two matches to
$$
 \begin{aligned}
 f&=B-k(M^2-T)+s\,\overline{m_i\Gamma_i}X^{12}\in\Pi_{11},\\
 0&=\theta(T-ZM)-\xi[ZM^2/T]_+-zZ
                -\eta[ZX^{12}/T]_+-C\pmod{\Pi_4}.
 \end{aligned}                                                     \tag{5}
$$
Here reduction modulo $\Pi_4$ means that the difference must
have degree at most four.

The first row uses $2mk=p$ and $(M^2-T)_{12}=2rb+m^2$.
Since $\overline{m_i\Gamma_i}=2k\ell/(\theta\Delta)$,
its remaining condition is exactly
$$
                      s\ell/\Delta=c(\beta-m/2).                   \tag{6}
$$
For the second row the top two equations reduce to $\theta m=-c$
and $ad=bc$. Reducing by $S$ as in TWO-MINORS-56 gives
$$
             v=3\theta a/2-2m\xi,\qquad
             w=3\theta b/2-(2rb+m^2)\xi-\eta .
$$
Indeed the new quotient has degree five and leading entry one.
The only remaining scalar match is therefore
$$
                      w-bv/a=-m^2\xi-\eta.                         \tag{7}
$$
The quotient by $S$ sets the four nonconstant entries of $U_0$
and $z$ as in TWO-MINORS-56 §2. In particular
$\theta a (U_0)_4=c(A_4+S_5a)-a C_{11}$.

To verify (5) gives the actual limit, put
$$
 \begin{aligned}
  J_0&=\theta T M+\xi M^2+zT+\eta X^{12},\\
  E&=N-(W+\theta)^2+2ZJ_0,\qquad
  g=[-E/(2Z)]_+,\qquad h_0=E+2Zg .
 \end{aligned}
$$
By (5), $\deg E\le18$, so $g\in\Pi_{11},h_0\in\Pi_6$.
Take $D_4=U_0/r+1/(4r^2)$ and write $D_{4,e}$ for its actual
readout using $Q_e=X^3+eX^4,\ -e L_e/\rho=X^4-(e/\rho)X^5+O(e^2)$
and $\Pi_2$ instead of $X^3,X^4,\Pi_2$.
Apply §1 with
$$
   R_e=Z^2+M_e/r-D_{4,e}+e^5 h_0/s,\qquad
   f_i=-f-\theta+m_i g .
$$
In particular $R_0=T$ and $R_e$ is centered monic and analytic,
including in the varying common prefix variables.

Use the actual combinations
$$
  P_e=\overline {P_{i,e}}-k R_e,\qquad
  J_e=\frac{\theta}{2\Delta L}(P_{2,e}-P_{1,e})+zR_e/L.
$$
The polar terms cancel in the first combination. Equations
(3) and (5) give
$$
  P_e=W+\theta+O(e),\qquad
  J_e=LZ+L^{-1}(J_0+g+O(e)).
$$
In particular the error in the parenthesis is scaled by $L^{-1}$.
The old readout $L^2(R_e-M_e/r+D_{4,e})$ is **exactly**
$L^2 Z^2+h_0$. Hence the real monic degree-56 output
$$
               (P_e+J_e)(P_e-J_e)+L^2(R_e-M_e/r+D_{4,e})
$$
converges to $N$. After cancellation its coefficients extend
analytically to zero. The only remaining negative powers of $L$
appear via $L^{-2}=e^5/s$. Thus no exchange of unbounded limits
or assumption of uniformity in $L$ is needed.

## 4. Real scalar solution

Define
$$
 x=m/(2\beta),\quad k_* =p/(4\beta),\quad
 b_* = v/(2c),\quad p_* =3a/(8\beta),\qquad
 F=(w-bv/a)/(c\beta).
$$
Then $k=k_*/x,\ \omega=b_*+p_*/x$. By (6) we must set
$s=2c\beta(1-x)J/\ell$. Since
$\eta=c(\beta-m/2)(\mu J-\omega)$, equation (7) is
$$
        F=\omega(1+x)-\mu J(1-x),\qquad
                    J^2=\omega^2+k_*/x.                           \tag{8}
$$
The scale signs $s m_i/\lambda_i>0$ are equivalent to
$$
       \frac{x(1-x) J a_i}{\ell\lambda_i}>0
                                       \quad(i=1,2).              \tag{9}
$$
We will use $x>0$ only. For the ordinary solves assume
$b_*\ne0$ and exclude finitely many values of $F$ at fixed other
data, including the endpoint values described below.

**Positive $k_*$.** Use the first group of (4). The two signs of
$J$ are available since $a_1$ has sign opposite to $J$ and $a_2$
has its sign. Indeed (9) is exactly $\operatorname{sgn}(1-x)=\chi$.
For the first shape take $0<x<1$ and for the second take $1<x$.
Both sign branches of the right side of (8) have limit
$2(b_*+p_*)$ at one. At the other end one tends to positive
infinity and the other to negative infinity, since $|\mu|>1$
and $p_*,b_*$ are nonzero. Each shape therefore solves every
ordinary $F$.

**Negative $k_*$.** Fix either sign of $\lambda_1\rho$ and
use the two rows having that sign in the second group. Choose the sign of $J$
so that
$$
            \operatorname{sgn}J=\chi\operatorname{sgn}((1-x)\omega).
$$
Both positions now have the sign of $\omega$. Hence (9) holds.
Use the connected interval from $x=0$ to the first of $x=1$
or a zero of $(b_*x+p_*)^2+k_*x$. It is nonempty because
$p_*\ne0$. Throughout the open interval $J^2>0$ and $\omega$
has the sign of $p_*$. At the right endpoint the two shapes
have a common finite limit in (8), because either $x=1$ or
$J=0$. At zero the leading coefficient of $1/x$ on the right
is $p_*(1-\mu\chi)$, of opposite signs for the two shapes.
Their ranges therefore cover all ordinary $F$. The same argument
works from $+\infty$ down to the first such endpoint encountered
from that side, with $b_*(1-\mu\chi)$ as coefficient of $x$.

All chosen solutions have $s\ne0$. The branches are algebraic,
nonconstant by their infinite end, and have finitely many critical
values. Away from these values and the cited endpoints one can
choose an ordinary solution varying analytically in the data.
The data used above are dense in $H=0$. Indeed $(a,b),(c,d)$
are independent vectors subject just to their determinant,
and pairs with $ac\ne0$ are dense in that set. The other leading
conditions can be arranged freely by choosing $p,q,v$ and the
last exclusions by varying $w$ alone. The original entries can
be reconstructed continuously from $S,A,B,C$ and the degree-13
remainder in $N=W^2+2TC+\text{remainder}$, with $C$ given by
its quotient and remainder by $S$. Closedness proves the theorem.

## 5. Crossing the determinant

Consider the actual analytic output at small $e$ just constructed,
with the base data on $H=0$. Its normal derivative is
$$
             \partial_e H
             =\theta a(U_0)_4/\rho
             =\{c(A_4+S_5 a)-a C_{11}\}/\rho .                    \tag{10}
$$
Here is a verification keeping the changes in all the canonical
roots. Use a dot for derivatives at zero. We have
$$
 \dot M_e=\alpha_0 X^8,\qquad
 (\dot R_e)_8=\alpha_0/r,\qquad
 (\dot R_e)_5=(U_0)_4/(r\rho),\qquad
 (\dot R_e)_7=(\dot R_e)_6=0.
$$
Write $\mathcal T,\mathcal S,\mathcal W,\mathcal A,\mathcal C$
for the canonical polynomials computed from the moving output.
Through first order, the correction to $P_e^2$ in the output
other than $h_0$ is $-2Z$ times the parenthesis after $L^{-1}$
in $J_e$. This parenthesis has derivative of degree at most 22,
with its entries in degrees 22 and 21 equal to
$\theta\alpha_0$ and zero. All terms in its derivative except
$\theta(R_e M_e)^{\boldsymbol{\cdot}}$ have degree at most 15.
Likewise $P_e-R_e^2$ has derivative of degree at most 15 by (3).
Dividing at infinity gives
$$
          \mathcal W=P_e-\theta-e\theta\alpha_0 X+O(e^2),
                   \qquad \dot{\mathcal T}=\dot R_e\bmod\Pi_1.
$$
For the first identity the quotient of the correction by $2P_e$
has constant $-\theta$ at zero and derivative
$-\theta\alpha_0 X$, since $Z$ and $T$ are centered and
$(P_e)_{28}=1,(P_e)_{27}=0$ identically. Quadratic terms of
the square-root expansion have negative degree at this order.
Consequently $\dot{\mathcal S}=\alpha_0 X/(2r)$ and
$$
 \dot{\mathcal A}_6=-\alpha_0 S_5/r,\qquad
 \dot{\mathcal A}_5=(U_0)_4/(r\rho)-\alpha_0 S_4/r .
$$
To first order the entries in rows 13 and 12 of $\mathcal C$
come from $\theta((1+e\alpha_0 X)R_e-ZM_e)$ alone.
Indeed in the division by $2\mathcal T$ one may replace
$\mathcal T$ by $R_e$ there. The difference is in $\Pi_1$ at
first order, and the numerator has degree at most 27 after
the canonical square-root subtraction. One can also replace
$P_e$ by $R_e^2$ in the first-order cross terms in those two
rows. Thus
$$
       \dot{\mathcal C}_{13}=\theta\alpha_0 S_5,\qquad
       \dot{\mathcal C}_{12}=\theta\alpha_0 S_4
$$
using $T_{12}=2S_5,T_{11}=2S_4$. Substituting
$c=-\theta r a,d=-\theta r b$ proves (10).

Take ordinary data avoiding the additional zero of the numerator
in (10). For $k_*>0$ the two shapes give opposite sides of $H=0$.
In fact one chooses the branch going to the infinity on the side
of the desired $F$ relative to $2(b_*+p_*)$. Thus the sign of
$\mu J(1-x)$ is the same for the two choices, whereas
$\operatorname{sgn}((\Gamma_1+\Gamma_2)\rho)$ is opposite.
Use
$$
          s/\rho=2c\beta\,\mu J(1-x)/((\Gamma_1+\Gamma_2)\rho).
$$
For $k_*<0$ use only the interval starting from zero. Both signs
of $\lambda_1\rho$ solve for every ordinary $F$ there. By (9),
$\operatorname{sgn}(s/\rho)=
 \operatorname{sgn}(c\beta\lambda_1\rho\omega)$ and
$\omega$ always has the sign of $p_*$ on this interval.

Consequently each such datum has an ordinary
open neighborhood in the full centered space contained in the
closure. All nearby outputs off $H=0$ are realized by regular
exact programs of 48 on the corresponding side. To see this,
use the base data on $H=0$ as 54 real coordinates and $e$ as
the last one. At $e=0$ the map is the identity on the base,
and (10) supplies the remaining derivative. The analytic extension
is locally invertible, and restricting $e$ to the permitted side
covers that side of the fixed hypersurface. On $H=0$ itself the
closed statement holds everywhere, without side restrictions.

## 6. Full coefficient fibers and a distance bound

More directly, the theorem contains both families
$$
            S^8+\Pi_{46},\qquad W^2+\Pi_{25}                       \tag{11}
$$
for arbitrary monic sevens $S$ and monic degree-28 polynomials
$W$. For centered $S$ in the first case, expansion at infinity
gives $T=S^2+\Pi_4$ and $[\sqrt T]_+=S$. Thus $a=b=0$.
In the second case the canonical square root has polynomial
part $W$ and the two entries of $C$ vanish. Centering an
uncentered base by translation preserves the remainder bound
and is free, proving both claims. One can also verify that
the additional five coefficients at degrees 46 through 42
in the first family are independently adjustable in
$(S^2+F)^4$ by the five entries of $F\in\Pi_4$ in descending
order, with diagonal four.

For any fixed centered monic upper entries through degree 28,
$T,S,A,W$ are fixed. The two entries of $C$ in the test are
exactly half the two entries of $N-W^2$ at degrees 27 and 26,
since $T_{13}=0$. Thus the whole affine hyperplane
$$
          a\big(N_{26}-(W^2)_{26}\big)
           =b\big(N_{27}-(W^2)_{27}\big)                            \tag{12}
$$
is in the closure. If $a=b=0$ this means the entire fiber.
One could require just an arbitrary degree-25 tail, with no
bound on the size of its entries. At $a^2+b^2>0$ orthogonal
projection in **only** these two rows gives the explicit
estimate in the monic slice
$$
       \operatorname{dist}(N,\overline{\mathcal S}_{48})
                       \le\frac{2|H|}{\sqrt{a^2+b^2}} .
$$
A nonzero right side is not a lower bound on the error. In
particular every projected tilted gap is absent on (12), with
no condition on the 21 horizontal families. Away from that
hyperplane the interval question remains.

## 7. Independent arithmetic

[one_minor_direct.py](one_minor_direct.py) starts from the
proposals in §2 and tests the original 23 equations without
the elimination in that section. It uses the full fourth
product, monic division for the fifth, and direct subtraction
at degrees 14, 5, 7 and 3 to test each square **after**
subtracting $\lambda_i y^7$. It treats $\lambda_i$ as a
variable of the unreduced equations. The six residuals per
square are the entries at $4,6,8,9,10,11$. It checks the
signatures using the full twelfth row divided by $\lambda_i$.
Four Newton proposals are followed by a separate contraction
test at 384 bits, radius $2^{-100}$, center step below one
eighth the radius and derivative norm below $2^{-64}$.
See [both runs](one-minor-56-replay.txt). No sign or existence
claim depends on decimal inspection of the roots.

## 8. A common neighborhood for all four low coefficients

The sign argument gives a little more than analytic local
inversion at regular roots. In this section require on $H=0$
only
$$
   apc\beta\ne0,\qquad c(A_4+S_5a)-aC_{11}\ne0,                     \tag{13}
$$
and one excluded scalar value of $F$. Namely let $F_0$ be the
limit of the right side of (8) at 1 for $k_*>0$. For $k_*<0$
use its common limit at the upper endpoint of the positive
interval from zero in §4. Require $F\ne F_0$.
This allows $b_*=0$ and critical values strictly crossed by the
one-variable test.

For every fixed $(N_7,\ldots,N_{54})$ satisfying these conditions
there is a **single open neighborhood of this block** on which
**every** choice of $N_6,N_5,N_4,N_3$ lies in the joint tilted
closure. All the targets there with $H\ne0$ are attained exactly.
The first four rows being varied are completely unrestricted,
including simultaneous unbounded variations. In particular
throughout this neighborhood there is no tilted gap to project.
No horizontal history enters this assertion.

Here is a proof which also handles multiple scalar roots.
Choose a desired side of $H=0$. In §4 for $k_*>0$, choose
one of the two intervals and the sign of $J$ with the required
infinite end. The two intervals give opposite signs of $s/\rho$.
When $b_*=0$ the infinite end on $x>1$ still works, since
$J^2\sim k_*/x$ and the unbounded term grows like $\sqrt{x}$.
For $k_*<0$ use the positive interval starting at zero and
the pair of rows giving the required side. In either case
there is **one fixed shape and a compact subinterval**
$[x_1,x_2]$ of the admissible open interval on which the two
endpoint values straddle $F$ strictly. On this subinterval
all signs and denominators stay valid. We may take the
subinterval as close to a sign-changing root as desired,
since the algebraic branch is nonconstant.

Use the triangular coordinates of TWO-MINORS-56 §1 with
the raw $w$ used here. Use $H$ in place of $d$ and $F$ in
place of $w$, both permissible by (13). Call the other 53
coordinates $y$. For each $x$ in the subinterval construct
the point with the given $y$, $H=0$ and $F$ prescribed by
the right side of (8). Thus (5)–(7) hold identically, and
the analytic maps of §3 are available *before* inverting (8).
For each fixed $x$, the map of $(y,e)$ to the 53 output
coordinates and the output determinant, at $e=0$, has
derivative of block form
$$
              \begin{pmatrix} I_{53}&*\\0&\partial_e H\end{pmatrix}.
$$
The numerator in (10) is independent of $F$ and $x$.
The derivative stays invertible uniformly on the interval.
The implicit solves agree for nearby $x$ by uniqueness near
the initial controls. More explicitly use the inverse of
the displayed matrix at the initial controls to precondition
the equation for each $x$. Continuity and compactness give
a common small ball of increments on which the fixed point
map is a contraction and a common neighborhood of output
data. The solved $e$ is on the permitted side by (10).
The remaining output coordinate varies continuously in $x$.
Its endpoint values still straddle the required nearby one,
so the intermediate value theorem finishes the construction.
It gives an actual program when $H\ne0$, with no regularity
claim in the multiple-root case. At $H=0$ use the closed result.
The same argument on the other side gives a full neighborhood
at every point under the stated tests.

Finally the tests in this section involve only rows 19 and
above. Near any chosen block starting at row seven,
[SIXTH-PATHS](SIXTH-PATHS.md) covers all sufficiently large
$|N_6|$ uniformly, independently of the other three low rows.
On the remaining bounded range of $N_6$,
[LOW-PLANE-56](LOW-PLANE-56.md) covers the exterior of one
common box in those three rows. Apply the preceding argument
at each point of the compact box of all four entries.
A finite subcover and the intersection of the corresponding
high neighborhoods prove the assertion.

The choice of a high neighborhood matters. A proof covering
a dense relative subset of one hypersurface alone does not
show that these neighborhoods fill the space of all high
blocks. In particular this argument does not settle $d(8)$.
