# Real density one at eighth powers of quartics for six products

Let $\mathcal R_{32}$ be the real polynomials of exact degree 32
computed from $1,X$ with free real linear combinations and at most
six nonscalar products. All neighborhoods and volumes below use
ordinary coefficient space. The chart called A has final degree
pairs $4\times12$ and $16\times16$ after the four products of
degrees $2,4,8,12$.

**Theorem.** Let $Q$ be any real polynomial of degree four. For
almost every real direction $D\in\Pi_{32}$ there is a neighborhood
of $D$ and a number $\eta>0$ such that
$$
         Q^8+sD'\in\operatorname{int}\mathcal R_{32}
         \quad(0<|s|<\eta)
$$
for every $D'$ in that neighborhood. The programs can all use A.
The exceptional directions lie in a proper real algebraic subset,
which may depend on $Q$. In particular
$$
 \lim_{r\downarrow0}
 \frac{\operatorname{vol}(B(Q^8,r)\cap\operatorname{int}\mathcal R_{32})}
      {\operatorname{vol}(B(Q^8,r))}=1 .                         \tag{1}
$$
Section 7 strengthens (1) by an unspecified positive power of the
radius and bounds every missing ball inside it.
The center itself costs at most five products, by computing $X^2$,
then $Q$ by a product of two quadratics plus a free quadratic, and
then squaring three times.

For the monic centered quartic $l=X^4+aX^2+b_0X+c_0$ one can read
the direction test from just seven numbers. Expand $D$ uniquely in
$1,X,X^2,X^3$ over $\mathbb R[l]$ and take the coefficients of
$X^3l^i$ for $0\le i\le6$. They must be general. The other coefficients
are free. A fixed linear change of the input and scalar normalization
give the corresponding statement for other quartics.

Here is the key fact behind (1). In the algebra with $U^4=0$, take
the target
$$
 l^8+U^3(3l^6+p l^5+m l^4+w l^3+u l^2+v l+z).                     \tag{2}
$$
For general real values of the six labels, a **nonzero first layer**
in the intermediate products gives a simple solution of the real
A equations, with both product guards nonzero. The first layer means
the coefficients multiplying $U$. They cancel in the target.
The older [third-layer calculation](../degree32/function-field-abc/DIRECT-MF-19/A-THIRD.md)
includes the choice of setting these entries to zero. Section 8 gives
an example on which that simplification loses the solution.

The proof of (2) uses a quartic equation independent of all six
labels. On its negative real branch the resultant of a quintic and
a sextic has opposite signs at its two ends. The proof keeps the
resultant finite even where an auxiliary two-row determinant
vanishes. All polynomial calculations below are exact.

Equation (1) is local. It allows open gaps of shrinking angular size
at $Q^8$, and gives no density statement at arbitrary centers.
In particular it does not choose between 30 and 32 for $d(6)$.

## 1. How to pass to ordinary real polynomials

For a monic centered quartic first work with $l^8$. Center the
perturbed target by making it monic and translating the input to
remove the coefficient of degree 31. These operations are smooth
near $l^8$, reversible and free. To first order the changes to the
direction are multiples of $l^8$ and $l^7 l'$. Neither contributes
to the seven entries $X^3l^i$, $0\le i\le6$. Write their original
values as $D_0,\ldots,D_6$ and assume $D_6\ne0$.
Use the signed real cube root
$$
          \epsilon^3=sD_6/3,\qquad U=\epsilon X .
$$
For the resulting polynomial in the basis $l^iU^k$,
$0\le k\le3$, the multiplication rule is
$$
 U^4=\epsilon^4(l-c_0)-a\epsilon^2U^2-b_0\epsilon^3U .
$$
At $\epsilon\ne0$ these basis elements are independent by degree.
Their multiplication table extends continuously to $\epsilon=0$.
The coefficient changes in layers $0,1,2$ are respectively
$O(|s|),O(|s|^{2/3}),O(|s|^{1/3})$. The layer $3$ tends to
$3\sum_{i=0}^6 D_i l^i/D_6$, giving (2). These limits hold also
when the direction tends to the chosen one. There is no $U^3l^7$
term after centering.

Use slot $4i+k$ for $l^iU^k$. By adding small multiples of $U^2,U$
to $l$ we may set slots 30 and 29 to zero. Indeed the changes
in the coefficients from the monic eighth power have pivots 8,
and slot 31 is zero. The multiplication rule retains the form
$U^4=\rho l+\alpha U^2+\beta U+\delta$ with all four constants
tending to zero. Dropping slots $0,1,2,4$ is allowed at the final
readout only.

There is one further, unknown, positive scale $t$. In the basis
$t l,t^{2/3}U$ write the target multiplied by $t^8$. At the limit
this changes the six labels to
$$
                    pt,\ mt^2,\ wt^3,\ ut^4,\ vt^5,\ zt^6.         \tag{3}
$$
The multiplication table and the normalized coefficients vary
smoothly in $t$ near any fixed positive value. Thus a simple
solution of the seven equations below, **including $t$ as an
unknown**, persists for all sufficiently close tables and targets
by the implicit function theorem. Section 2 verifies the product
recovery for these perturbed data. This proves the open-neighborhood
assertion by undoing the free normalizations. The labels
$(p,m,w,u,v,z)=3(D_5,\ldots,D_0)/D_6$ vary freely, so exceptional
algebraic sets in the labels pull back to proper algebraic sets
after clearing denominators. Integrate the indicator on the unit
ball under $x\mapsto l^8+r x$ and use dominated convergence to
obtain (1). The argument with the same linear normalization works
at any $Q^8$.

## 2. Seven equations and recovery of an actual program

The next reduction is the $K=1$ version of
[the A equations](../degree32/function-field-abc/DIRECT-MF-19/A-LIFT.md)
and [the rank condition](../degree32/function-field-abc/DIRECT-MF-19/H-RANK.md).
We give the details to specify exactly which solutions can be lifted.

In this section $l,U$ denote the rescaled generators of §1. Work in
slots with $U^4=\rho l+\alpha U^2+\beta U+\delta$. The product
respects the filtration by slot number. The top slot of each monic
divisor used below has number divisible by four, so the quotient and
remainder are obtained by triangular subtractions with pivot one.
Use $[\cdot]_+$ for the quotient including its constant and
$[\,\cdot\,]_i$ for slot $i$. Write $E=\langle 1,U,U^2,l\rangle$.
The scaled target has the form $\mathcal Y=S^2+R$ with $S$ monic
of slot 16 and $R$ of slot at most 15. This decomposition uses pivot
two. Here $S_{15}=S_{14}=S_{13}=0$.

Besides $t$, use unknowns $j,g,f,W,d,A$. Set
$$
\begin{gathered}
 e=l-fU-dU^2,\quad D=[S/e]_+,\quad Z=[S/e^2]_+,\quad
 T=[S\bmod e^3]_{11},\quad B=[S\bmod e^2]_7 .
\end{gathered}
$$
Clear the four $E$ entries of $D,Z$. Put
$$
\begin{gathered}
 L=-jT-(B+R_{15})/2,\quad h=L-fA-dW,\quad n=L-4fA-4dW,\\
 D_1=A U^2l+W U l+hU^3,\quad P=D+jZ+D_1,\\
 Q_*=[P^2/S]_+,\quad D_2=P^2-SQ_*+R,\\
 N=P+g e+(d-[D_2]_{14})U^2/2+(f-[D_2]_{13})U/2,\quad
 M=S+Q_*/2+g-1/8,\\
 R_0=\mathcal Y-M^2+N^2,\quad \pi=R_0-[R_0]_{12}D,\quad
 \pi'=\pi-\pi_8 Z,\quad P_*=\pi_8-j[R_0]_{12},\\
 (A_*,B_*,C_*)=(\pi'_6,\pi'_5,\pi'_3)-[R_0]_{12}(A,W,h),\quad
 U_*=C_*-3fA_*-3dB_* .
\end{gathered}                                                      \tag{4}
$$
In particular $[D_2]_{15}=0$ and $R_0$ has slots at most 12.
For the first identity the order $-1$ coefficient of $P^2/S$ is
$B+2jT+2(h+fA+dW)$, by expanding the quotients in $D,Z$.
Here order $-1$ means slot $U^3 l^{-1}$ in the Laurent expansion
at infinity. Terms in $E$ discarded from $D,Z$ cannot contribute
because neither has a slot immediately below its leading slot.
For the second identity expand $R_0$ using $D_2$.
The $g$ terms involve $Pe-S$, of slot at most 12.
The leading square $Q_*^2/4$ contributes $1/4$ at slot 16,
$d,f$ at 14 and 13, and zero at 15. The two added terms in
$N$ cancel the remaining slots 14 and 13.

Use the following seven zero equations, in the displayed order:
$$
 \pi_9,\quad \pi_{10},\quad WA_*-AB_*,\quad
 [R_0]_{11},\quad 2WA_*-nP_*,\quad \pi_7,\quad WU_*-nB_* .            \tag{5}
$$
We will have $A W n\ne0$. Define
$$
 \lambda=n/(2AW),\quad C_8=Z+\lambda D_1,\quad
 J=D_8+j,\quad \omega=J-1/\lambda,\quad
 T_{12}=D-D_8Z-\omega(C_8-Z).
$$
Then $P=T_{12}+JC_8$. Equations (5) give
$(A_*,B_*,C_*)=\lambda P_*(A,W,h)$, hence
$R_0\equiv [R_0]_{12}T_{12}+[R_0]_8 C_8\bmod E$.

For clarity, we spell out both product guards. In the rescaled basis
write $C_8=l^2+c_6 U^2l+c_5 Ul+c_3U^3$. For a factor
$L'=l+kU^2+qU$, the guard is
$$
        G(k,q)=c_3-c_6 q-c_5 k+2kq.
$$
It is the negative determinant of multiplication by $L'$ from
$l,U^2,U$ into slots $6,5,3$ modulo $\langle E,C_8\rangle$.
The columns are $(k-c_6,q-c_5,-c_3),(1,0,q),(0,1,k)$.
The two required values are
$$
 \begin{aligned}
 G(-d,-f)&=T+\lambda L,\\
 G(-d-\lambda A,-f-\lambda W)
    &=T+8\lambda(fA+dW)+6AW\lambda^2 .
 \end{aligned}                                                      \tag{6}
$$
Indeed $D_{10}=d,\ D_9=f,\ D_7=S_{11}+2df$,
$Z_6=2d,\ Z_5=2f,\ Z_3=S_{11}+6df$ and $T=S_{11}+12df$.
Only products $U U^2$ contribute to the slot 3 terms of the
quadratic expressions here. These identities are valid for the
perturbed multiplication table too.

Assume (6) is nonzero in both rows. The first two products give
$X^2$ and $l$ from $1,X$. For the third, multiply two factors
$l+a_i U^2+b_iU$ with $a_1+a_2=c_6$, $a_1\ne a_2$.
Solve $b_1+b_2=c_5$ and $a_1b_2+a_2b_1=c_3$.
All other corrections needed for $C_8$ belong to $E$.
For the fourth take $k=-d-\lambda A,\ q=-f-\lambda W$.
The product $C_8 L'$ agrees with $T_{12}$ in slots
$12,11,10,9,7$ by $2AW\lambda=n$. Use the second guard to
adjust its first factor by an element of $E$, and use free readout
for the remaining difference. For the fifth, start with
$(T_{12}+\omega C_8)e$. After subtracting this product and
$(D_8-\omega)T_{12}$ from $M$, only slots $8,6,5,3$ and $E$
remain. This follows from $T_{12}+\omega C_8=D+(\omega-D_8)Z$
and the quotients in (4). The first guard supplies the adjustment
in the factor multiplying $e$. Thus $M$ and $N$ are available.
The sixth product $(M+N)(M-N)$ followed by the readout $R_0$
recovers $\mathcal Y$. Every intermediate product used the full
polynomials before taking any readout.

## 3. A target-independent negative root

From here until §7 set $U^4=0$ and use the scaled (2). Put
$$
 b=pt/2,\quad c=mt^2/2,\quad \tau=wt^3,\quad
 x=ut^4,\quad y=vt^5,\quad \zeta=zt^6 .
$$
Thus $S=l^4+U^3(3l^2/2+bl+c)$ and
$R=U^3(\tau l^3+xl^2+yl+\zeta)$. For the algebraic calculation
allow either sign of $t\ne0$. We will convert negative $t$ in §7.

Let $s=j^2$, $H=2g-2s-1$, and take $j>0,g<0$. Define
$$
     r=\frac{j(4s+3)}H,\qquad \nu=\frac{6s+3/2-r^2}H.
$$
The first two equations in (5) are
$$
 HW-j(4s+3)f=0,\qquad HA-j(4s+3)d+W^2-(6s+3/2)f^2=0.
$$
They give $W=rf$ and $A=rd+\nu f^2$. Take $f\ne0$.
By (4), $(WA_*-AB_*)/f^3=F(s,g)/(2H^3)$ where
$$
\begin{aligned}
 F(s,g)={}&(192s+48)g^4-(576s^2+576s+60)g^3\\
    &+(-64s^3+240s^2+96s+24)g^2\\
    &+(-64s^4-320s^3-36s^2+66s-3)g\\
    &-64s^4-176s^3-96s^2-6s .
\end{aligned}                                                       \tag{7}
$$
For $s>0$ there is exactly one simple root in $(-1,0)$.
Indeed the coefficients of $(1+a)^4 F(s,-a/(1+a))$ in descending
powers of $a$ are
$$
\begin{aligned}
 &80s^3+756s^2+792s+135,\\
 &-64s^4+128s^3+780s^2+546s+117,\\
 &-192s^4-160s^3-228s^2-138s+33,\\
 &-192s^4-384s^3-348s^2-90s+3,\\
 &-64s^4-176s^3-96s^2-6s.
\end{aligned}
$$
The second is positive up to $s=2$, the third positive up to
$1/6$ and negative from $1/4$, and the fourth negative from
$1/6$. There is just one sign change. Descartes' rule gives the
claim with multiplicity. Write $g(j)$ for this analytic semialgebraic
branch. No other branch is needed.

Two quantities will be used repeatedly. With $a=-g>0$,
$$
 \begin{aligned}
 P_*&=g^2-(2s+1)g-s/2+1/8>0,\\
 \mu=B_*/W
 &=\frac{8a^3+6a^2+(8s^2+18s+1)a+4s^2+s}{j(4s+3)}>0 .
 \end{aligned}                                                       \tag{8}
$$
The first inequality holds directly for $s\le1/4$. For $s\ge1/6$,
$F(s,-1/4)=-(4s+3)^3(6s-1)/8\le0$, hence $g\le-1/4$,
which also suffices. In particular $A_*=\mu A$ by (7).

## 4. The two remaining polynomials

Put $C=f^3$ and $G=fd$. Use the four expressions
$$
    [R_0]_{11},\qquad 2WA_*-nP_*,\qquad
    \pi_7,\qquad (WU_*-nB_*)/f                                      \tag{9}
$$
as a column. After the substitutions in §3 this column is
$$
             M_0(j,g)(C,G,1,b,c,\tau,x,y,\zeta)^\top .
$$
All entries of the four by nine matrix are rational functions with
denominators powers of $H$ times constants. Equations (4) and (9)
define all of them by polynomial division. For an explicit verification,
[negative_a32.py](negative_a32.py) substitutes $W=rf$,
$A=rd+\nu f^2$ in each monomial. After any indicated division by $f$,
replace $f^i d^k$ by $C^{(i-k)/3}G^k$. The remainders of $i-k$
modulo three are zero and any negative powers cancel. The code
checks that every surviving monomial occurs in the displayed list.
The columns $x,y,\zeta$ are respectively the first, third and
$r$ times the fourth coordinate vectors. Row two has coefficient
$P_*/2$ on $\tau$ and zero on $c$.

The following two ranks hold for **every** $j>0$ on (7).

* The first three rows in columns $C,G$ have rank two.
* All four rows in columns $C,G,1$ have rank three.

For an exact elimination check, multiply the four rows by
$H^4,2H^4,2H^4,4H^5$, respectively. For each rank assertion
take the maximal minors of the indicated matrix. The gcd in $j$
of their individual resultants in $g$ with $F(j^2,g)$ is, up to
a constant,
$$
 \big(j(4j^2+3)\big)^k(32j^4+30j^2+1)^h,\qquad
             (k,h)=(16,3),\ (26,7)
$$
respectively. Neither polynomial has a positive real zero.
This proves both ranks and excludes a common zero at $t=0$.

Write the first three equations as $V(C,G)^\top+d(t)=0$.
Use real matrices and set
$$
 \begin{aligned}
       A_5(j,t)&=\det[V\mid d(t)],\\
       (C(t),G(t))^\top&=-(V^\top V)^{-1}V^\top d(t).
 \end{aligned}
$$
Let $B_6(j,t)$ be row four of (9) evaluated at this pair.
The real zeros of the two functions are exactly the real solutions
of all four linear equations before the condition $C\ne0$.
The rank check makes both functions continuous on the entire
branch. Their degrees in $t$ are at most five and six respectively,
and $B_6$ has leading coefficient $r z\ne0$ for $z\ne0$.
Thus there is no common root at infinity.

Near the two ends we can instead solve rows one and two and
substitute into rows three and four, giving $a_5,b_6$.
Write $K$ for the determinant in columns $C,G$ of the first two
rows. Wherever $K\ne0$, one has $A_5=K a_5$ and $B_6=b_6+c_* a_5$
for a scalar depending on $j$. Indeed the error of the first two
rows' solution in the first three rows is $(0,0,a_5)^\top$.
Consequently
$$
 \operatorname{Res}_{5,6}(A_5,B_6)=K^6\operatorname{Res}_{5,6}(a_5,b_6).
                                                                    \tag{10}
$$
The left side is used throughout the interior, including any zero
of $K$. This avoids introducing poles or spurious sign changes.

## 5. Opposite signs

The parameter $j$ ranges over $(0,\infty)$. At zero
$g=-2j^2+O(j^4)$ and $K\to-3/2$. At infinity
$g=-1+5/(4j^2)+O(j^{-4})$ and $K\sim36j^4$.
These expansions start at simple implicit roots. For the second,
divide (7) by $j^8$. The limiting equation is $-64(g+1)=0$.

The following table gives the leading terms of the coefficients
of $a_5,b_6$ in the seven columns after eliminating $C,G$.
A zero entry vanishes identically.

| End and row | $1$ | $b$ | $c$ | $\tau$ | $x$ | $y$ | $\zeta$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $0,\ a_5$ | $3j/8$ | $3/16$ | $-j/2$ | $-1/16$ | $-3j/2$ | $1$ | $0$ |
| $0,\ b_6$ | $3j/16$ | $-15j^2/4$ | $-j/4$ | $-3j^2/4$ | $-j/2$ | $0$ | $-3j$ |
| $\infty,\ a_5$ | $5j/2$ | $-j^2$ | $-2j$ | $7/12$ | $1/(2j)$ | $1$ | $0$ |
| $\infty,\ b_6$ | $-2j^3$ | $-17j^2/3$ | $2j^3$ | $j^2/3$ | $-4/j$ | $0$ | $-2j$ |

To check the table, for column $k$ and row $i=3,4$ take the
minor on rows $1,2,i$ and columns $1,2,k$ and divide by $K$.
The script expands the implicit root in $j$ or $1/j$ to order
49 and verifies the first nonzero coefficient before truncation
for every numerator and denominator after polynomial clearing.

At zero the coefficientwise limits of $a_5$ and $b_6/j$ are
$t\,a(t^2)$ and $b_*(t^2)$ where
$$
 a(s)=3p/32-ws/16+v s^2,\qquad
 b_*(s)=3/16-ms/8-us^2/2-3z s^3 .
$$
For $v z\ne0$ and $\operatorname{Res}(a,b_*)\ne0$ this gives
$$
 \operatorname{Res}_{5,6}(a_5,b_6)
      \sim j^5(3/16)\operatorname{Res}(a,b_*)^2>0
                  \quad(j\downarrow0).                             \tag{11}
$$
The two square roots of each root of $a$ explain the square.

At infinity assume also $p\ne0,\ pz\ne mv$.
One root of $a_5$ satisfies $t\sim5/(pj)$ by putting $t=s/j$.
The other four satisfy $t\sim c_i\sqrt j$,
$c_i^4=p/(2v)$. Indeed the rescaled quintic divided by $j^{5/2}$
tends to $v s^5-p s/2$ at $t=s\sqrt j$. The indicated limiting
roots are simple. At the small root $b_6\sim-2j^3$. At the four
large roots
$$
           b_6\sim j^4 c_i^2(m-pz/v).
$$
Taking the product with the leading-coefficient factor $v^6$ gives
$$
 \operatorname{Res}_{5,6}(a_5,b_6)
             \sim-\tfrac12 j^{19}p^2(pz-mv)^4<0
                   \quad(j\to\infty).                               \tag{12}
$$
This computation includes nonreal roots.

By (10) the global resultant also changes sign. A real common
root must occur. To see this last point, follow the six roots of
$B_6$ as an unordered multiset on a compact interval between the
two tests. If there is no common real root, the number of real
roots counted with multiplicity at which $A_5$ is negative has
locally constant parity. Indeed near a real cluster $A_5$ has
a constant nonzero sign, and roots that leave the real axis do
so in conjugate pairs. At either endpoint this parity determines
the sign of the resultant up to the same fixed sign from the
leading coefficient $r z$. A nonreal common root in the interior
cannot change that parity. This contradicts (11)–(12).
By §4 the resulting common root has $t\ne0$.

## 6. Genericity and real multiplication

At fixed $j>0,t\ne0,C,G,b,c$, solve the second row of (9) for
$\tau$ using $P_*/2$, then rows one, three and four for
$x,y,\zeta$ with pivots $1,1,r$. This defines a smooth semialgebraic
map of the six indicated variables to the six original labels by (3).
The extra variable $g$ is fixed by a simple root of (7).
All solutions in §5 belong to this incidence space, where the two
symbols $C,G$ were temporarily independent.

Exclude $C=0$, a set of dimension at most five. Recover
$f=\sqrt[3]C,\ d=G/f,\ W=rf,\ A=rd+\nu f^2$.
In particular $WA=r^2G+r\nu C$, so $WA=0$ is another set of
dimension at most five. Equations (5) and (8) then give
$$
   n=2\mu WA/P_*,\qquad \lambda=\mu/P_* .
$$
Both are nonzero. We have $T=3/2+12G$,
$L=n+4(fA+dW)$ and $fA+dW=2rG+\nu C$.
Each expression in (6) is affine in $C,G$ with constant $3/2$,
so the zero sets of the guards have dimension at most five too.

The label images of all these sets and the critical values of the
smooth six-dimensional map are contained in a proper real algebraic
subset. Indeed images are semialgebraic, the critical values have
measure zero by Sard's theorem, and a semialgebraic set of empty
interior in six variables lies in a proper polynomial zero set.
The extra exclusions in §5 are also proper. In particular the two
polynomials in (11) have independent coefficients apart from the
fixed nonzero constant in the second.

For labels outside this finite union there is a solution at which
the seven equations have invertible derivative in the seven
unknowns. To check the implication, the first two pivots are $H$,
the third equation uses the simple root (7) with nonzero multiplier,
and $(f,d)\mapsto(C,G)$ has determinant $3f^3$. Dividing the
last equation by $f$ is reversible. The remaining four rows have
the four independent label pivots just computed. A tangent vector
in the kernel with labels fixed would therefore give a tangent
vector in the kernel of the six-dimensional projection, which is
zero by regularity. This proves simplicity in the original variables.

## 7. Signs, specialization and interpretation

If the real root has $t<0$, replace
$$
        (j,g,f,W,d,A,t)\quad\text{by}\quad(-j,g,-f,W,-d,A,-t).
$$
In (2)–(4) this is the substitution $l\mapsto-l,\ U\mapsto U$
in the nilpotent algebra. The labels $b,\tau,y$ change sign,
the equations change only by signs, and the guards in (6) stay
nonzero. The substitution is invertible and preserves simplicity.
Now use $t>0$ as in §1. No negative scale is used in the real
perturbation argument.

This finishes the theorem. The same proof gives actual coverage
for arbitrary sufficiently small perturbations in **all the
normalized slots** around (2), when the actual multiplication
table is sufficiently close to $U^4=0$. The needed neighborhood
can depend on the six labels. Compact sets of general labels
admit a uniform neighborhood by a finite subcover.

As a consequence, any sequence outside the interior converging
to $Q^8$, with a limiting unit direction, must have that direction
in the algebraic exception. This does not exclude a thin open cusp.
In particular dilating a fixed general polynomial until it converges
to $X^{32}$ can give a highly exceptional limiting direction.
This prevents using (1) by itself to deduce $d(6)=32$.

### A power bound for volume and the size of empty balls

For each fixed $Q$ there exist $\alpha>0$ and $C_Q<\infty$ such
that, at all sufficiently small radii $r>0$, the fraction missing
from the interior in (1) is at most $C_Q r^\alpha$. Every open ball
inside $B(Q^8,r)$ disjoint from the interior has radius at most
$C_Q r^{1+\alpha}$. These constants are existential.

To prove this, take a nonconstant polynomial $P$ vanishing on
the exceptional directions, including zero. Define $\psi(r)$ as
the maximum of $|P(D)|$ over the closed unit ball of directions
for which $Q^8+rD$ is outside the interior, taking zero for an
empty set. The admissible directions form a closed subset of that
ball. By compactness and the neighborhood assertion, $\psi(r)\to0$.
Also $\psi$ is semialgebraic. Indeed the set of programs can be
parametrized by finitely many real inputs multiplying linear
combinations of all previous outputs. Each output coefficient is
polynomial in these inputs. Exact degree, projection, taking
interiors and the indicated maximum all preserve semialgebraicity.

The graph of $\psi$ lies in a nonzero polynomial zero set
$H(r,\psi(r))=0$. Remove common powers of $r$ so $H(0,x)$ is not
identically zero. It has a root at zero of some order $n\ge1$.
For small $r$ one has
$$
 |\psi(r)|^n\le C |H(0,\psi(r))|\le C' r .
$$
Let $d=\deg P$ and choose a unit vector where its leading form
is $a\ne0$. On any line parallel to this vector $P$ has degree
$d$ and leading coefficient $a$. Where $|P|\le\psi(r)$ one
of its $d$ complex roots on that line must be within
$(\psi(r)/|a|)^{1/d}$ of the argument. The real part of each
root gives an interval of at most twice this radius. Integrate
the length bound on parallel lines in the unit ball, or apply it
on a diameter of any missing ball. Rescaling gives both assertions
with $\alpha=1/(nd)$.

The same argument implies that the distance from any point of
$B(Q^8,r)$ to the real six-product image is $O_Q(r^{1+\alpha})$.
Use the ball bound at radius $2r$ and the fact that the center
itself is attainable.

## 8. An explicit missed direction with eight regular solutions

Take $(p,m,w,u,v,z)=(-1,100,1,0,1,1)$. Then
$$
   \mathcal Y=l^8+U^3(3l^6-l^5+100l^4+l^3+l+1).
$$
The choice $f=W=0$ in [A-THIRD §2](../degree32/function-field-abc/DIRECT-MF-19/A-THIRD.md)
cannot work on the indicated $n\ne0$ branch. In its variables
$a,D,G$ with $D>0$, the necessary equations become
$$
 \begin{aligned}
 0 &=a+D(100-a+3a^2)/2+3D^2/8,\\
 1 &=T_0 G+D(-a^2/2+D/8+100a),\qquad T_0=1+D(-1/2+3a),\\
 0 &=G^2-(D+2a^2)G-Da^2/2+D^2/8 .
 \end{aligned}
$$
The first gives $a<0,\ D|a|<2/3$ and
$T_0^2=1-D-(1199/4)D^2-9D^3/4$, so $D<1/16$.
The last gives $-D/4<G<2a^2+5D/4$, by evaluating the quadratic
at these two endpoints. For $T_0\le0$ the middle right side is
at most $D/4+D^2/8$. For $T_0>0$ bound $G$ from above and use
the first equation to replace $100Da$. The result is bounded by
$$
 3Da^3-Da^2/2+5D/4+D^2/8-3aD^2/4
                \le 7D/4+D^2/8<1 .
$$
Thus neither sign works.

For the unrestricted first layer the
[point certificate](negative_a32_point.py) gives eight disjoint
solutions of the **27 original chart equations** in the nilpotent
algebra. Here are the coordinates of that check. Use
$C_8,T_{12}$ with respective leading slots 8 and 12. Their free
entries are $6,5,3$ and $10,9,6,5,3$. Slot 7 of $T_{12}$ is
$c_3+c_6 q+c_5 k$ with
$(k,q)=([T_{12}]_{10}-c_6,[T_{12}]_9-c_5)$. With two further
free coefficients for $e$ and free $\omega,\alpha$, take
$$
\begin{aligned}
 M&=(T_{12}+\omega C_8)e+\alpha T_{12}+M',\\
 N&=q_0 T_{12}+q_1 C_8+N',\\
 Y&=M^2-N^2+r_{12}T_{12}+r_8 C_8\bmod E .
\end{aligned}
$$
The eight entries of $M'$ use $8,6,5,4,3,2,1,0$ and the three
of $N'$ use $4,2,1$. This gives $8+4+8+5+2=27$ variables and
the same number of active rows.

The reduced equations are used only to propose centers at fixed
positive scales $t$. At each proposed center $z_0$ the check
takes a midpoint inverse $B$ of the full derivative. It proves
$B$ invertible and, for residual $\Phi$ and $r_0=2^{-100}$,
$$
  \|B\Phi(z_0)\|_\infty<r_0/4,\qquad
  \|I-B\Phi'(z)\|_\infty<1/4
         \quad(\|z-z_0\|_\infty\le r_0).
$$
The fixed point of $z\mapsto z-B\Phi(z)$ is regular, and both
guards are nonzero on each box. In the unscaled target the
coefficient of $l^3$ in $N$ is $q_0/t$. All eight intervals are
positive and disjoint. Hence the solutions stay distinct even
after ignoring exchange of the two final factors. Their regularity
and (6) imply persistence of all eight for sufficiently small
physical perturbations as in §1. This includes
$$
       l^8+s X^3(3l^6-l^5+100l^4+l^3+l+1)
$$
for every sufficiently small nonzero real $s$.

## 9. Reproduction

Use Python with SymPy, python-flint and assertions enabled.
The first implementation uses a single slot array. The
[independent audit](NEGATIVE-A-AUDIT.md) uses powers of $l$
and $U$ separately, checks both rank eliminations and computes
the first nonzero resultant terms by a recurrence on the
permutations in the Sylvester determinant. A third script
substitutes rational data into six physical products. The last
script uses 400-bit real balls on the explicit target.

~~~sh
python -B negative_a32.py
python -B negative_a32_check.py
python -B negative_a32_physical.py
python -B negative_a32_point.py
~~~

See the [symbolic and physical replay](negative-a32-replay.txt)
and [eight-box replay](negative-a32-point-replay.txt).
The interval tests for the example are independent of the
generic existence argument in §§3–7. The work uses classical
proofs with exact and interval arithmetic. It has not been
formalized end to end in Lean.
