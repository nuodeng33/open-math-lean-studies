# B spaces with bounded prescribed upper coefficients

Use [DESCENT-44-C](DESCENT-44-C.md) for the centered slice, the
normalizations $R,T_*,V,E$, the three upper coefficients $A,B,C$
and the lower coefficients $p,q,J$. Here the lower history is B.
We write $T$ for the **reduced** $T_*$, so
$$
 T=X^{12}+sX^{10}+tX^9+kX^7+rX^6+iX^5+jX^3.
$$
The letters $a,b,c$ give the entries of $R$ at $6,5,3$.
Always use the exact identities
$$
 s=(A-a)/3,\quad t=(B-b)/3,\quad d=s-a,\quad e=t-b,
 \quad c=ab+(C+3de)/4,\quad k=c+ae+bd,\quad h=c-ae-bd+2de.
$$

**Theorem.** Suppose $A,B,C$ have finite prescribed limits
rational in the coefficients of the lower target $Y$, possibly
with extra independent parameters. For general $Y$ and general
values of these parameters, no limiting seven-product space
containing a polynomial of degree greater than 24 can contain
the first five products and the inputs of a B realization of $Y$.
This includes containment of the entire B space. All higher
coefficients other than the three specified ratios are unrestricted.
All upper weights may escape. The restrictions are on the sole
dominant seven-product history.

We reuse letters for limits when bounded. Explicit test identities
are checked in [descent_44_b.py](descent_44_b.py) with SymPy and the dyadic verifier of
[CUBIC-LINE](CUBIC-LINE.md). Run with Python and assertions
enabled. [Local replay](descent44-replay.txt).

## 1. The lower conjugates and the upper linear conditions

Use a subscript $l$ for lower data. The logarithmic drops 2, 3, 5
of the monic fifth product $P_l$ are
$$
 U_l=2a_l+d_l,\quad V_l=2b_l+e_l,\quad
 J_l=2(c_l-a_lb_l)-d_l e_l .
$$
The final product has drops $p=3a_l+2d_l$, $q=3b_l+2e_l$,
$J=3(c_l-a_lb_l)-2d_le_l$. In particular
$d_l=(p-3a_l)/2$, $e_l=(q-3b_l)/2$.
Both $a_l,b_l$ have algebraic degree at least 29 over the full
lower coefficient field. The same 29-branch independence used
in Section 4 of DESCENT-44-C holds for $(1,a_l,b_l,a_lb_l)$.
Indeed use the B chart of J15 at $X^{32}+X^3$, where both octic
entries exceed $1/4$ by the accompanying check. Its parameter
space is irreducible, with a generically finite dominant map by
the regular point, and the same dilation and determinant proof
applies. The chart describes the generic B endings by the
normalization in [J15](../degree32/function-field-abc/J15/README.md).
The check re-evaluates just the positive cubic seed of that chart.
In the 27 rows outside $E$ the closed dyadic box of radius $2^{-44}$
has defect below $1/4$ and central correction below $2^{-170}$.
Thus the point exists and is regular by contraction. The two octic
heads exceed $1/4$ and $h_l$ stays nonzero on the box.
The four free readout coefficients give the remaining rows.
Throughout the argument, exclusion of a
rational identity on this incidence excludes every branch for
general targets. The exceptional images are contained in proper
algebraic subsets.

Choose $P$ in the upper six-product space converging to $P_l$
as in DESCENT-44-C. Write
$$
 P=fT^2+mTR+Q,\qquad
 Q\in P_6+RE+\langle R^2\rangle+TE .                               \tag{1}
$$
In particular $f\to0$, $m+fs^2\to1$. The rows at $18,17,15$
give respectively
$$
 \begin{aligned}
 P_{18}&=m(a+s)+f(2r+t^2),\\
 P_{17}&=m(b+t)+2f(i+sk),\\
 P_{15}&=m(c+sb+ta+k)+2f(j+si+tr).
 \end{aligned}                                                     \tag{2}
$$
Their limits are $U_l,V_l,J_l+U_lV_l$.

A second necessary condition will be used even when $h$ tends
to zero. Define
$$
 \begin{aligned}
 \mathcal L(D)&=D_7-bD_{10}-aD_9+(2ab-c)D_{12},\\
 \chi(Q)&=Q_{11}-(k-2st)Q_{16}-tQ_{14}-sQ_{13},\\
 E_0(Q)&=\mathcal L(Q-Q_{16}TX^4-(Q_{14}-sQ_{16})TX^2
                                      -(Q_{13}-tQ_{16})TX),\\
 E_1&=\mathcal L(R^2-TX^4-(2a-s)TX^2-(2b-t)TX).
 \end{aligned}
$$
By row comparison as in (2) of DESCENT-44-C, (1) implies
$$
                      h E_0(Q)-\chi(Q) E_1=0.                     \tag{3}
$$
This follows on all the displayed generators of the subspace
for $Q$, without division by $h$.

## 2. Bounded $R$

First suppose $T$ also stays bounded. Taking limits in (2)
gives $U_l=2a+d,V_l=2b+e,J_l=2(c-ab)-de$. It follows that
$$
 C=\tfrac23\big(2J+(2p-3U_l)(2q-3V_l)\big)
                    -(A-2U_l)(B-2V_l).
$$
The coefficient of $U_lV_l$ on the right is two. This contradicts
the four-column independence in Section 1, since $U_l=(a_l+p)/2$,
$V_l=(b_l+q)/2$ and the prescribed limits are rational.

Now suppose $T$ escapes. Its high coefficients $s,t,k$ stay
bounded, so a suitable scalar multiple tending to zero times
$T$ has nonzero limit $\Delta$ in $\langle X^6,X^5,X^3\rangle$.
The upper six-product space in the limit is exactly
$E+\langle R_l,T_l,P_l,\Delta\rangle$ by dimension and the
degrees. Therefore $R-R_l$ is proportional to $\Delta$.
Along this subsequence $fT$ has a finite limit proportional to
$\Delta$ by (2), since the equations first bound $fr,fi$
and then $fj$.

Use the lower data to set
$$
 A_0=(3p-a_l)/2,\qquad B_0=(3q-b_l)/2,\qquad
 C_0=(4J-d_l e_l)/3.
$$
These are the upper head values for the unchanged prefix.
Put $D_1=A-A_0$, $D_2=B-B_0$. Both are nonzero by Section 1.
The first two lines of (2) show that $(D_1,D_2)$ is proportional
to $(\Delta_6,\Delta_5)$, since
$(a+s)-U_l=(2(a-a_l)+D_1)/3$ and similarly for $b+t$.
Rescale $\Delta$ so its entries are $(D_1,D_2,D_3)$, writing
$\delta T\to\Delta$. Then for some scalar $x$ the limiting data obey
$$
 \begin{aligned}
 R&=R_l+x\Delta,\qquad
 (d,e)=(d_l,e_l)+r_*(D_1,D_2),\\
 r_*&=(1-4x)/3,\qquad t_*=(1+2x)/3,\qquad
                    2f/\delta\to -t_* .
 \end{aligned}
$$
In particular the top three drops of $P_l$ are those of the
formal product with heads $T$ and $R-t_*\Delta$ by (2).

Write
$$
 \begin{aligned}
 D&=D_1D_2,\quad U=(a_l-2d_l)D_2+(b_l-2e_l)D_1,\\
 V_*&=C-C_0+d_lD_2+e_lD_1,\quad z=D_3-dD_2-eD_1,\\
 N&=x^2+(x-t_*)^2+r_*^2 .
 \end{aligned}
$$
The drop 5 comparison just obtained and the upper drop 5 identity
give, successively,
$$
 \begin{aligned}
 0&=r_*[D_3-(a_l-d_l)D_2-(b_l-e_l)D_1]+ND,\\
 0&=r_*V_*+(4xN+4x^2r_*+3r_*^3)D.
 \end{aligned}                                                     \tag{4}
$$
Here $r_*=0$ is excluded by the first equation since $D\ne0$.
Thus $z=U-(N/r_*+2r_*)D$ and
$h=h_l+xz-r_*U+2r_*^2D$.
The extra equation from (3) is
$$
                       z(z-t_*D)=2hD.                             \tag{5}
$$
Indeed $\delta Q\to-\Delta(R-t_*\Delta/2)$, so
$\delta\chi\to-(z-t_*D)$, $\delta E_1\to-z$ and
$\delta^2 E_0\to 2D$. This computation also covers a vanishing
$t_*$.

## 3. Why (4)-(5) cannot be rational prescriptions

Define $F(D,U,V_*,h_l)$ as $-531441/(64D^4)$ times the resultant
in $x$ of the second left side of (4) and $r_*^2$ times the
left side minus right side of (5), after substitution for $z,h$.
The check in the script gives a homogeneous polynomial of degree
six, of degree four in $V_*$ with leading coefficient $-14641D^2$.
It verifies
$$
 F(1,16,-3,40)=-1304719744,\quad F(1,8,-3,0)=-42438016.
$$
For $P(v)=F(1,0,v,0)$ and $Q_*(v)=F_U(1,0,v,0)$ it also verifies
$$
      \gcd(P,P')=\gcd(P,(v+3)P'-8Q_*)=1.                          \tag{6}
$$

If a rational prescription worked generically by this case,
$F=0$ on all 29 conjugate germs. Approach $X^{32}+X^3$ along a
general line avoiding poles except possibly at the center.
Write the 29 pairs at the center as
$(a_i,b_i)=(a_*\zeta^{2i},b_*\zeta^{3i})$, where $a_*b_*\ne0$.
Take limits in the Riemann sphere as necessary.

* If $A,B,C$ are bounded, at the center each of $D,U,V_*,h_l$
  has the form of a linear combination of $1,a_i,b_i,a_i b_i$.
  The four coefficients on $a_i b_i$ are $(1,16,-3,40)/4$.
  After substituting $a_*w^2,b_*w^3$ into $F$ the coefficient
  at $w^{30}$ is nonzero and the one at $w$ is zero. Vanishing
  at all 29th roots is impossible by reduction modulo $w^{29}-1$.
* If $C$ dominates $1,|A|,|B|,|AB|$, then
  $V_*\sim C$ and the fourth power term dominates on a branch
  with $|D|$ comparable to $\max(1,|A|,|B|,|AB|)$. At most two
  of the 29 branches have to be discarded to ensure this.
* If only $A$ escapes among $A,B$ and $C/A$ is bounded, divide
  the arguments by $A$. In the limit they are
  $(B+b_i/2,4b_i,\lim(C/A)-3b_i/2,0)$. Vanishing on 29 distinct
  $b_i$ contradicts the leading coefficient $F(1,8,-3,0)/2^6$.
  Interchange $A,B$ for the other case.
* When both $A,B$ escape and $C/(AB)$ stays bounded, write
  $v=\lim C/(AB)$. Then $P(v)=0$. With $M=\max(|A|,|B|)$
  the simple root and first-order expansion give
  $V_*-vD=-Q_*(v)U/P'(v)+o(M)$. Indeed $U=O(M)$,
  $h_l=O(1)$ and $M/|AB|\to0$. Hence
  $$
    C-vAB=\big((v+3)/2-4Q_*(v)/P'(v)\big)(a_iB+b_iA)+o(M).
  $$
  The factor is nonzero by (6). Divide by $M$ and pass to a
  common subsequence. No nontrivial linear combination of the
  two columns $a_i,b_i$ is constant on the 29 rows.

This excludes all poles of the rational functions at the special
target. The 29 branches serve only to exclude algebraic identities.

## 4. Escaping $R$

Return to a fixed general lower target, with $A,B,C$ converging to
their prescribed finite limits. The normalized limit of a diverging
$R$ is a nonzero $\Delta\in\langle X^6,X^5,X^3\rangle$.
At least one of $a,b$ is unbounded, hence so is one of $s,t$.
No limit of the first four product spaces can contain a polynomial
of degree 12, since such a polynomial would require bounded $s,t$.
As the upper six-product limit is
$E+\langle\Delta,R_l,T_l,P_l\rangle$, the first four product
limit is therefore $E+\langle\Delta,R_l\rangle$.
Choose an element approaching $R_l$ with row 8 exactly one and
zero on the free slots. Necessarily it is $R-T/\rho$, where
$|\rho|\to\infty$, and
$$
  (r,i,j)=\rho(a-a_0,b-b_0,c-c_0),\qquad
              (a_0,b_0,c_0)\to(a_l,b_l,c_l).
$$
Set $z=2f\rho$. Equations (2) now involve the three terms
$z(a-a_0)$, $z(b-b_0)$ and
$z(c-c_0+s(b-b_0)+t(a-a_0))$ in place of the terms with $r,i,j$.

### Both entries diverge

Here $s\sim-a/3$, $t\sim-b/3$, $c\sim7ab/3$, $k\sim-ab/3$.
Row 19 gives $fab\to0$ since $k+st\sim-2ab/9$.
Rows 18 and 15 divided by $a,ab$ respectively give
$$
  2m/3+z+ft^2/a=o(1+|m|+|z|),\qquad
  4m/3+5z/3=o(1+|m|+|z|).
$$
For $|a|\ge|b|$, $ft^2/a\to0$, so $m,z\to0$ and $fa^2\to9$.
Row 17 divided by $b$ now has limit two, a contradiction.
For $|a|\le|b|$, $m\to1$, and row 17 divided by $b$ gives
$z\to-2/3$ since $2fsk/b\to0$. This contradicts row 15.

### Only $a$ diverges

Now $s\sim-a/3$, $c/a=2b-t+o(1)$, $k/a=-b/3+o(1)$.
Rows 18,15 give
$$
  2m/3+z=O((1+|m|+|z|)/|a|),\qquad
  4bm/3+(5b+b_0)z/3=o(1+|m|+|z|).
$$
In the second estimate the right side can be sharpened to
$O((1+|m|+|z|)/|a|)$, by expanding with the current values of
$b,t,b_0$. If $m\to0$, then $fa^2\to9$ and
$|az|\to\infty$ since $s/\rho\to0$. Thus even in this case
$z/m\to-2/3$. In all cases the two equations imply $b\to b_l$.
Row 17 then excludes $m\to0$ since $V_l\ne2b_l$. It excludes
unbounded $m$ since that would require $B=4b_l$. For a finite
nonzero limiting $m$, the row gives
$$
         m=\frac{3(q-3b_l)}{2(B-4b_l)},\qquad
  y=\lim\rho/a^2=-\frac{m}{27(1-m)} .
$$
Here $m=1$ would require $2B=3q-b_l$, excluded by Section 1.

### Only $b$ diverges

Now $m\to1$ and row 17 divided by $b$ gives $z\to-2/3$
since $s=O(1)$ and $k=O(b)$. Row 15 divided by $b$ gives
$a\to a_l$, since $c/b=2a-s+o(1)$ and $k/b=-a/3+o(1)$.
Row 18 yields
$$
  f b^2\to 3((3p-a_l)/2-A),\qquad
  y=\lim\rho/b^2=-1/(9((3p-a_l)/2-A)).
$$
The denominators here are nonzero by Section 1.

### Final residue in the two single escapes

Write $w$ for the diverging entry, so $\rho/w^2\to y\ne0$.
Multiply (3) by $\rho$ and divide by $w^8$. The part involving
the bounded polynomial $P$ in (1) tends to zero. Indeed
$h,\chi(P)=O(|w|)$ and $E_0(P),E_1=O(|w|^4)$ by their formulas.
For the remaining part substitute $Q=-zT^2/(2\rho)-mTR$ in the
linear functionals of (3). This substitution only uses the rows
from 7 to 16, regardless of higher rows.
The script checks by exact expansion that all monomials have
weight at most eight with $w$ of weight one and $\rho$ of weight
two. The weight-eight part divided by $w^8$ is, respectively,
$$
 \begin{aligned}
  my\bigg(
    &\frac{88B^2-866B b_l+2137 b_l^2}{2187}
    +\frac{(-2B+11b_l)(-B+5b_l)}9 y
    -\frac{(-2B+11b_l)^2}9 y^2\bigg),\\
  y\bigg(&\frac{16}{243}
          +\frac{-2A+11a_l}9 y
          -\frac{(-2A+11a_l)^2}9 y^2\bigg).
 \end{aligned}
$$
Inserting the preceding $m,y$ and clearing the nonzero factors
leaves a quartic in $b_l$ with leading coefficient 3325 or a
quadratic in $a_l$ with leading coefficient $-119$, as checked
in the script. Neither can vanish by Section 1. This proves
the theorem.
