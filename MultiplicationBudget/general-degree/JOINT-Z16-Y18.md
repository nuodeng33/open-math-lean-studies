# Appendix. The six-product C output through row 16 and the seven-product output through row 18

Use $Z,Y,N$ for the centered monic targets of degrees $32,44,56$.
Only $Z,Y$ are prescribed here. We use the notation and equations
of [HIGH-PAIR-44](HIGH-PAIR-44.md) and [SHARED-INTERVAL](SHARED-INTERVAL.md), in particular
$$
 L=X^4+dX^2+eX,\quad T=HL,\quad
 V=\langle1,X,X^2,X^4,H,T\rangle,\quad E=\langle1,X,X^2,X^4\rangle,
$$
$$
 U=u-2d,\quad D=v-2e,\quad h=\operatorname{res}(H/L),\qquad
 J=F/G,\quad A=J_{-2},\quad B=J_{-3},\quad C=J_{-5}.
$$
Here $H$ is the centered monic octic with zero constant term and
$H_6=u,H_5=v,H_3=w$. Brackets without subscripts for a polynomial
are its logarithmic drops $2,3,5$. Use $[\,]_{>0}$ for the strictly
positive Laurent powers. The symbol $Q_S$ means the polynomial
quotient by the monic polynomial $S$.

## 1. Statement and quantifiers

Fix $Y,L$ and the four head parameters $r,A,B,a_0$ from §6 of
HIGH-PAIR-44. These fix $H,a,c,m_1,n_1$ and the monic quadratic
$$
 p(\ell)=(a+\ell)^2-4(m_1+\ell n_1)=(\ell+a_0)^2+\delta.
$$
Assume $hA\delta\ne0$, so in particular the two final old shifts
at rows 19 and 18 are available by (18) there. Fix $\ell_1$ with
$p(\ell_1)>0$. Put
$$
          \theta=a+\ell_1,\qquad M=m_1+\ell_1 n_1 .
$$
The compatibility conditions on $Z$ are
$$
 [Z]=3[H]+2[L],\qquad
 \operatorname{res}(Z/T^2)=h\theta,\qquad
 \operatorname{res}(Z/(H^2 L))=hM .                            \tag{A1}
$$

**Theorem.** For each such fixed choice and every general real $Z$
on (A1), there exist two distinct real positions $\ell_1,\ell_2$
with $p$ positive at both, realized by actual products over $V$,
giving simultaneously

* the six-product C output at the **first** position with every
  row from 32 through 16 equal to the corresponding row of $Z$,
* the seven-product output with every row from 44 through 18
  equal to the corresponding row of $Y$.

The four prefix products and the first degree-24 product are shared.
The $V$ readout can be made independently at each output, so rows
$12,8,4,2,1,0$ can also be matched in both. Generality excludes
a proper algebraic subset of the compatible $Z$ space, which can
depend on all the fixed data including $\ell_1$. We specify it by
nonvanishings in §4. The second position is chosen by the proof.
There is no assertion for arbitrary simultaneous prescriptions
of both positions or of the remaining lower rows.

## 2. The quotient forced by the C output

A six-product C output at the first position is a member of
$$
       (P_{\ell_1}+V)(H+E)+V ,
$$
where $P_{\ell_1}$ is the actual product congruent to
$F+\ell_1G$ modulo $V$. Write
$$
 f=[Z/T^2-H-\theta H/L]_{>0}
     =s_0 L+p_2^*X^2+p_3^*X,\qquad
 \mathbf v=(p_2^*-s_0 U,\ p_3^*-s_0 D).
$$
The expression for $f$ has no row above 4 and no cubic by the
logarithmic head. Let $S=H+f$. For a vector $\mathbf b=(b_2,b_3)$
use $\mathbf b\cdot X=b_2X^2+b_3X$ in the following formulas.

Modulo $\Pi_8$, the polynomials through degree eight, we have the
unique decomposition
$$
 Q_S(Z)\equiv
 T^2+\theta TH + b_Z TL+ T(\mathbf d_Z\cdot X)
     +M H^2+\tau_Z T+H(\mathbf m_Z\cdot X).                       \tag{A2}
$$
To check it first subtract $S(T^2+\theta TH)$ from $Z$.
After division by $T^2$ no positive powers or residue are left,
since $f/L$ has no residue. Thus this difference has degree at most
24, with row 23 absent. The corresponding quotient by $S$ has
degree at most 16 with no row 15. With $M$ specified, choose $b_Z$
at row 16, $\mathbf d_Z$ at 14,13 and $\tau_Z$ at 12.
Row 11 now vanishes by the last residue in (A1). Indeed after
multiplication by $S$ and division by $H^2 L$ all the displayed
columns except $H^2$ have zero residue. In the $TL$ column use
$SL/H=L+fL/H$, with the second term of degree at most zero and
no residue. The $H^2$ column has residue $h$. The leading unremoved
row 11 would contribute its own coefficient to this residue.
The remaining $\mathbf m_Z$ are determined at rows 10,9.

On adding a real constant $\lambda$ to $S$, polynomial division gives
$$
 Q_{S+\lambda}(Z)\equiv Q_S(Z)-\lambda(TL-fL^2+\theta T)
                                  \pmod{\Pi_8}.                 \tag{A3}
$$
Indeed quadratic and higher changes have degree at most 8 and
$Q_S(Z)/S$ agrees with $TL-f L^2+\theta T$ above that degree.
Also $fL^2\equiv s_0T+H(\mathbf v\cdot X)\bmod\Pi_8$.
Thus in (A2) the coefficient on $TL$ becomes $b_Z-\lambda$,
the vector $\mathbf d_Z$ stays fixed, and $\mathbf m_Z$ becomes
$\mathbf m_Z+\lambda\mathbf v$.

In HIGH-PAIR-44 write $\mathbf r=(r_2,r_3)$,
$\mathbf x=(x_2,x_3)$, $\mathbf y=(y_2,y_3)$ and
$\mathbf p^0=(p_2^0,p_3^0)$. The identities preceding (11) there give
$b=b(0)-t$ and $\mathbf p^0$ independent of $t$. They follow
also by varying $G$ by $tT$ in §1, since the term $-t TL$
changes $b$ and the remaining nonold terms have degree at most ten.
The first mark has $\mathbf d_1=\mathbf p^0+\ell_1\mathbf r-\mathbf x$.
Set
$$
 \lambda_0=b_Z-b(0)-\ell_1 r,\quad
 \lambda=\lambda_0+t,\quad
 \mathbf x=\mathbf p^0+\ell_1\mathbf r-\mathbf d_Z .
$$
Then (A2)–(A3) require the two $HX^2,HX$ coordinates of the first
mark to equal $\mathbf m_Z+(\lambda_0+t)\mathbf v$.
By §1 equation (2) of HIGH-PAIR-44 we can and must use
$$
 \mathbf y=\mathbf m^0(t)+(\ell_1-c)\mathbf x-
                      \mathbf m_Z-(\lambda_0+t)\mathbf v .        \tag{A4}
$$
Consequently the first two remaining input-difference coordinates
in (3) there are forced to be
$$
 \mathbf C_1=\mathbf c+\boldsymbol\beta t,\quad
 \mathbf c=\frac{\theta\mathbf d_Z-2(\mathbf m_Z+\lambda_0\mathbf v)}{A_1},
 \qquad \boldsymbol\beta=-2\mathbf v/A_1, \qquad
 A_1=\sqrt{p(\ell_1)}>0 .                                        \tag{A5}
$$
These are the two rows which have to be imposed jointly.

## 3. An equation on the second point of the conic

Use $\Delta=\ell_2-\ell_1\ne0$ and let $A_2$ be a **signed**
square root of $p(\ell_2)$, to be selected along with $\Delta$.
It is important to allow both signs when taking the limit below.
The sign can later be reversed by exchanging the second pair of
inputs, which also reverses its other difference coordinates.
Equation (3) of HIGH-PAIR-44 gives
$$
  A_2\mathbf C_2-A_1\mathbf C_1
       =\Delta(\mathbf D+\Delta\mathbf r),\qquad
  \mathbf D=\mathbf d_Z+\theta\mathbf r-2\mathbf x .              \tag{A6}
$$
This identity involves no $t$ on the right. Indeed the two rows
are $(a+\ell_i)\mathbf d_i-2(\mathbf m+\ell_i\mathbf x)$,
and $\mathbf d_2=\mathbf d_1+\Delta\mathbf r$.

We solve first the limiting equations $\mathbf C_1+\mathbf C_2=0$,
then justify the limit in §5. After multiplying by $A_2$, the vector
equation is
$$
 (A_1+A_2)(\mathbf c+\boldsymbol\beta t)
                   +\Delta(\mathbf D+\Delta\mathbf r)=0.          \tag{A7}
$$
For the determinant of two columns in $\mathbb R^2$ put
$$
 H_0=\det(\boldsymbol\beta,\mathbf c),\quad
 H_1=\det(\boldsymbol\beta,\mathbf D),\quad
 H_2=\det(\boldsymbol\beta,\mathbf r).
$$
These scalar symbols are local and are unrelated to coefficients of
the octic. Taking the determinant with $\boldsymbol\beta$ gives
$$
          H_0(A_1+A_2)+\Delta(H_1+\Delta H_2)=0.                 \tag{A8}
$$
Use the secant parameter $s=(A_2-A_1)/\Delta$, and let
$\omega_0=\ell_1+a_0$. Then
$$
 \Delta=\frac{2(\omega_0-A_1s)}{s^2-1},
 \qquad A_2=A_1+s\Delta,\qquad A_1^2-\omega_0^2=\delta\ne0.
$$
These formulas impose $A_2^2=p(\ell_1+\Delta)$ exactly.
Multiplication of (A8) by $(s^2-1)^2/2$ gives the real cubic
$$
 P(s)=\{H_0(\omega_0s-A_1)+(\omega_0-A_1s)H_1\}(s^2-1)
             +2H_2(\omega_0-A_1s)^2.                           \tag{A9}
$$

## 4. A simple admissible root and the order of the quantifiers

Require $\boldsymbol\beta\ne0$ and $H_0\ne0$.
Fix these and $H_2$ for the moment, allowing $H_1$ to vary.

* For $H_2\ne0$ the cubic has full degree and nonzero
  discriminant except at finitely many $H_1$. Indeed after division
  by $H_1$ its limit as $|H_1|\to\infty$ is
  $(\omega_0-A_1s)(s^2-1)$, with three simple roots.
  Also $P(\pm1)\ne0$.
* For $H_2=0$ discard $s^2-1$ in (A9) and solve the bracket,
  a genuine linear equation outside one value of $H_1$.
  Avoid also the finitely many $H_1$ giving roots $1,-1$ of the
  bracket.

In both cases the remaining polynomial has a simple real root.
No root can have $\omega_0-A_1s=0$, since $H_0\delta\ne0$.
Thus $\Delta\ne0$. The conditions $A_2=0$ or $A_2=-A_1$
exclude at most finitely many other $s$, none at $\omega_0/A_1$.
Each of them with $s^2\ne1$ eliminates only one value of $H_1$
by (A9). These exclusions are algebraic, for example by taking
resultants with the numerators of $A_2$ and $A_2+A_1$.
Consequently we can choose a simple real root with
$A_2(A_2+A_1)\ne0$. In particular $p(\ell_2)>0$.

The exclusions are proper on the asserted compatible target
space. Indeed the logarithmic head fixes $Z_{30},Z_{29},Z_{27}$,
and the scalar residue equations uniquely fix $Z_{23},Z_{19}$
in that order, leaving all other centered coordinates free.
At fixed $Z_{28}$ the two entries $Z_{26},Z_{25}$ vary
$\mathbf v$ freely by triangular division. After these choices
the entries $Z_{22},Z_{21}$ vary $\mathbf d_Z$ freely and
therefore also $\mathbf D=3\mathbf d_Z+\theta\mathbf r
-2(\mathbf p^0+\ell_1\mathbf r)$. Finally $Z_{18},Z_{17}$
vary $\mathbf m_Z$ freely and hence can hold $\mathbf c$ fixed
or prescribe it independently. Thus the indicated variation of
$H_1$ at fixed nonzero $\boldsymbol\beta,H_0$ is available.
If $\mathbf r\ne0$ one may simply exclude $H_2=0$ on general
targets. If $\mathbf r=0$ the second case applies identically.

At an admissible simple root, (A8) is equivalent to solvability
of (A7) for $t$, with a unique real solution by the nonzero
column $(A_1+A_2)\boldsymbol\beta$. The two equations in (A7)
have invertible differential in $(t,s)$. In fact the determinant
with that first column of the $s$ derivative equals
$(A_1+A_2)$ times the derivative of the left side of (A8).
The latter is $2P'(s)/(s^2-1)^2\ne0$ at the selected root.
This also works in the linear case since the discarded factor
is nonzero there.

## 5. From the limiting system to two finite real marks

Use $\epsilon>0$ and put
$$
         B_1=\epsilon^{-1},\qquad
         B_2=-\epsilon^{-1}+\epsilon q .
$$
Here $B_i$ are the $L$ coordinates of the input differences
in HIGH-PAIR-44. All of $\mathbf x,\mathbf y,\mathbf C_i$
are determined by (A4)–(A6) and the preceding choices.
For each expression with two indices use $\nabla$ for the
second value minus the first. Subtract the two instances of
equation (4) there, multiply by $\epsilon/2$ and take the
two entries together. The result is
$$
 0=\mathbf C_1+\mathbf C_2-\epsilon^2 q\,\mathbf C_2
   +\epsilon\left\{
         \nabla(b_i\mathbf d_i)-2\Delta\mathbf y
       -\tfrac12(U,D)\nabla(b_i^2)
       +(U,D)(-q+\epsilon^2 q^2/2)\right\}.                     \tag{A10}
$$
In the same notation the difference of the two instances of (5)
there is
$$
 0=\nabla(2d_{i2}d_{i3}-hb_i^2-2C_{i2}C_{i3})
                 -4\Delta n_6+h(-2q+\epsilon^2q^2).              \tag{A11}
$$
The coefficient $n_6$ comes from the row-7 constraint on $F$ in
HIGH-PAIR-44 §1 before imposing the two square tests. It depends
analytically on the bounded data and does not involve the
unknown $m_4,m_5,m_6$ or the large $B_i$.

The two entries of (A10) at zero are exactly (A7) divided by
$A_2$. By §4 their derivative in $(t,s)$ is invertible.
They have zero derivative in $q$ there. Equation (A11) at zero
is affine in $q$ with derivative $-2h\ne0$. Hence after choosing
its unique solution the total three-by-three derivative is
invertible. The implicit function theorem gives solutions
at every sufficiently small $\epsilon>0$ with distinct finite
positions and $A_2\ne0$. We have used the undivided equations
(4),(5), so no divisions by their possible elimination pivots
are needed.

The first instances of (4),(5) now give $m_4,m_5,m_6$
exactly. The linear readout inversion in HIGH-PAIR-44 §1 and
the two old shifts in its §3 give the actual seven-product output
through row 18, since $A\ne0$ and $j=-h\delta/4\ne0$.
The two product classes modulo $V$ are unchanged by the shifts.

For the six-product output, (A2)–(A5) imply
$$
 Q_{S+\lambda}(Z)-P_{\ell_1}\in V+\Pi_8 .
$$
Choose the $T$ coefficient of the old shift of $P_{\ell_1}$
to remove row 12 in this difference. After multiplying by
$S+\lambda$, the residual has degree at most 16, because the
division remainder has degree at most seven. The $H$ coefficient
of the same shift then removes row 16 by monicity. Finally each
output has independent free readout on $V$. This proves the
theorem without an assertion that the new lower rows or the
weights stay bounded as $\epsilon$ tends to zero.
