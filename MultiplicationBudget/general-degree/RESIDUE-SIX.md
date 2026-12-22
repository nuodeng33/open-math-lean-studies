# Six quotient entries left at every degree-56 target

Continue the notation of [RESIDUE-THREE](RESIDUE-THREE.md), [RESIDUE-FIVE](RESIDUE-FIVE.md) and
[RESIDUE-SEPARATION](RESIDUE-SEPARATION.md). All polynomials are real, with $N$ centered
monic of degree 56. The monic twelve $D=H(L+j)+f+t$ is allowed
to move. Put $Z=\pi_D N,\ R=\rho_D N$.

**Theorem.** Independently prescribe the six ordinary coefficients
of $Z-Y$ at
$$
                         17,16,15,14,13,11.
$$
At every $N$ there are two genuine distinct parallel product marks,
an actual seven-product output $Y$ on their six-product space $W$,
and $w_*\in W$ with $\rho_D w_*=R$, for which these prescriptions
hold and the only other possible nonzero entries of $Z-Y$ are
$$
                             10,9,7,6,5,3 .
$$
Either sign of $R_{11}/h$ is possible, on either signed tail
of the large parameter $s$. One may also prescribe any fixed
nonzero value of $s\ell$ for the mark separation $\ell$.
With the six prescriptions zero the actual upper product
$D(Y-\pi_Dw_*)+w_*=N-D(Z-Y)$ matches the whole remainder
and all ordinary coefficients through degree **23**.
For general $N$ the last six defect entries range over a set
with nonempty interior. Neither this assertion nor either sign
choice suffices to put zero in that set.

The proof has two parts. First take the first derivative at
$s^{-1}=0$ after imposing the first five quotient rows. Then
move one head parameter as well as the divisor to solve the extra
equation at fixed $N$. The final implicit solve uses a large
**finite** divisor scale before sending $s$ to either infinity.
The [exact verifier](residue_six.py) uses the common [reversed series](residue_five.py). See the [local replay](separated-defects-replay.txt). The normal calculation is also used in [DEFECT-SECONDARY](DEFECT-SECONDARY.md).

## 1. A sixth residue functional

Write $E_j=[X^j]\,(Z-F'G')$, $M_i=[X^{-i}]J\Delta$ as in
RESIDUE-THREE (6), where $\Delta=xS+y\psi+z_0+C_-$.
Put $k=(U,V_1)$, $l=(V_1,U)$, $K=l\cdot k=2UV_1$.
To avoid confusion $V_1$ always denotes the second component
$v-2e$, and $V$ denotes the polynomial space.
Use $A,B$ for the two mark shapes and $i,i'$ for their
two-vectors as there. Denote the actual octic coordinate of
$B$ by $\tau$. At reciprocal scale zero it equals
$\theta/3$. Write
$$
    \mathfrak d=\delta-\theta^2/3,\qquad
    C_{11}^{\rm res}=\operatorname{res}(L^2 J\Delta).
$$

Under the first five zero equations one has exactly
$$
                 E_{11}=M_9-2deM_4=C_{11}^{\rm res}.               \tag{1}
$$
For arbitrary fixed prescriptions of those five entries the
difference $E_{11}-C_{11}^{\rm res}$ is bounded and analytic
in $s^{-1}$. To verify this, use
$$
 Z-F'G'=C(J\Delta-u')-x^2 C+(u'+x^2)\Delta-b\Delta^2 .
$$
Write $[C]_+=TS+nH^2+R'$ where $R'$ has degree at most
12 and no eleventh row. This is the unique cross representative
of [CATALAN-TAIL](CATALAN-TAIL.md) §2. The $T$ coordinate of $u'$ is $x$.
In the last three terms the eleventh coefficient is exactly
$[H^2]_{11}(E_{16}-M_4)$. Indeed $-x^2 TS$ cancels $x^2 TS$,
and $HS,S^2,H^2$ agree at 11, as the extra terms have degree
at most 12 with the eleventh row missing. The term $xyT\psi$
has $[T\psi]_{11}=[H^2]_{11}-h$, and $xTC_-$ contributes
$xhy$. The latter cancels the discrepancy.
In the first term of the identity use $M_1=M_2=0$ and
$$
 C_{18}=2u+d,\quad C_{17}=2v+e,\quad
 C_{15}=[H^2]_{11}+2dv+2eu .
$$
If the first five rows vanish, $M_3=M_5=0$ and
$(M_6,M_7)=-(d,e)M_4$ by RESIDUE-SEPARATION (3).
This proves (1) by substitution, including its second equality
by expanding $L^2$. More generally $M_3,M_5$ and
$(M_6,M_7)+(d,e)M_4$ are bounded analytic after these five
prescriptions, and so are $C_{14},\ldots,C_{18}$. This proves
the bounded-error version.

## 2. The first jet after imposing five rows

At the limiting solution keep $U,V_1,\alpha,\theta,h,\mathfrak d$
nonzero and $h\ne UV_1$. No negative sign of $\delta$ is
needed, since only the simple choice $\tau=\theta/3$ is used.
The limiting data as in RESIDUE-FIVE are
$$
 c_*=a=c=0,\quad r=1,\quad m=\alpha(U,-V_1),
 \quad i=z=m/2,\quad y_3=0,\quad
 x_3=\frac{2\alpha^2 UV_1}{h\mathfrak d},\quad z_5=-x_3 .           \tag{2}
$$
First solve the divided square equations and the five quotient
equations, leaving the three low readout equations and the scalar
divisor constraint for later. The nonzero derivatives are precisely
those in RESIDUE-FIVE §5. The three high readout equations may be
included by solving for $\nu,i'$ with $R_a\tau\ne0$, where
$R_a=R_{11}/h$. At the limit this gives
$$
               i'=\tau(R_b/R_a-i),\qquad \nu=R_a/\tau .           \tag{3}
$$
The arbitrary prescribed five rows change no first derivatives
with respect to $\varepsilon=1/s$ at zero.

The needed jet formula is
$$
 \boxed{\quad
 \left.\frac{K E_{11}}{s^5 x_3}\right|_{\varepsilon=0}
   = 5h\,l\cdot F +4h\,l\cdot i'+\mathcal P,\qquad
     F=(f_2-df_4,f_1-ef_4) .\quad}                                \tag{4}
$$
The expression on the left is analytic at zero on the preceding
implicit solution. Here $\mathcal P$ is independent of $f,t,i'$
and $b_L$. It is polynomial in
$$
    d,e,U,V_1,h,\alpha,j,H_4,H_2,H_1,\theta,\delta,
        E^0_2,E^0_3 ,
 \qquad E^0_j=[X^{-j}]\frac{N}{(H(L+j_{\rm div}))^4},
$$
where $j_{\rm div}$ is the divisor parameter denoted by $j$
elsewhere. In particular no $1/U$ occurs in $\mathcal P$.
The following bound is also useful. Give $U,h$ weight $-1$,
$H_4,H_2,H_1,\theta$ weight one, $E^0_2,E^0_3$ weight two
and $\delta$ weight three, all other variables weight zero.
Every monomial of $\mathcal P$ has weight at most two.

Here is a finite derivation of (4), with the longer polynomial
coefficients specified by exact recurrences. For a series $Q$ let
$$
 \begin{array}{ll}
 A_0(Q)=l\cdot(Q_{-2},Q_{-3}), &B_0(Q)=\operatorname{res}(\psi Q),\\
 W_0(Q)=l\cdot((Q_{-6},Q_{-7})+(d,e)Q_{-4}),&
 C_0(Q)=\operatorname{res}(L^2 Q).
 \end{array}
$$
These four letters are local to the calculation. For $Q=J\Delta$
the leading terms of $A_0/s^5,B_0/s^5,W_0/s^6,C_0/s^6$ are
respectively
$$
 \begin{aligned}
  &-2x_3 l\cdot z+z_5(c_*K-l\cdot m),\\
  &-2x_3 l\cdot z+z_5 c_* h,\\
  &-2(x_3+z_5) l\cdot z+2z_5 g K,\\
  &2z_5((h-K)g+l\cdot z),
             \qquad g=c_*-a .                                     \tag{5}
 \end{aligned}
$$
The first three are from RESIDUE-THREE and RESIDUE-FIVE.
For the fourth, the leading $C_0$ on $J,JS,J\psi,JC_-$ at
orders $1,3,3,6$ is $2((h-K)g+l\cdot z),0,0,0$ respectively,
with no higher terms. These are checked below. In particular all
four expressions vanish at (2).

Let $A^\circ,B^\circ,W^\circ,C^\circ$ be the first explicit
corrections in these expressions, holding the shapes fixed at (2).
In computing them one can take $x=x_3 s^3,y=0,z_0=-x_3s^5$.
Indeed the four functionals on $J,JS$ at the corresponding
leading orders vanish individually at (2), and $J\psi$
has lower order. For the divided low square equations take
left minus right and divide by $4(c-a)$. In the pair projected
against $l$, and in the final cubic entry, use $e_1,e_3$
for the first explicit corrections. They are
$$
 \begin{aligned}
 e_1&=-l\cdot(i'+\gamma_c^{(1)})+b_L K,\\
 e_3&=h b_L+J_0(i,z)-\gamma_g^{(1)} ,
 \end{aligned}                                                     \tag{6}
$$
where $\gamma^{(1)}=[s^1]\gamma$ is taken in the product basis of
RESIDUE-FIVE (5), and $J_0$ is the symmetric two-vector pairing.
To see this differentiate that square identity in $c$ at $c=a=0$,
$r=1$. Then $A'=A-\varepsilon B$ and
$$
 \partial_c A'_H=-\varepsilon+O(\varepsilon^2),\qquad
 \partial_c A'_{21}=\varepsilon(-S_{{\rm cross},21}+2z)
                                  +O(\varepsilon^2).
$$
These follow from the first three rows, since
$[s^1]\gamma_a=0,\ [s^1]\gamma_b=z$.
The quartic derivative is exactly two.
In the low pair the $S_{{\rm cross},L}i$ term vanishes on
projection, and in the cubic the two $S_{{\rm cross},21}$
terms cancel. This gives (6).

To eliminate implicit derivatives put
$M=(l\cdot m)', R'_{\rm jet}=(l\cdot z)'$ at zero and abbreviate
$R'_{\rm jet}=D_z$. Primes now denote $\varepsilon$-derivatives
along the solution. The five zero derivatives from the two divided
squares, then the first three expressions of (5), are
$$
 \begin{aligned}
 0&=M-2D_z-c'K+e_1,                  &0&=-h c'-D_z+e_3,\\
 0&=-2x_3 D_z-x_3(c_*'K-M)+A^\circ, &
 0&=-2x_3 D_z-x_3 c_*'h+B^\circ,\\
 0&=-2x_3 g' K+W^\circ .
 \end{aligned}
$$
Thus the derivative of the last expression, including its explicit
term, is
$$
 \lim \frac{E_{11}}{s^5}
 =C^\circ-\frac{h-K}{K}W^\circ-2B^\circ
                  +2x_3e_3-\frac{2h}{K}(x_3 e_1-A^\circ).        \tag{7}
$$
This also proves analyticity in (4) by division by
$\varepsilon$ after (5).

## 3. Exact coefficient check of (7)

Use ordinary reversed coefficients of $C,J$ with $s$ weight
four. For a product $Q=J Q_1$ define the four-vector
$$
      \mathcal V(Q_1,p)=([s^{p-1}]A_0(Q),[s^{p-1}]B_0(Q),
                              [s^p]W_0(Q),[s^p]C_0(Q)).
$$
Then
$$
 (A^\circ,B^\circ,W^\circ,C^\circ)
   =x_3(\mathcal V(S,2)-\mathcal V(1,0))+\mathcal V(C_-,5).
$$
Write $a_i,b_i,w_i,c_i$ for the vector entries multiplying
$x_3^i,\ i=0,1$. The two needed polynomial reductions are
$$
 \begin{aligned}
 r_0&=K(c_0-2b_0)-(h-K)w_0+2h a_0
                       =4\alpha^2 U^2 V_1^2,\\
 r_1&=K(c_1-2b_1+2e_3)-(h-K)w_1-2h(e_1-a_1)\\
    &= h(l\cdot F+4l\cdot i'-V_1 E_2-U E_3)+P_0,
 \end{aligned}                                                     \tag{8}
$$
where $E_a=[X^{-a}]E_*$ locally in (8), distinct from the product error notation. The polynomial $P_0$ is independent
of all $E_a,f,t,i',b_L$ and satisfies the stated weight bound.
For direct verification the input $E_*=Z/D^3$ is required only
through its thirteenth drop. The last coefficient is
$h\delta-jh\theta-d E_3-e E_2$, from
$\operatorname{res}(E_* D/H)=h\delta$.
Use $P=(D+sA)(D+B)$ and $b=-s+\theta-2\tau+
d_\tau/s+(2\theta-5\tau)d_\tau/s^2+O(s^{-3})$.
Compute $C$ successively from $C P+b C^2=D^3 E_*$
through drop 33, then $J=P/C+2b$ through drop 21.
At drop $i$ one need only retain $s^a$ with $i-4a\le13$.
All factors have nonnegative $i-4a$ after using the four-drop
shift for $b$, so this truncation is exact. The largest
required weight is $33-4\cdot5=13$ from $J C_-$.
The low $\gamma^{(1)}$ in (6) is found by subtracting
$H(z\cdot X)$, then the eighth pivot $H$, then $LX^2,LX$
from $[s^1]C$. The twelfth row of this series is zero at (2).
The supplied verifier checks (5)'s last row and (8) by these
recurrences, including the weight bound term by term.

Finally $(E_2,E_3)=(E^0_2,E^0_3)-4F$ since
$N/(H(L+j))^5$ has degree $-4$ and drops $-d,-e$.
Substitute (8) into (7) after multiplication by $K/x_3$.
The additional $r_0/x_3=K h\mathfrak d$ obeys the same
weight bound, proving (4).


## 4. A moving head and four divisor equations

Fix $V_1\ne0$ and $\alpha\ne0$. Use
$$
       U=\kappa V_1/p,\quad
       f=b_4p^8X^4+c_2p^{10}X^2+p^{11}X,\quad t=b_0p^{12},
                                  \qquad p\longrightarrow+\infty .
                                                                    \tag{9}
$$
The four unknowns are $\kappa,b_4,c_2,b_0$.
The two limiting values of $\kappa$ below are nonzero.
The head solve gives $d,e,u,v,w$ bounded with
$$
 h=\frac{[N]_5+[N]_2[N]_3/14}{5}+\frac9{14}UV_1,
$$
where brackets denote logarithmic drops. Thus $h\ne0$ and
$h\ne UV_1$ for all sufficiently large finite $p$ near
either limiting value. This includes the exceptional head
where the first summand is zero.

Use the unique triangular solve of RESIDUE-THREE §6 to impose
$c_*=0,\ m=\alpha(U,-V_1)$ at the limit (2).
The three low entries of $H$ are independent of $j$.
Indeed at fixed $H$, $\partial_j\theta=-4$ and
$\partial_j E_*=-4H E_*/D$, whose polynomial head through
degree one is $-4\psi$ modulo constants. Hence $c_*,m$
do not change with $j$. Thus
$$
  \theta=\theta_0-4j,\qquad \delta=\delta_0-3\theta_0 j+6j^2.
$$
All coefficients here are rational in $U$ with $V_1,\alpha,N$
fixed. Choose a fixed $j$ avoiding the at most three values
which make $\theta$ or $\delta-\theta^2/3$ zero identically
in $U$, using the respective nonzero linear and quadratic
coefficients. These functions are now nonzero for all sufficiently
small nonzero $U$.

When $h$ has nonzero limit the head variables including
$\theta,\delta$ are bounded. In the exceptional case
$\theta=O(p)$ by the independent formula of RESIDUE-THREE (14)
evaluated at zero low entries of $H$. Then
$H_4,H_2,H_1=O(p)$ by the triangular solve. To see this last
bound note that through drop seven no product of two of those
three entries can occur. Also $E^0_2,E^0_3=O(p^2)$ since
they use drops ten and eleven. In the numerator of
$\delta=\operatorname{res}(N/(H^4(L+j)^3))/h$ the thirteenth
drop has at most two large factors. Three such factors can only
have drops $4,4,4$, and the extra single drop is absent.
Thus $\delta=O(p^3)$. By (4) we have
$\mathcal P=O(p^2)$ even on this exceptional head.
All bounds just stated are Laurent bounds in $p^{-1}$, with
analytic coefficients in the other parameters near the points
in question.

Let $a_i=[X^i]\operatorname{rem}(X^{56},
X^{12}+b_4 X^4+c_2 X^2+X+b_0)$. Monic division gives
$R_i/p^{56-i}\to a_i$ analytically. Even the growing entries
of $H$ vanish after the required scaling, as they occur first
at drop four. Then $\Phi/p^{49}\to a_7$.
Use the same off-locus convention $R-\Phi X^7$ as in
RESIDUE-FIVE. Impose the two remaining low readout conditions
of that note and now (4) equal to zero:
$$
 \begin{aligned}
  0&=l\cdot R_c,\\
  0&=R_g-J_0(i,R_b)+R_a J_0(i,i),\\
  0&=L_*=5h l\cdot F+4h l\cdot i'+\mathcal P .
 \end{aligned}                                                     \tag{10}
$$
The use of $l\cdot R_c=0$ is equivalent to
$\det(i,R_c)=0$ since $i=\alpha(U,-V_1)/2$.
Take $a_{11}\ne0$, verified in §5. Hence $R_a\ne0$
at the large finite points and (3) is legitimate.

To compute the limits write
$$
 R_c=C^0+R_a(F+C^H),\qquad
 R_g=G^0+R_a(l\cdot F-h f_4+G^H).                                  \tag{11}
$$
Here $C^0,G^0$ are obtained from rows below 11 using the
fixed columns of RESIDUE-FIVE §3, and $C^H,G^H$ are independent
of $f,t$. For (11) divide $H=(L+j)Q+J_H$ with $Q=\psi+$
constant. Then $-\rho_D H^2=Q(f+t)-HJ_H$.
Modulo $H,E$, $QL=-hX^3$, and $Q(X^2,X)$ gives the two
columns with low coordinates $(I,l)$. This proves the
$F$ and $-hf_4$ terms exactly. The remaining terms
from $-HJ_H$ give $C^H,G^H=O(p^2)$, even on the
exceptional head. In detail $J_H=hX^3+J_{\le2}$ with
$J_{\le2}=O(p)$, whose product with $H$ is already among
the old and $R_b$ columns.

The bounds on the fixed columns give
$$
 \frac{C^0_1}{p^{50}}\to a_6,\qquad
 \frac{C^0_2}{p^{51}}\to a_5,\qquad
 \frac{G^0}{p^{53}}\to a_3,\qquad
 R_b=O(p^{47}),\quad l\cdot R_b=O(p^{47}).
$$
For example the uncorrected $R_b$ columns use $R_{10},R_9$
of orders 46 and 47. The octic pivot has order at most 48, and
each lower entry of the three fixed columns grows at most as
$p$. Subtracting $LX^2,LX$ uses bounded cubic coefficients.
The extra contribution to $R_b$ coming from
$-R_a HJ_H$ is $O(p R_a)=O(p^{47})$.
The seventh-row adjustment affects none of these columns.
Since $R_a$ has order at most 46 and at least 45, (3)
also gives $i'=O(p^3)$.

Use the following invertible row operations on $\Phi$ and (10).
The limits are analytic in $p^{-1}$.
$$
 \begin{array}{c|l}
  \text{expression} & \text{limit}\\ \hline
  \Phi/p^{49}&a_7\\
  L_* /(5hV_1p^{10})&c_2+\kappa\\
  (l\cdot R_c-R_a L_*/(5h))/(V_1p^{50})&a_6+\kappa a_5\\
  (R_g-l\cdot R_c-J_0(i,R_b)+R_aJ_0(i,i))/p^{53}
                                      &a_3-b_4 a_{11}.
 \end{array}                                                       \tag{12}
$$
In the third row the $R_a F$ term cancels exactly.
Indeed the remaining terms multiplying $R_a$ in that row
are $O(p^3)$, using $\mathcal P/h=O(p^3)$.
In the last row use $h R_a=R_{11}$. The estimates are uniform
near either limiting root, including the exceptional head.

## 5. Nonsingularity, both signs, and finite products

In this paragraph abbreviate $b=b_4,\ c=c_2,\ f_0=b_0$.
The first equation is
$a_7=-10b(6bcf_0+b+2c^3)=0$.
Take $b,c\ne0$ and set
$$
             x=b/c^3,\quad f_0=-(x+2)/(6xc),\quad\kappa=-c.
$$
Direct polynomial division gives
$$
 \begin{aligned}
 a_6-c a_5&=c^5(15x^2-20x-28)/3,\\
 a_3-b a_{11}&=5c^2(18c^{11}x^4+x-4)/3,\\
 a_{11}&=-(60c^{11}x^5+x^2-4)/(3cx^2).
 \end{aligned}
$$
Thus
$$
         x=(10\pm2\sqrt{130})/15,\qquad
              c^{11}=(4-x)/(18x^4)>0 .
$$
The roots have $x$ in $(-1,0)$ and $(2,3)$, respectively.
The two signs of $a_{11}$ are opposite, since its numerator
after substitution, before the minus sign and multiplied by
three, is $-7x^2+40x-12$. The two values of $h$ have the same
sign for large $p$, since their limits agree off the exceptional
head and $\kappa=-c<0$ on it. Both signs of $R_a$ result.
The four-equation solve is nonsingular by the successive
substitutions for $f_0,\kappa,x,c$, each with nonzero derivative.
Thus (12) supplies finite exact solutions at every sufficiently
large $p$ by the implicit function theorem.

Keep such a $p$ fixed. The first solves of §2 are nonsingular.
The remaining component of $R_c$ along $i$ determines
$\omega$ uniquely using $\nu\ne0,\ i\ne0$. The three rows
in (10) and $\Phi$ then have the four nonzero pivots just
proved. At finite $s$ use the last quotient equation in the
form $K(E_{11}-q_{11})/(s^5 x_3)=0$, after imposing the first
five rows. Its limit (4) is unchanged by any fixed $q_{11}$.
Finally $s\ell$ has derivative $-2$ in $b_L$ at zero
reciprocal scale, by RESIDUE-SEPARATION (1). That derivative
still applies since the preceding limiting solves, including (4),
are independent of $b_L$, apart from $\omega$ in the low
readout. Consequently a prescribed nonzero $s\ell$ supplies
the last transversal equation. The analytic implicit function
theorem gives the true products at either sufficiently large
finite sign of $s$, for every $N$, with any prescribed six
entries. The ordinary readout of the six old pivots gives the
stated defect support and the lower exact remainder as claimed.

For completeness the free parameters with all six prescribed
entries zero may be taken to be $V_1,\alpha,j,p,s,b_L$,
retaining a neighborhood where the separation is nonzero.
They are recovered from the ordered upper chart of RESIDUE-FIVE
and the six remaining defect entries. Indeed these give $N$,
the entire $D,H,L$, then $V_1,j,p$ using $f_1=p^{11}$,
and $s,b_L$ from the first two operand shifts. For $\alpha$
use $m_1/U$ as the coordinate also during the finite solve.
Hence the obtained $55+6$ parameter map has a smooth left
inverse and is locally open. The determinant for the map from
the ordered chart times the remaining six errors to $N$ times
those same errors is rational and generically nonzero, by setting
the errors to zero as in [RESIDUE-PAIR](RESIDUE-PAIR.md) §5. Its exceptional locus
has dimension at most 60 and hence dimension at most five on a
general fiber at $N$. Thus on the open six-dimensional pieces
just obtained, the remaining coefficients have independent
variation at general points for general $N$.
