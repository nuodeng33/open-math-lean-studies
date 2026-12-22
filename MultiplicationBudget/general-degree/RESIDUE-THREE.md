# Three more real rows on the same divisor and residue construction

Use the notation of [RESIDUE-PAIR](RESIDUE-PAIR.md), including $\mathcal B$, $H,L,T,D$,
$\delta,\theta$, the product coordinates and $E_*=Z/D^3$.
Throughout $N$ has degree 56 and $Z=\pi_D N$ has degree 44.
Coefficients of the quotient are numbered by ordinary degree.
Let $\mathcal T_a$ be the subspace of $\mathcal T$ from (2) there
retaining just its monomials of degree $\le a$.

**Theorem.** The following assertions use actual positive real marks.
There is always a readout $w_*$ in the same six-product space
$W$ used by the seven-product factor such that
$\rho_D w_*=\rho_D N$. No assertion that $\rho_D N\in W$ is needed.
In each case the resulting full eight-product output is
$N-D(Z-Y)$ as in RESIDUE-PAIR, and $Y$ is the seven-product
output with those two marks.

* At every general real $(N,D)$ on the divisor constraints (1)
  of RESIDUE-PAIR, $Z-Y\in\mathcal T_{16}$ is possible. This adds
  row 17 to the earlier result, keeping the original mark scaling.
* With a second scaling, at every general such $(N,D)$ in the
  region $\delta<0$ one can have $Z-Y\in\mathcal T_{15}$.
  Thus the quotient can be matched through row 16 in this region.
* For every general real $N$ one can choose genuine divisors and
  marks with $Z-Y\in\mathcal T_{14}$. Thus only nine quotient
  entries remain, at $14,13,11,10,9,7,6,5,3$. The actual upper
  polynomial then agrees with $N$ through row **27**, and its
  entire remainder modulo $D$ is correct.

The earlier two assertions concern general **fixed** divisors on
the indicated locus. In the last assertion the divisor may move.
Each construction admits either sign of the large variable $s$,
the leading shift of the first operand in its octic coordinate.
The indicated equations are solved at finite values. There is no
assumption of full real coverage at degree 44 or 56.

## 1. A second scale of the two marks

Write $k=(U,V_1)=(u-2d,v-2e)$, $l=(V_1,U)$ and
$\psi=L+k\cdot X$. Keep the notation $J_0(x,y)=x_1y_2+x_2y_1$
for the symmetric pairing of two-vectors. Here $J$ without
subscript denotes the series $(P+2b C)/C$.
Use
$$
 A=H+a L+i\cdot X,\quad B=\tau H+b_L L+i'\cdot X,\quad
                 P=(D+s A)(D+B) .
$$
The previous construction is included by allowing every entry
of this $B$ to depend analytically on $s^{-1}$ and vanish at
$s^{-1}=0$. For now let $B$ be bounded with general finite
entries. The quadratic identity RESIDUE-PAIR (13) uses
$a_*=s+\tau$ and $B_H=s\tau$ in its original notation.
Choose the root
$$
 \begin{gathered}
 b=-s+\beta,\qquad \beta=\theta-2\tau+O(1/s),\\
 q_0=\beta+\tau-\theta,\qquad
 2q_0^2-(s+\tau-2\theta)q_0+\delta-s\tau=0 .
 \end{gathered}
$$
The limiting equation after division by $s$ has simple root $-\tau$.
Set
$$
 d_\tau=\delta-2\theta\tau+3\tau^2 .
$$
All expansions below first hold with $B$ fixed and then by analytic
substitution. They use no uniformity over unbounded families of $B$.

Use
$$
 E_*=H+e_4 L+e_{21}\cdot X+\text{constant}+O(X^{-1}),
 \quad c_*=e_4-\theta,\qquad m=e_{21}-\theta k ,
 \quad g=c_*-a,\qquad z=m-i .
$$
The leading mark calculation in RESIDUE-PAIR continues to hold.
Specifically $G=[C]_+$ has bounded cross coefficients and
$s^{-2}G$ modulo $V$ tends to the low three entries
$n=(z,l\cdot z)$ in $\mathcal B$. The square equation now uses
$q(A+B/s+\ell S_{\rm cross}/s)$ and subtracts $4AB/s$ in
coordinates, with the same term $-4\ell\gamma/s^2$ as there.
Use the readout coefficients $\nu/s$ and $\nu\omega/s^2$ on
$P,G$, respectively. Its equations in (8) of RESIDUE-PAIR
are then unchanged with $\lambda=\nu$ and this new $B$.
Consequently (9),(10) of that note still solve the limiting
system, with $c-a\ne0$, $\ell=-r(c-a)$ and
$$
            \tau=R_a/\nu,\qquad
  c=\frac{-r\,l\cdot m}{h(1+r)-r\,l\cdot k},\qquad
  i=\frac{ck+r m}{1+r},\qquad z=\frac{m-ck}{1+r}.              \tag{1}
$$
In particular the limiting $a$ is **independent of $\nu$**.
Indeed $i'$ and the whole left side in (10) there scale as
$1/\nu$. The first column scales by that factor and the other
two are fixed. With $R_a\ne0$ one may vary any nonzero limiting
$\tau$ as a free parameter by taking $\nu=R_a/\tau$.
The analytic solves for the two true marks and the entire
residue are made before solving for $r,\tau$.

## 2. A weighted Laurent expansion

Give $s$ weight four, so that a term $s^a Q(X)$ has cap $b$ if
$\deg Q\le b-4a$ with the coefficient just below this bound zero.
This convention applies term by term in the expansion at
$s^{-1}=0$. All identities used at a specified $X$ coefficient
take only finitely many positive powers of $s$. Write
$$
 F=A/D,\quad M=(1-sF)^{-1},\quad b_0=\theta-2\tau,\quad
 W_0=E_*-A-b_0 A^2/D-2AB/D .
$$
Then $W_0=gL+z\cdot X+\text{constant}+O(X^{-2})$. Indeed
$AB/D$ agrees with $\tau A^2/D$ up to a constant and terms
of order at most $-2$, since $B-\tau A$ is a centered quartic
or lower. The residue of $E_*$ is $\theta h$.

For $C=DA+K$ the exact equation becomes
$$
 \begin{aligned}
 K={}&D(E_*-A)-\beta A^2-AB-s A^2B/D\\
     &+\left((s-2\beta)F-B/D-s AB/D^2\right)K+(s-\beta)K^2/D^2 .
 \end{aligned}
$$
Thus modulo cap eight,
$$
 \begin{aligned}
 C&=DA+P_{16}+P_{12},\\
 P_{16}&=DW_0 M+AB,\\
 P_{12}&=M\left\{-\beta_1 A^2/s+
              (-2b_0 F-B/D-s AB/D^2)P_{16}
                       +sP_{16}^2/D^2\right\},                \tag{2}
 \end{aligned}
$$
where $\beta_1=[s^{-1}]\beta$. The subscripts refer to caps. The first step uses
$M(1-sF)AB=AB$. Further substitutions enter at cap eight
or below. In particular the $s^2$ limit for the mark is the
polynomial part of $W_0 A^2/D$ modulo $V$, giving $n$ as in
RESIDUE-PAIR. Terms of order $s^3$ have cap four in $X$ and
no cubic. The high cross terms are bounded since the $s^1$
coefficient is capped at twelve and has no eleventh entry.

One also has, modulo cap $-4$,
$$
 J=D/A-s+2b_0-\frac{DW_0}{A^2}(1+sF)M .                        \tag{3}
$$
In fact expand $P/C+2b$ to first order in $P_{16}/(DA)$.
The contribution of its separate $AB$ term cancels exactly
the direct $B/A+sB/D$ terms. These calculations also apply
to the previous, smaller second operand by analytic substitution.

## 3. Three scalar equations for the next quotient entries

Write $C_-=C-[C]_+$ and
$$
 S=H+c_* L+m\cdot X,\qquad j_*=(J_{-2},J_{-3})=c_*k-m .
$$
The vector $j_*$ and $J_{-5}$ come exactly from $D/E_*$ because
$J=P^2/Z+3b-b^2Z/P^2+O(X^{-8})$ and all other contributions
have those three coefficients zero. The coefficient $J_{-1}$ is
zero as well. Further
$$
    [JS]_+\in V,\quad [J\psi]_+\equiv -h X^3\bmod V,\qquad
    \operatorname{res}(J\psi)=c_* h,\quad
    J_{-5}=c_*h-(v-e)(j_*)_1-(u-d)(j_*)_2.                    \tag{4}
$$
For the first assertion use $S=E_*-\theta\psi+\text{constant}
-\theta h/X+O(X^{-2})$. The cubic terms cancel in $D S/E_*$.
The other terms of $J$ times $S$ have polynomial parts in $V$.
The statement for $\psi$ follows from $L\psi\equiv-h X^3$
modulo $V$. For its residue, use $D/E_*=L+j-e_4+O(X^{-2})$
and compare the first negative coefficients, or take the
third row of $JS$ after eliminating its $T,H$ terms.
In the last expression the coefficient of $J_{-2}$ is
$v-e$ and that of $J_{-3}$ is $u-d$, precisely as in $\psi$.

The element $S$ agrees up to a constant with the $Q$ in
[CATALAN-TAIL](CATALAN-TAIL.md) §2, by the uniqueness from $[JS]_+\in V$ and
$h\ne0$. Therefore
$$
       \operatorname{res}(JS)=h(\delta+2\theta q_0+3q_0^2)
                            \longrightarrow h d_\tau .       \tag{5}
$$
Here the determinant calculation in RESIDUE-PAIR §7 is used
with its original $B_H=s\tau$. Assume
$(j_*)_1 h d_\tau\ne0$. The following gives the ordinary
six-row solve, without an asymptotic inverse.
$$
 \begin{aligned}
 y&=\operatorname{res}(C)/h,\\
 x&=-\operatorname{res}\big(J(C_-+y\psi)\big)/\operatorname{res}(JS),\\
 z_0&=-[J(C_-+y\psi+xS)]_{-2}/(j_*)_1,\\
 \Delta&=xS+y\psi+z_0+C_-,\qquad u'=[J\Delta]_+,\\
 G'&=C-\Delta,\qquad F'=P+bG'+u'+x^2 .
 \end{aligned}                                                 \tag{6}
$$
By (4) the cubic from $JC_-$ cancels that from $yJ\psi$,
so $u'\in V$ and its $T$ coefficient is $x$. Also
$J\Delta-u'=O(X^{-3})$ and $G'$ lies in $G+V$.
These are genuine operands. Their exact defect satisfies
$$
     Z-F'G'=C(J\Delta-u')-x^2 C+(u'+x^2)\Delta-b\Delta^2 .
$$
Use $M_i=[J\Delta]_{-i}$. The three rows $17,16,15$ vanish
successively exactly under
$$
    M_3=0,\qquad
    E_{16}:= M_4+(\theta+3q_0)x^2+2xy=0,\qquad M_5=0.            \tag{7}
$$
For the middle equality, use $[C]_{16}=[TH]_{16}+r_T+n_T$
and $[u']_8$ after subtracting $xT$ equal to
$x(c_J+c_*)+y$, where $[J]_+=L+c_J$.
Here $r_T=c_*$ is the quartic coefficient in the cross term
of $C$ in the $T$ basis, and $n_T$ its residual square
coefficient of $H^2$. The identity $r_T=c_*$ also follows
by the uniqueness used in (5). Hence the remaining coefficient
of $x^2$ is $c_J+c_*-n_T-b=b-2\bar b=\theta+3q_0$,
using CATALAN-TAIL and RESIDUE-PAIR (13). For row 15 the
first term contributes $M_5+C_{18} M_3$, and the other terms
cancel by the shared fifth drops of $TH,C,T\Delta/x$ in degree
20 or directly by comparing $x^2[TH]_{15}$ in both products.
The quadratic terms with head degree 16 have no fifteenth row.

## 4. The leading three defects

Use $J_0$ for the symmetric pairing as above and let
$$
 Q_0=J_0(z,i)+6 z_1 z_2,\quad
 x_3=-\frac{Q_0}{h d_\tau},\quad
 y_3=g+l\cdot z/h,\quad
 z_5=\frac{2x_3 z_1}{(j_*)_1}.
$$
The subscripts here indicate powers of $s$. We claim
$$
 \begin{aligned}
   x/s^3&\longrightarrow x_3,\qquad
   y/s^3\longrightarrow y_3,\qquad
   z_0/s^5\longrightarrow z_5,\\
   M_3/s^5&\longrightarrow -2 x_3 z_2+z_5(j_*)_2,\\
   E_{16}/s^6&\longrightarrow
             (\theta-3\tau)x_3^2+2x_3\, l\cdot z/h-2g z_5,\\
   M_5/s^5&\longrightarrow
                    2x_3(e z_1+d z_2)+z_5 J_{-5}.             \tag{8}
 \end{aligned}
$$
These are analytic limits in $1/s$.

First (2) gives $[s^3]\operatorname{res} C=
\operatorname{res}(W_0 A^3/D^2)=g h+l\cdot z$, the formula
for $y_3$. To compute $x_3$, the potentially highest power
$s^4$ in $\operatorname{res}(J C_-)$ cancels, since
$LF-1$ is capped at $-4$ and
$(LF-1)D W_0 F^3$ is capped at zero.
Through order three use $[J]_+=L-s+j+2b_0-c_*+O(1/s)$.
Consequently the numerator before the minus sign in the
formula for $x_3$ is the sum of
$$
   \operatorname{res}\left(L[s^3]C-[s^2]C\right)
        +(j+2b_0)\operatorname{res}(W_0A^3/D^2).                \tag{9}
$$
The contribution of $P_{16}$ to the first residue is
$$
 \operatorname{res}\big((LF-1)D W_0 F^2\big)
          =J_0(z,i)-j\operatorname{res}(W_0 A^3/D^2).
$$
Indeed replacing $A^2/D^2$ by $1/L^2$ after extracting
$W_0(AL-D)$ changes only terms capped at zero. Then use
$AL-D=(A-H)L-jH-(D-H(L+j))$ with the last term in $E$.

For $P_{12}$, write its $s^a$ coefficient as $F^a$ times
a polynomial in $a$, for $a=2,3$. The nonconstant part
of this polynomial, read from (2), is precisely
$$
                -2b_0 a A W_0+\binom{a+1}{2} W_0^2/F.
$$
In particular the $B W_0$ terms from the linear and the
cross term of the square have factors $-(2a+1)$ and $2a$,
leaving just a constant. Multiplying the $a=3$ coefficient
by $L$ permits replacing $L F$ by one, as the correction
has cap zero. Hence this contribution to the first residue
in (9) is
$$
     -2b_0\operatorname{res}(W_0 A^3/D^2)
                      +3\operatorname{res}(W_0^2 F)
     = -2b_0\operatorname{res}(W_0 A^3/D^2)+6z_1z_2 .
$$
The terms of cap at most eight do not contribute. This proves
the stated $x_3$.

For completeness here are the other coefficient extractions
needed for (8). In the order $-2,-3,-4,-5$ they are
$$
\begin{array}{c|cccc}
 &-2&-3&-4&-5\\\hline
 [JS] & -2s^2 z_1+O(s)&-2s^2 z_2+O(s)&-2s^3 g+O(s^2)&
                                 2s^2(e z_1+d z_2)+O(s)\\
 [J\psi]&O(s)&O(s)&O(s^2)&O(s)\\
 [J]&(j_*)_1&(j_*)_2&-2sg+O(1)&J_{-5}\\
 [JC_-]&O(s^4)&O(s^4)&O(s^5)&O(s^4).
\end{array}                                                       \tag{10}
$$
For the first row use $[s^a]J=-2DW_0 F^a/A^2$ modulo
cap $-4$ for $a\ge1$. Thus for $a=2$ the needed series is
$-2W_0 S/D$, which may be replaced by $-2W_0/L$ through
the three indicated slots $-2,-3,-5$ since $SL-D$ is capped
at eight. For $a=3$ the only new slot is at $-4$, with
coefficient $-2g$. The next two rows follow from (3),(4).

For the last row, the putative $s^5$ terms at $-2,-3$ from
$(L-s)C_-$ come from $P_{16}$ in (2), with difference
$(LF-1)DW_0 F^4$, capped at $-4$. This also gives zero
at $-5$. The $P_{12}$ terms at $s^5$ in this difference
are likewise capped at $-4$ and thus miss $-5$. A possible
$s^6$ in the last two slots uses only $(LF-1)DW_0 F^5$,
capped at $-8$. In this computation at these powers of $s$
one may use $C$ instead of $C_-$ since the removed polynomial
part times $L-s$ has no negative entry. The remaining constant
in $[J]_+$ gives at most orders $4,4,5,4$ there. Products with
the negative part of $J$ contribute at most order four,
using $J_{-1}=0$ and (2),(3). This verifies (10).
Equations (6),(7) now give (8).

## 5. Rows 17 and 16 at the prescribed divisor

Assume $h\delta(j_*)_1\det(k,m)\ne0$ and the general guards
specified below. For $x_3\ne0$ the first residual limit in
(8) vanishes precisely when $\det(j_*,z)=0$. Substitution
gives
$$
                    \det(j_*,z)=\frac{(c_*-c)\det(k,m)}{1+r}.
$$
Thus take $c=c_*$. Equation (1) determines a unique ordinary
$r$ at general data, with nonzero derivative of $c$ in $r$.
Require $c_* \ne0$, $l\cdot m\ne0$, and all the finite nonzero
guards from RESIDUE-PAIR §3 at this $r$.
In particular $Q_0\ne0$ is an ordinary open condition. For example
$k=(1,0),h=1,m=(1,1),r=1$ give $c=c_*=-1/2$ and $Q_0=11/4$.
These head and vector choices are independent on (1) of
RESIDUE-PAIR. Indeed $H,L,D$ are free and the coefficients
of $E_*=Z/D^3$ through its ninth drop beyond the fixed heads
are free, including the one setting $\theta$. The thirteenth
drop independently sets $\delta$. The remaining readout guards
are general by the six independent coordinates of $R$.

For the original, smaller second shift $\tau\to0$ we obtain
$x_3\ne0$. Apply the implicit function theorem to the first
limit in (8) by varying $r$. All expressions already include
the analytic solves of the two marks and the residue.
This proves the first assertion through row 17.

For the second scaling, on $c=c_*$ one has
$$
        z=-j_* /(1+r),\quad
        l\cdot z=-hc/r,\quad z_5=-2 x_3/(1+r).
$$
Thus the second residual limit in (8), divided by $x_3$,
is zero exactly when
$$
    K\,d_\tau-(\theta-3\tau)\,Q_0/h=0,
                   \qquad K=-2c/r+4g/(1+r).                   \tag{11}
$$
Recall that $g=c_*-a$ is independent of the limiting $\tau$.
The discriminant of (11) as a quadratic in $\tau$ is
$$
         9(Q_0/h)^2+4 K^2(\theta^2-3\delta).
$$
Require $K\ne0$, available by varying $a$ through the last
three residue coordinates in RESIDUE-PAIR (10). At $\delta<0$
both roots are simple and real. Neither has $d_\tau=0$, since
then $\theta=3\tau$ and $\delta=\theta^2/3$. At least one
root is nonzero. Use that root and the two independent
equations in $r,\tau$ in (8). This proves the second assertion.
The same proof works for any strictly positive displayed
discriminant with the same guards and admissible root.

## 6. Row 15 with the divisor moving at fixed target

On the same first limit equation $c=c_*$, the third residual
limit from (8) simplifies to
$$
                  \frac{2x_3 h c}{r(1+r)} .                     \tag{12}
$$
Indeed (4) and $l\cdot j_*=(1+r)h c/r$ give
$e z_1+d z_2-J_{-5}/(1+r)=h c/(r(1+r))$.
We will choose the **limiting** data so that $c=c_*=0$.
This requires $l\cdot m=0$. Fix $r=1$ and impose
$$
    k=(U,V_1),\quad U V_1\ne0,\quad m=\alpha(U,-V_1),\quad
      \alpha\ne0,\qquad c_*=0,\qquad \delta<0 .                   \tag{13}
$$
Here $h\ne0$ and $h\ne U V_1$ are also required.
Then $i=z=m/2$, $Q_0=8 z_1 z_2\ne0$,
$(j_*)_1=-m_1\ne0$, $\det(k,m)\ne0$.
The condition $a\ne c$ becomes $a\ne0$ and gives $K=-2a\ne0$.
The second equation is solved again by a nonzero root of (11).

We verify the two needed facts about the locus (13).

**Real interiors over each target.** Fix $N$ and choose $d,e$
so that $h\ne U V_1$, $U V_1/h>0$. This is possible at every
$N$, since $h/(U V_1)\to9/14$ when both $d,e$ tend to positive
infinity, by the formulas of [RESIDUE-SCALAR](RESIDUE-SCALAR.md) §2. Use the aligned
$u,v,w$ throughout and fix any $j$. The three quantities
$c_*,m_1,m_2$ are independent of $f,t$ in the divisor
$D=H(L+j)+f+t$, since the eighth and later drops do not affect
the fourth, sixth and seventh entries of $E_*$, and $\theta$
is independent of $f,t$. In fact
$$
   \theta=\frac1h\operatorname{res}\frac{N}{H^4(L+j)^4},
   \qquad
   \delta=\frac1h\operatorname{res}\frac{N}{H^4(L+j)^3}.           \tag{14}
$$
These identities follow from the exact $g_3$ formulas in
RESIDUE-PAIR §7. The first is independent of $H_4,H_2,H_1$ since
the derivatives are constant multiples of residues of
$X^i N/(H^5(L+j)^4)$, $i=4,2,1$, which vanish by (1).
In $E_*=N/D^4$ through the indicated rows, differentiation in
$H_i$ starts at $-4X^i$ with missing next coefficient.
After subtracting $H$, $c_*$ has derivative $-5$ in $H_4$ and
does not use $H_2,H_1$. At fixed $H_4$ the pair $m$ has
derivative $-5 I$ in $H_2,H_1$. Thus solve $c_*=0$ and
$m=\alpha(U,-V_1)$ uniquely for those three entries.

In $\delta$ at fixed $H_4$ the pure second derivatives in
$H_1,H_2$ vanish, since the corresponding Laurent degrees
in the derivative are $-2,0$ with the next entry missing.
The mixed derivative is $20/h$ by degree $-1$ and monicity.
After the preceding solve $\delta$ is a quadratic in $\alpha$
with leading coefficient $-20 U V_1/(25h)<0$.
Consequently (13) holds for all sufficiently large $|\alpha|$.
Choose the three entries of $f$ arbitrarily. The original
residue equation for $t$ is now genuinely cubic with nonzero
leading coefficient $g_3=-h\delta$, so at least one real root
exists. This constructs at least a seven-dimensional real
set over **each** $N$, using the independent $d,e,j,\alpha,f$.

**Generality of the remaining guards.** The incidence on which
$c_*=0$ and $l\cdot m=0$ inside (1) is a rational irreducible
space of dimension 62 on $U V_1 h\ne0$. Indeed use the independent
coordinates of RESIDUE-PAIR, writing $E_*=Z/D^3$ formally in
place of the compatible head of $Z$. The drop nine determines
$\theta$ independently, then the drop four and one of six and
seven are solved linearly, leaving $\alpha$ free. The thirteenth
drop still sets $\delta$. All eleven coordinates of the residue
remain independent. Thus one can impose $R_a\ne0$, independence
of $i,i'$ and $a\ne0$ by the same argument after (10) of that
note. Also require the original scalar root simple in $t$.
The derivative there is $-\operatorname{res}(N(L+j)/D^2)$,
whose coefficient on $N_{19}$ is $-1$. In the independent
coordinates, varying $Z_7$ changes $N$ by $D X^7$ per unit,
so changes this derivative by $-1$ with all the stated
constraints intact.

The excluded sets therefore have dimension at most 61.
Over general $N$ they have dimension at most six, whereas
the construction for each fixed $N$ gave at least seven
real dimensions. Hence a permitted limiting point can be
chosen for every general real $N$. This argument is necessary
because (13) does not itself require any generality of the
remaining guards on a fixed fiber.

Keep such an $N$ fixed. The two variables $c_*$ and $l\cdot m$
are available as independent local coordinates on the divisor
locus, by solving for $t$ at the simple root and using the
derivative calculations above. Equivalently use $c_*,c$ by
(1), since $r=1$ is fixed and its denominator is nonzero.
Use also the free second-scale $\tau$. For the three limits
in (8) solve in the order $M_3,M_5,E_{16}$. The first has
nonzero transverse derivative along $c_*-c$, by $\det(k,m)\ne0$
and $x_3\ne0$. On that zero set (12) has nonzero derivative
in $c$ at zero. The last equation has nonzero derivative in
$\tau$ by (11) and $\delta<0$. The full three-row derivative
is therefore invertible. The implicit function theorem at
$1/s=0$ gives the exact zeros of (7) for all sufficiently
large $|s|$. The divisor continues to satisfy both constraints
in RESIDUE-SCALAR and its exact quotient and remainder are
always those of the unchanged $N$.

Use the last six readouts in $V$ to set the pivot rows at
$12,8,4,2,1,0$. They affect none of the three new equations.
The exact choice of remainder in the very same $W$ and the
ordinary quotient correction of [COMMON-FIBER](COMMON-FIBER.md) §2 give the true
upper output stated at the start. Only nine coordinates of
the quotient defect can remain. Their simultaneous removal is
not shown here.

## 7. The nine-dimensional residual and direct checks

As in RESIDUE-PAIR §5, the remaining nine coordinates are genuinely
independent. For general $N$ the construction in §6 has a local
nine-dimensional set of parameter choices. Indeed the original
twelve choices at fixed $N$ are still available at ordinary finite
$s$. The change in the second operand and readout is invertible. In the earlier variables replace $B$ by $sB$, $\lambda$ by $\nu/s$
and the coefficient on $G$ by the chosen multiple of $1/s^2$.
Moreover the free parameter prescribing the limiting $\tau$ is
recovered by $R_a/\nu$. Thus the 67-dimensional open-chart argument
of that note continues to apply. Transversality of (7) in §6
cuts the three top defect coordinates exactly. In the coordinates
of RESIDUE-PAIR §5 the resulting map has the form
$$
                    (z_{\rm prog},U_9)\longmapsto
          (N'(z_{\rm prog})+D(z_{\rm prog})U_9,\ U_9),
                           \qquad U_9\in\mathcal T_{14}.
$$
Here $z_{\rm prog}$ denotes the 55 ordinary upper parameters.
The source is locally open in these 64 coordinates. The determinant
is nonzero generally by specializing at $U_9=0$ in the rational
function field. Fiber dimension therefore gives real local rank
nine in the nine remaining controls at every general fixed target,
on an open dense subset of the ordinary pieces. The specialization
only tests the determinant. It does not furnish a zero defect
for the fixed target.

Run the [joint symbolic test](residue_five.py) with SymPy. See the [local replay](residue-finite-replay.txt).
It uses $s=y^{-4}$ and $X\mapsto X/y$ in the **original**
polynomials, normalizing each by its degree. It keeps all
weights through 13 in $y$, with independent head variables
and the first two corrections to $\beta$. Indeed the small
root above satisfies
$$
       \beta=\theta-2\tau+d_\tau/s+(2\theta-5\tau)d_\tau/s^2
                                                    +O(s^{-3}).
$$
The marked operand coefficients have been kept general.
The recursion in descending $X$ entries uses $C(P+bC)=Z$
and then $CJ=P+2bC$. A coefficient at $X^{-i}$ in $C$
of order $s^a$ has normalized weight $20+i-4a$.
For $J$ replace 20 by 4. The calculation checks the
leading three low mark entries, (4)–(5), the numerator
(9), and all the needed entries and bounds of (10).
A separate symbolic simplification checks the transverse
combinations in (11)–(12). Only integer powers occur in the
original expansions, so checking the positive substitution
also identifies the signed limits on the other tail.
