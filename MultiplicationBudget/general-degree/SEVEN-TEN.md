# Seven real products through degree ten at degree 44

This continuation of the tangent construction studies how another
choice of scale changes the lowest accessible coefficient.
For the stronger projection with only one omitted row see
[CUBIC-LINE](CUBIC-LINE.md).

**Theorem.** Let $Y$ be any monic real polynomial of degree 44 with
$Y_{43}=0$. If
$$
                          Y_{39}\ne 10Y_{42}Y_{41}/11 ,
$$
a single program with seven nonscalar products can agree with $Y$
at every coefficient except possibly
$$
                              9,\ 7,\ 6,\ 5,\ 3 .
$$
All intermediate degrees are at most 44. In particular the theorem
allows $Y_{41}=0$. It gives exact coverage of this projection without
an error bound at the remaining five positions. Real density in the
whole degree-44 space remains undecided.

Use [SEVEN-UPPER](SEVEN-UPPER.md) §§1–4, including the choice of
the old space $V=E+\langle H,T\rangle$, $T=HL$, the quotient
$Q=Y/G$, and the tangent products (9) there. All Laurent coefficients
are taken at infinity. We retain the polynomial space
$E=\langle 1,X,X^2,X^4\rangle$ and write $E_+$ for its subspace
with zero constant term. The letters $P,U,v,u$ in the old product
formulas will be written $P^\circ,U^\circ,v^\circ,u^\circ$.
In this proof $U$ is a new quartic, $P_0$ is the leading coefficient
of $J$ in a large parameter, and $u,v$ are scalars. The new branch
has $q_2=0$ at its leading solution. We require neither $q_2$ nor
$q_3$ to be nonzero in the polynomial matching. No such division
occurs in §§1–4 of SEVEN-UPPER.

## 1. The quartic displacement and the head equations

Take
$$
 L_2=Y_{42}/11,\quad H_6=2L_2,\quad L_1=\lambda,\quad
 H_5=(Y_{41}-3\lambda)/4 .
$$
Use the fifth drop of (5) in SEVEN-UPPER to determine $H_3$.
Then
$$
              h=\operatorname{res}(H/L)=H_3-L_2 H_5
                   =(Y_{39}-10L_2Y_{41})/4\ne0 .
$$
In particular $h$ is independent of $\lambda$. As there, put
$$
 D=[H/L]_{>0},\qquad B=H+W,\qquad w=W_4,\quad
 \eta=-\operatorname{res}(W^2 L/H),\quad
 \sigma=\operatorname{res}(WL^2/H).
$$
At fixed $\lambda$ we may prescribe $W\in E_+$ by changing the
entries $H_4,H_2,H_1$. The variation is $\delta W=-4\delta H$,
and $A$ and $I=C+3\eta/(8h)-A^2/3$ remain fixed.

For clarity the quotient notation we use is
$$
\begin{gathered}
 f=A-g,\quad k=C-fg,\quad c=f-2g,\quad K=k-fg+g^2,\\
 G_0=B(T+gH)+dT,\qquad Q_0=Y/G_0,\qquad q=Y/G_0^2,\\
 a=Bq,\qquad p=B^2q/G_0,\qquad b=Bq/G_0,\qquad
 \ell=B^3q/G_0^2 .
\end{gathered}
$$
We use $\sigma\ne0$ to solve $\operatorname{res}(Q_0/H)=0$ for
$d$ exactly as before. In particular there are $v_0\in E_+$,
$u_0\in E$ with
$$
      Q_0=T^2+fTH+kH^2+Tv_0+Hu_0+O(X^6).                         \tag{1}
$$
The positive large parameter in the tangent system is $s$.
In place of the quadratic displacement take
$$
\begin{aligned}
 r&=s U,\qquad U=L+uX^2+vX,\qquad e=s^2 E_0,\qquad
 j=s^3z,\qquad \zeta=-s^2\beta,\\
 G&=G_0+B(r+e)+J+j,\qquad
 J=s^2P_0+sJ_1+J_0,\\
 \pi(LP_0)&=\pi(3U^2+\beta LW).
\end{aligned}                                                     \tag{2}
$$
Here $\pi$ is the quotient of the polynomials of degree at most eight
with zero seventh slot by $E+\langle H\rangle$.

To verify the matching in (2), first use (9) and (11) of SEVEN-UPPER,
so
$$
\begin{gathered}
 F=T^2+fTH+kH^2+Tv^\circ+Hu^\circ+
    r(v^\circ-r)+W(u^\circ-gv^\circ-cr-KW)+Z,\\
 v^\circ=v_0-r-e-\zeta,\qquad
 u^\circ=u_0-(f-g)r+\zeta L+\text{constant}.
\end{gathered}
$$
The last constant, $J$ and $Z\in E$ are solved by $F=[Q]_+$.
The degree-four term in $r$ still leaves
$[p(r+e)^2]_+\equiv (r+e)^2\bmod E$. Indeed $p-1$ begins
at $-4$ with missing next slot. The cubic correction to the
polynomial part is at most constant. In the term $[ar]_+$ use
$$
 a=T+(f-g)H+K H/L+v_0-dL+\text{constant}+O(X^{-2}).
$$
The cubic contribution from $r_4\operatorname{res}a$ must be
kept through the full $K[Hr/L]_+$, but it is linear in $r$.
The terms from the final $O(X^{-2})$ are in $E$. Thus degree
seven still vanishes, the projected quadratic term is still
$3r^2$, and the $\zeta$ term is $-\zeta WL$ on the right side
of the equation for $\pi(LJ)$. This proves (2) using invertibility
of $J\mapsto\pi(LJ)$. The coefficient of $s$ is used in §4.

After matching the polynomial part we impose
$$
          Q_{-1}=\cdots=Q_{-7}=Q_{-9}
                =Q_{-10}+H_6Q_{-8}=0 .                           \tag{3}
$$
Indeed $Y-FG$ then has degree at most 12, and the free readout
$Q_{-8}T$ sets the twelfth row. Both $G_{19}$ and $T_{11}$ are
zero, and $G_{18}-T_{10}=H_6$, giving the last two conditions.

## 2. Leading orders of the nine equations

Write $J_c=J+j$, $R_e=r+e$. Reciprocal expansion gives
$$
\begin{aligned}
 Q={}&Q_0-a R_e-qJ_c+pR_e^2+2bR_eJ_c+(q/G_0)J_c^2\\
     &-\ell R_e^3-3(qB^2/G_0^2)R_e^2J_c
                  +(qB^4/G_0^3)R_e^4+O(X^{-12}).
\end{aligned}                                                     \tag{4}
$$
Every extra factor $B R_e/G_0$ lowers the degree by at least
eight, and $J_c/G_0$ lowers it by at least sixteen.
Use
$$
\begin{aligned}
 D_3&=-zq+2E_0pU+2bUP_0-\ell U^3,\\
 D_4&=E_0^2p+2E_0bP_0+2zbU-3E_0\ell U^2 .
\end{aligned}
$$
For each row of (3) divide by the indicated power of $s$.
The limits at $1/s=0$ are

| Row | Power | Limit |
|---|---:|---|
| $-1$ | 2 | $-KhE_0-\operatorname{res}(qP_0)+\operatorname{res}(pU^2)$ |
| $-2,-3,-5$ | 3 | the corresponding coefficients of $D_3$ |
| $-4,-6,-7,-9$ | 4 | the corresponding coefficients of $D_4$ |
| $-10$ plus $H_6$ times $-8$ | 5 | $-3E_0^2 u$ |

All scaled rows are regular near $1/s=0$. Here is some detail
about the missing slots. The possible $s^3$ term at $-1$ is
zero since $q_{-1}=0$ and the relevant products have no first
drop. In the $s^3$ rows the extra $2E_0 bJ_1$ starts at $-4$ with
no $-5$ coefficient. The possible $s^4$ terms at $-5$ also vanish
by that missing drop. At $-9$ the three terms in (4) beyond the
linear terms in $J_c$ and the pure cubic, namely
$(q/G_0)J_c^2,-3(qB^2/G_0^2)R_e^2J_c,(qB^4/G_0^3)R_e^4$,
begin at $-8$ with missing $-9$. Through $-10$ their terms of
order higher than four in $s$ have too low a degree. At order
$s^5$ only $2E_0 z b-3E_0^2\ell U$ remains, with no $-9$ entry.
Since $b=1/H+O(X^{-12})$, $\ell=1/T+O(X^{-16})$ and
$U_2=L_2+u$, the last row of the table follows.

## 3. Solving eight leading equations

We will have $E_0,\beta,v,z,w\ne0$. The last row first gives $u=0$.
Use the invertible coordinates
$$
   \beta W=ML+nX^2+NvX,\qquad
   \theta=z/E_0,\qquad \phi=z/\beta,\qquad w=M/\beta .
$$
In particular $M,N$ here are scalars. At $u=0$,
$P_0=3L+6vX+\beta W$ by (2). Through $-7$ and also at $-9$,
the negative slots of $D_4$ are those of
$$
                 \frac{cE_0^2}{L}+
              \frac{2E_0 P_0+2zU-3E_0U^2/L}{H}.
$$
Indeed $p-1-c/L$ begins at $-8$ with missing next coefficient,
and the corrections to $1/H,1/T$ in $b,\ell$ start at $-12,-16$
with missing next coefficients. Multiplying this last display
by $H$, the equations at $-4,-6,-7,-9$ are equivalent to setting
the coefficients at $4,2,1,-1$ to zero. The intervening $-5$
coefficient vanishes automatically. The untested $-8$ cannot
enter the residue because $H_7=0$.

Since $\operatorname{res}(U^2/L)=0$ at $u=0$, the residue gives
$c=0$ by $E_0^2h\ne0$. The other three equations then yield
$$
                  n=0,\qquad M=-3/2-\theta,\qquad N=M-3/2 .        \tag{5}
$$
In $D_3$ at $-3,-5$ only the remaining contribution is
$$
    C_1 L^2/H+C_2 v XL/H,\qquad
    C_1=5+(2+\phi)M,\quad C_2=15+2M+(2+\phi)N .
$$
For this use (7) of SEVEN-UPPER, in which $-WL/H$ is the only
term contributing to those two slots of $q$. In $2bUP_0-\ell U^3$
the terms with $X^2/H$ start at $-6$. All corrections beginning
at $-4$ have no $-5$ term here since $c=0$.
The coefficient matrix of $L^2/H,XL/H$ at $-3,-5$ has determinant
$h$. Thus $C_1=C_2=0$, or
$$
              4M^2+20M+15=0,\qquad \phi=-5/M-2 .                 \tag{6}
$$
Choose $M=(-5-\sqrt{10})/2$. Both roots in (6) are simple.
At this solution the leading $-2$ equation is automatic, as
$H_6=2L_2$. We take its next order below.

Now $q_2=0$,
$\operatorname{res}(L^3/H)=-h$ and $\operatorname{res}(XL^2/H)=0$.
Consequently $\eta=hw^2$, $\sigma=-hw$ and
$\operatorname{res}(qP_0)=(3+M)wh$. Also
$\operatorname{res}(pU^2)=0$ since $c=0$. The $-1$ equation is
therefore
$$
              I=\kappa w^2,\qquad
              \kappa=\frac38-\frac{(3+M)\theta}{M\phi}>0 .         \tag{7}
$$
Here $K=I-3w^2/8$ and $E_0=M\phi/(w\theta)$.
For $I>0$, which will be arranged in §5, either sign of $w$
gives nonsingular elimination of the eight variables
$u,c,n,M,N,\theta,\phi,w$ at fixed nonzero $v$. Indeed the
scalar divisions above use nonzero factors, (6) has simple
roots, and (7) has derivative of magnitude $2\kappa |w|$.

## 4. The next order at the second negative row

Use the solution of §3 wherever we extract a subleading coefficient.
Write
$$
 \mathcal L(F)=F_{-6}+L_2 F_{-4},\qquad
 \mathcal M(F)=F_{-10}+H_6 F_{-8},\qquad
 D_v=(v_0)_2-L_2(v_0)_4,\quad Z_q=\mathcal L(q).
$$
Define
$$
\begin{aligned}
 R_1&=-E_0 a_{-2}-(3+M)(Z_q+L_1 q_{-3})
                         -(6+N)vq_{-3}-3D_v,\\
 R_2&=-(2E_0+z)D_v+(9+2N)v^2,\\
 R_3&=E_0^2 D_v-3E_0 v^2 .
\end{aligned}                                                     \tag{8}
$$
These are respectively the coefficients of $s^2$ in $Q_{-2}$,
$s^3$ in $\mathcal L(Q)$ and $s^4$ in $\mathcal M(Q)$.
All three may be computed with $d=0$ in $G_0$. In fact varying
$d$ changes $v_0$ by a multiple of $L$, as follows from
$\partial_d Q_0=-qT$. In $q$ the change from zero to $d$
is $-2dL/H$ through degree $-6$, with $\mathcal L(L/H)=0$.
In $a$ the change through $-2$ is $-2d\,q|_{d=0}L/(L+g)$,
whose $-2$ slot vanishes since $q_2=0$ and
$q|_{d=0}/(L+g)=1+O(X^{-4})$.

### Checking the three extractions

Use $c=0$ and $U=L+vX$. The linear term of the projected equation
for $J$ in degrees six and eight is obtained from
$$
                  U(-2v_0-KD+dL)
$$
modulo $H$ and terms of degree at most four. Indeed $-aU$ in
$Q$ contributes one copy of $-Uv_0$ after the higher terms have
been removed, and $-r(v^\circ-r)$ contributes the other.
The extra linear term from $W$ is proportional to $c$.
This gives
$$
                  (J_1)_2-L_2(J_1)_4=-2D_v .                    \tag{9}
$$
To see the cancellation explicitly use the coefficient at six
minus $H_6$ times the coefficient at eight, on both sides of the
equation for $LJ_1$. For any $Z\in E_+$ this operation on $UZ$
or $LZ$ gives $Z_2-L_2 Z_4$.

From (1) divided by $(T+gH+dT/B)^2$ we obtain
$$
            p=1+K/L^2+v_0/T-2d/H+O(X^{-12})\qquad(c=0).
$$
It follows that
$$
    \mathcal M(p)=[pU^2]_{-2}=\mathcal L(pU)=D_v,\qquad
    [b U J_1]_{-2}=-2D_v.
$$
At order $s^2$ in the $-2$ row, besides $-E_0a-qP_0$, the
contribution is $pU^2+2b UJ_1$ at this slot. As
$P_0=(3+M)L+(6+N)vX$ this proves the first line of (8).

For the second line use $D_3+2E_0bJ_1$. Set
$J_*=\mathcal L(L^2/H)$. Directly,
$$
\begin{aligned}
 Z_q&=D_v-wJ_*-(Nv/\beta)(L_1-H_5),\\
 \mathcal L(2bUP_0-\ell U^3)
    &=(5+2M)J_*+(15+2M+2N)v(L_1-H_5)+(9+2N)v^2 .
\end{aligned}                                                     \tag{10}
$$
For the first identity, (7) of SEVEN-UPPER extends through $-6$
with the same displayed terms, since the next terms start at
$-8$. The terms with $1/L,W^2L/H^2,W/H,L/H$ are killed by
$\mathcal L$, and $\mathcal L(XL/H)=L_1-H_5$.
For the second identity the leading expressions $b=1/H$ and
$\ell=1/T$ suffice. The corrections of orders $-12,-16$ have
respective coefficients at two more drops equal to $-2H_6$
and $-4L_2$ times the leading ones, by
$b=p/B,\ \ell=p/(T+gH+dT/B)$.
Multiplying by $UP_0$ or $U^3$ leaves these corrections in the
kernel of $\mathcal L$. In (10) the terms involving $J_*$
and $L_1-H_5$ cancel against $-zZ_q$ by $C_1=C_2=0$.
The terms $2E_0 p U$ and $2E_0 bJ_1$ give $2E_0D_v$ and
$-4E_0D_v$, proving the formula for $R_2$.

At order $s^4$ the contribution to $\mathcal M(Q)$ from
$E_0^2 p$ is $E_0^2D_v$. The term $-3E_0\ell U^2$ gives
$-3E_0 v^2$ since $U^2/T=L/H+2vX/H+v^2X^2/T$.
Here $\ell-1/T=-g/(LT)+O(X^{-20})$, whose product with $U^2$
is killed by $\mathcal M$ since $U^2/(LT)$ starts with $1/H$
through these slots. The other two terms of $D_4$ give zero, since $U_2=L_2$
and $(P_0)_2=L_2(P_0)_4$. For completeness the three extra
terms of (4) meeting degree $-8$ at this order are
$$
             (q/G_0)P_0^2,\quad -3(qB^2/G_0^2)U^2P_0,\quad
                         (qB^4/G_0^3)U^4 .
$$
For the three coefficient series before multiplication by
$P_0^2,U^2P_0,U^4$, the second drops are respectively
$-4L_2,-5L_2,-6L_2$ times their leading coefficients.
The other factors restore $2L_2,3L_2,4L_2$, respectively,
so all three are killed by $\mathcal M$. This proves $R_3$.

### Varying the solved parameters

The subleading coefficient in the $-2$ row of the **solved**
system also reads the first variations of the eight variables.
To compute them, (2) gives the identity
$$
          P_0=3L+6uX^2+6vX-\frac{6uv}{h}D+\beta W .
$$
Indeed $\pi(LD)=\pi(-hX^3)$ and the only term of
$3(uX^2+vX)^2$ outside $E$ is $6uvX^3$.
Since $D_2=L_2$ we have
$(P_0)_2-L_2(P_0)_4=6u+n$.
Write $\delta$ for the differential at the solution of §3, keeping
$Y,L$ fixed. The three leading rows have differentials
$$
\begin{aligned}
 \delta(-3E_0^2u)&=-3E_0^2\,\delta u,\\
 \delta\mathcal L(D_4)&=(6E_0+2z)\,\delta u+2E_0\,\delta n,\\
 \delta[D_3]_{-2}&=(15+2M)\,\delta u+(2+\phi)\,\delta n .
\end{aligned}                                                     \tag{11}
$$
In fact the contribution from $c/L$ in $p$ is killed in the
second line and is proportional to $cu$ in the third.
The $-9$ equation does not force $\delta c=0$ in general.
For example the residue of $U^2/L$ is $2uv$, so the equation
obtained after multiplying by $H$ reads $cE_0^2h-6E_0uv=0$
at leading order when the other three $D_4$ rows vanish.
For the last line use $q_{-2}=-n/\beta$ and
$$
 [UP_0/H]_{-2}=u(P_0)_4+6u+n,\qquad [U^3/T]_{-2}=3u.
$$
This verifies (11) without discarding a variation of $c$.

Solve the eight equations of §3 for small $1/s$ as smooth functions
of $v$. One may replace the $-6$ row by $\mathcal L(Q)$ since
the $-4$ row is retained with the same scaling. Let $u_1,n_1$ be
the coefficients of $1/s$ in the resulting $u,n$. The first two
lines of (11) imply
$$
  u_1=\frac{R_3}{3E_0^2},\qquad
  n_1=\frac{-R_2-(6E_0+2z)u_1}{2E_0} .
$$
On this implicit system the scaled $-2$ row vanishes identically
in $v$ at $1/s=0$. Divide by $1/s$ once more. Its regular
extension has value
$$
            \mathcal R=R_1+(15+2M)u_1+(2+\phi)n_1 .                \tag{12}
$$

## 5. The second scaling and the terms at drop $4k+2$

Take $\lambda\to+\infty$ and set $v=\lambda r_0$ with $r_0$
varying near a nonzero real number. First compute $A$ and $I$
with $H_4,H_2,H_1$ provisionally set to zero. In this gauge,
$$
       A=(a_0/h)\lambda^3+O(\lambda^2),\quad
       a_0=-77/32,\qquad C=O(\lambda^4).
$$
Indeed $A$ uses the ninth drop of $Y/T^3$ and $C$ uses the
thirteenth drop of $Y/(HT^2)$. Each power of $\lambda$ requires
at least three drops. The leading term for $A$ uses three drops
of size three since $H_5=(Y_{41}-3\lambda)/4$. The generating
series in a dummy variable $t$ is
$$
       ((1-3t/4)(1+t))^{-3}
       =1-3t/4+21t^2/8-77t^3/32+O(t^4).
$$
With $F_*=[Y/T^3-H]_{>0}$, the provisional $W$ is $F_*-AD$.
Drops $4,6,7$ give $(F_*)_4=O(\lambda)$,
$(F_*)_2=21\lambda^2/8+O(\lambda)$ and $(F_*)_1=O(\lambda^2)$.
Thus $q_2=(F_*)_4L_2-(F_*)_2$ and
$q_3=(F_*)_4(H_5-L_1)-(F_*)_1$ are both $O(\lambda^2)$.
Since $\eta=h w^2-2q_2q_3$,
$$
            I=C+3\eta/(8h)-A^2/3=A^2/24+O(\lambda^5)>0
$$
for sufficiently large $\lambda$. In (7) choose the sign such that
$$
                   hw/\lambda^3\longrightarrow
                      w_0=a_0/\sqrt{24\kappa}<0 .
$$
Now return to the actual $H,W$ from §3. All the nonzero conditions
there hold for sufficiently large $\lambda$.

Use the following series in a dummy variable $t$ to extract the
limiting coefficients at zero.
$$
\begin{aligned}
 \bar H&=1-\tfrac34t^3-\tfrac14(a_0+w_0)t^4+
                 \tfrac{21}{32}t^6+
                \tfrac14(7a_0/4-w_0(1+Nr_0/M))t^7,\\
 \bar L&=1+t^3,\qquad
 \bar W=w_0(t^4+(1+Nr_0/M)t^7),\\
 \bar G&=(\bar H+\bar W)\bar H(\bar L+a_0t^4/3).
\end{aligned}
$$
Writing $[t^i]$ for a coefficient in these series, we claim
$$
\begin{aligned}
 D_v h/\lambda^5 &\longrightarrow
       [t^{10}]\big(1/\bar G-(\bar H\bar L)^2
                        -(2a_0/3)t^4\bar H^2\bar L\big),\\
 Z_q h/\lambda^5 &\longrightarrow [t^{10}]\,1/\bar G^2,\\
 q_{-3}h/\lambda^4 &\longrightarrow [t^7]\,1/\bar G^2,\\
 a_{-2}h^2/\lambda^8 &\longrightarrow
                         [t^{14}]\,(\bar H+\bar W)/\bar G^2 .
\end{aligned}                                                     \tag{13}
$$

### Proof of the extraction rule

By §4 take $d=0$. We distinguish the reversed series at $X$ infinity
from the barred expressions in (13). For example with $t=1/X$ the
actual reversed factors are
$$
\begin{aligned}
 H^\vee&=1+2L_2t^2+H_5t^3+H_4t^4(1+L_2t^2)+H_3t^5
                   +(H_2-L_2H_4)t^6+H_1t^7,\\
 W^\vee&=wt^4(1+L_2t^2)+W_1t^7,\qquad
 L^\vee=1+L_2t^2+\lambda t^3,\\
 G_0^\vee&=(H^\vee+W^\vee)H^\vee(L^\vee+gt^4).
\end{aligned}
$$
Here $W$ is reversed at degree eight, the degree of $H$.
The change of $H$ from its provisional value equals one fourth
of the provisional $W$ minus one fourth of the actual $W$.
Consequently
$$
\begin{aligned}
 hH_4/\lambda^3&\longrightarrow -(a_0+w_0)/4,\\
 (H_2-L_2H_4)/\lambda^2&\longrightarrow 21/32,\\
 hH_1/\lambda^4&\longrightarrow (7a_0/4-w_0(1+Nr_0/M))/4 .
\end{aligned}
$$
For the third identity use $D_1=H_5-L_1$ and
$W_1=w(\lambda+Nv/M)$. Also $g=A/3,\ f=2A/3,\ k=O(\lambda^6)$.

Count each occurrence of $H_4,w,g,f$ as one mark at drop four,
including $L_2H_4,L_2w$ at drop six as the same type of mark.
Count $H_1,W_1$ as one mark at drop seven and $k$ in $kH^2$
as two marks at drop eight. A coefficient at drop $j$ with $a$
marks is $O(\lambda^{(j+5a)/3})$ for fixed nonzero $h$.
This follows directly from the preceding expressions and is
preserved under products and series inversion at a unit constant.
In particular $H_3=h+L_2H_5=O(\lambda)$. Unmarked positive terms
attaining the bound arise only from drop three and from
$(H_2-L_2H_4)t^6$.

In (13) we need one mark at drops ten and seven and two at drop
fourteen. Fewer marks make no contribution after normalization.
At the requested numbers of marks the degree bound is exact only
for the entries displayed in the barred expressions. For example
the omitted $L_2H_4t^6$ term has one mark but grows as $\lambda^3$,
strictly slower than $\lambda^{11/3}$. In the first extraction,
$kH^2$ cannot have just one mark.

It remains to cancel the contributions with **one more mark**.
They occur only at a drop $4a+2$ with $a=2$ or $3$ marks.
To reach this drop with $a$ marks each must start at drop four
and there can only be a correction at drop two. The same rule
counts $kt^8$ as a double occurrence. Put $J=1+L_2t^2$ temporarily.
Through the extra two drops the unmarked factors for $H,L,Y$
are $J^2,J,J^{11}$, respectively, since $Y_{42}=11L_2$.
A marked term in $H$ or $W$ is a multiple of $t^4J$, so relative
to $J^2$ it contributes $t^4/J$. A term $gt^4$ relative to $J$
has the same ratio. Hence in any product or reciprocal expression
of leading degree $d'$ used here an $a$-mark contribution starting
at drop $4a$ has its correction at $4a+2$ equal to
$$
             (d'/4-a)L_2\quad\text{times its coefficient at }4a .
$$
For $fTH$ and $kH^2$, reversed at degree 24, the prefactors
$ft^4, kt^8$ consume one or two powers of $J$ in precisely this
count. This argument applies to the entire marked coefficients,
without needing expansions of their subleading powers of $\lambda$.

In detail, for $S=Q_0-T^2-fTH-kH^2$,
equation (1) gives
$$
              D_v=S_{14}-4L_2 S_{16}
$$
because $T_{10}=3L_2$. The two-mark correction at drop ten
has multiplier $4L_2$ since $d'=24$, so cancels. For $Z_q$,
$d'=4$ and two marks give $-L_2$, canceled by $\mathcal L$.
For $a_{-2}$, $d'=12$ and three marks give zero directly.
In the lower-drop subtractions just used, fewer marks give
strictly smaller orders than the normalizations of (13).
This proves (13). After rescaling, all expansions are smooth
in $1/\lambda$ near zero, locally also in $r_0$. The square root
in $w$ uses a strictly positive leading coefficient.

## 6. A simple real root and the actual products

The limit of $h\mathcal R/\lambda^5$ is obtained by (8), (11)
and (12) using the four right sides of (13) for $D_v,Z_q,q_{-3},a_{-2}$
and making the replacements
$$
       v\mapsto r_0,\quad L_1\mapsto1,\quad
       \beta\mapsto M/w_0,\quad
       E_0\mapsto M\phi/(w_0\theta),\quad z\mapsto M\phi/w_0 .
$$
Indeed $\beta,E_0,z$ each scale as $h/\lambda^3$ times the
displayed limit, so $R_1,R_2,R_3$ have respective scale factors
$\lambda^5/h,\lambda^2,h/\lambda$. Both $u_1$ and $n_1$ have
scale factor $\lambda^5/h$.

This limiting expression is quadratic in $r_0$. In descending
order its three coefficients lie in the rational intervals
$$
      [-0.3482,-0.3481],\qquad [2.7899,2.7900],\qquad
                          [8.7673,8.7674].
$$
For reproducibility, `seven_leading.py` expands $1/\bar G$ by the
unit series recurrence through degree 14 and uses rational
interval arithmetic on the resulting coefficients. The radical
intervals for $M,w_0$ are
$$
 [-4.081138831,-4.081138830],\qquad
 [-0.438014825,-0.438014821].
$$
The first is checked by (6) and the chosen root. The second is
checked by bounding $a_0^2/(24\kappa)$ and using the negative
sign. The leading and constant coefficients have opposite signs,
so both roots are real, simple and nonzero.

Choose either root. The real implicit function theorem in
$1/\lambda$ applied to (12) first gives large finite $\lambda$
and a simple root in $r_0$, equivalently in $v$.
With this $\lambda$ fixed, restore small $1/s$ in the eight
regular equations and the divided ninth equation of §4.
The derivative in the nine variables is invertible by elimination
and simplicity of the scalar root. For finite large $s$, the
scalings and the row replacement are invertible, so (3) holds
with full derivative after matching the polynomial part.

Finally follow §10 of SEVEN-UPPER. At these fixed finite parameters
restore the 20 variables for the polynomial matching, including
the entries of $W$ in $B$ independently of those used to choose $H$.
Their derivative block is invertible by §1. In particular $r$
still lies in $E_+$ and $\sigma=-hw$ at the limiting point is a unit.
Replace $F$ by $F+tP^\circ U^\circ$ in the polynomial equations.
For sufficiently small nonzero $t$ all the equations persist by
the implicit function theorem. Compute $BR$ and
$(B+tP^\circ)(R+tU^\circ)$ with $R=T+gH+r$. Their difference
divided by $t$, with $Z$ added, gives the required first final
factor. The second is $G$. These products have degrees 20 and
24, and the final multiplication has degree 44.
Add $Q_{-8}T$ and use the five remaining free readouts in
$E+\langle H\rangle$ to set $8,4,2,1,0$. This proves the theorem.

The companion `seven_ten.py` checks the lower coefficient extractions
on rational specializations of the unscaled formulas. The arithmetic
results are recorded in `seven-ten-replay.txt`. The identities and the
passage to real finite products above use classical arguments.

### The next row on this branch

At $t=0$, with $\lambda$ fixed and $s\to+\infty$, the remaining
ninth-degree error after correcting the twelfth row is
$Q_{-11}+H_5Q_{-8}$. Indeed $G_{17}-T_9=H_5$ and $Q_{-9}=0$.
At order $s^5$, (4) contributes $2E_0zb-3E_0^2\ell U$.
The $b$ terms cancel after adding $H_5$ times the $-8$ slot.
The remaining limit after division by $s^5$ is $-3E_0^2v\ne0$.
This is a restriction on the present successive limit, with
no exclusion of other lifts of the same target.
