# Real hyperplanes and simultaneous fibers at degree 56

For the cross-budget argument the main statement is §10. It gives
one affine hyperplane of dimension 34 in all 35 remaining entries
at fixed upper data satisfying two inequalities. It uses only
rational identities, the implicit function theorem and a real-root
argument. Sections 1, 5–9 and 11–12 use the two different limiting
shapes to get exact simultaneous evaluations on a nonempty open set
of base points. The [range theorem](GLOBAL-RANGE.md) extends this
to general prescriptions of 46 entries with three selected entries
left to choose. All these results use the same eight-product history.
The [replay](paired-replay.txt) records the symbolic and interval
checks.

This note uses the real model and the exterior theorem of
[QUARTIC-56](QUARTIC-56.md). Write $\Pi_j=\mathbb R[X]_{\le j}$.

**Theorem.** There is a nonempty open set of the 49 coefficients
$$
         v=(Y_i)_{i\in I},\qquad I=\{5,\ldots,54\}\setminus\{17\}
$$
such that, for every $v$ in this set, **every** choice of the other
six coefficients $Y_0,Y_1,Y_2,Y_3,Y_4,Y_{17}$ has a real eight-product
evaluation of
$$
   Y=X^{56}+\sum_{i\in I}Y_iX^i+
                 4\Lambda X^{17}+a X^4+b X^3+\Pi_2.                \tag{1}
$$
Here $\Lambda,a,b$ are arbitrary real numbers. One pivot history suffices,
namely $2,4,6,7,14,28,21,56$. In particular the projection of an
open cost gap on these 49 coefficients avoids a nonempty open set.
The conclusion makes no assertion for every point of the 49-dimensional
base.

The real mechanism is an intersection of two families. Each family
constructs two real product markings over true fifth products. Its
remaining equation prescribes the seventeenth coefficient. At the
same limiting high data the two equations have different finite
second-order coefficients. Perturbing the high data in two independent
directions then covers the entire real line of seventeenth coefficients,
including the intervening bounded interval.

## 1. The scale and the final scalar intersection

Put $Y_v=X^{56}+\sum_{i\in I}Y_iX^i$. We construct, near a specified
$v_*$, two analytic functions $\Theta_i(h,v,a_0,b_0)$ for $i=1,2$.
Both are even in $h$. For every sufficiently small $h\ne0$ they give
actual eight-product evaluations of
$$
       Y_v+4h^{-2}\Theta_i X^{17}+h^{-4}(a_0X^4+b_0X^3).             \tag{2}
$$
Writing $\alpha_i(v)=\Theta_i(0,v,0,0)$, the facts needed will be
$$
 \alpha_i(v_*)=0,\quad
 \operatorname{rank}D_v(\alpha_1,\alpha_2)(v_*)=2,\quad
 c_1\in(-105,-104),\quad c_2\in(-99,-98),                           \tag{3}
$$
where $c_i=[h^2]\Theta_i(h,v_*,0,0)$. The definitions of these
functions and the exact checks for (3) follow below.

Here is why (2) and (3) suffice. On a bounded neighborhood of $v_*$,
[QUARTIC-56](QUARTIC-56.md) already covers the exterior of
$$
            |a|+|b|\le C(1+|\Lambda|)^{53/39}.                     \tag{4}
$$
Indeed the only unbounded entry used in its high scale is $4\Lambda$
of weight 39. Put $s=h^2$ and substitute $(a_0,b_0)=s^2(a,b)$ in
$\Theta_i$. On the remaining set (4), uniformly for
$0\le s\le\epsilon/(1+|\Lambda|)$, the required equation becomes
$$
  0=\Theta_i(\sqrt s,v,s^2a,s^2b)-s\Lambda
    =\alpha_i(v)-s(\Lambda-c_i(v))+O(s^2(1+|\Lambda|)^{53/39}),     \tag{5}
$$
with $c_i(v)$ the coefficient at $v$. All arguments are in the
analytic domains if $\epsilon$ and the neighborhood are small.
Take $\epsilon>0$ fixed and sufficiently small. Shrink the
neighborhood until $c_1(v)<-104$, $c_2(v)>-99$.
For $\Lambda\ge-101$ choose $i=1$ and otherwise choose $i=2$.
Then $\Lambda-c_i(v)$ has the corresponding sign $+,-$ and
absolute value at least $(1+|\Lambda|)/100$.
At the positive endpoint the error is at most $C'\epsilon^2$,
since $53/39<2$. Consequently the open conditions
$$
         0<\alpha_1(v)<\epsilon/400,\qquad
       -\epsilon/400<\alpha_2(v)<0
$$
force a crossing at **positive** $s$ in (5). The rank in (3)
makes the resulting open set nonempty. All terms in $\Pi_2$ are
free. This proves the theorem once (2) and (3) have been established.

## 2. A true factorization with seven fixed upper rows

All polynomial parts below are taken at infinity. Define
$$
 R=[Y_v^{1/8}]_+,\quad Y_v=R^8+4AR^6+4BR^5+4CR^4+\cdots,\quad
 H=R^2+A,\qquad D=[A^2/R]_+,\quad E=A^2-RD,
$$
where the coefficients in the expansion in $R$ have degree at most
six. The omitted terms use powers at most three. Thus $R$ is a
centered monic seven, $H$ a centered monic fourteen, and $A$ has
degree six near our base. The letters $B,C$ here denote polynomials.
Introduce $u=hR$ and shape parameters $\ell,k$. Put
$$
\begin{aligned}
 m_0(u)&=u^4+u^2/2+\ell u+k+\ell^2/2-1/8,\\
 j_0(u)&=u^3+\ell u^2+ku+\ell(1/2-k),\\
 P&=m_0+j_0,\qquad Q=m_0-j_0,\qquad
 PQ=u^8-\omega u^2-\beta u-\delta .
\end{aligned}
$$
Use $h^8$ times the right hand side of (2) with $\Theta$ temporarily
free. There are real factors $F,G$ and a remainder $W$ satisfying
$$
\begin{aligned}
 h^8Y_v+4h^6\Theta X^{17}+h^4(a_0X^4+b_0X^3)&=FG+W,\\
 F=P(u)+\sum_{n\ge2}h^nf_n,\qquad
 G&=Q(u)+\sum_{n\ge2}h^ng_n,\\
 W=\delta+\beta u+\omega h^2H&+\sum_{n\ge2}h^nw_n .                 \tag{6}
\end{aligned}
$$
Here $f_n,g_n$ have degree at most two in $u$ and degree at most
six in $X$. Each $w_n$ is in $\Pi_6$. The two factors agree in the six entries immediately following
their leading term, with common leading part determined by $u^4$. Their
half-difference has leading term $h^3X^{21}$.

For existence set $h=\rho^7$, work in $x=\rho X$ and keep $u$
equal to $\rho^7R(x/\rho)$. Solve for two corrections of degree at
most 20 in $x$ and one of degree at most six. All equations are
analytic at $\rho=0$, since the leading unabsorbed term
$4h^2 A u^6$ has order at least eight in $\rho$.
The Jacobian at zero separates by the seven residues of the powers
of $x$ modulo seven. In each block it is
$$
  \mathcal L:(p,q,w)\longmapsto Qp+Pq+w,\qquad
                \deg_u p,\deg_u q\le2,\quad w\ \text{scalar}.      \tag{7}
$$
Its invertibility near the two shapes used here is verified below.
The analytic implicit function theorem applies. There are no residual rows above degree 48 in $x$, since
$PQ$ agrees there and each unknown correction has degree at most
20 for a factor or six for the remainder. The corrections have
order at least eight in $\rho$. Divide them into the basis
$x^i u^j$, $0\le i\le6$, then put $x=\rho X$.
Uniqueness under simultaneous replacement $(x,\rho)\mapsto
(\zeta x,\zeta\rho)$ for $\zeta^7=1$ leaves only powers of $h$
in the coefficients on $X^i u^j$. This may be checked on convergent
complex power series. Thus the first possible power is $h^2$.
All assertions are real on real input.

Here is a rule for checking the coefficients of (6).
Products of two degree-six coefficient polynomials are split by
$$
   VW=(VW\bmod R)+h^{-1}u[VW/R]_+ .                                \tag{8}
$$
In particular a product of orders $i,j\ge2$ contributes at orders
$i+j$ and $i+j-1$, both later than either input. At every order
solve the same system (7). The part involving $X^{17}$ obeys this
same convention, with the decomposition of $X^{17}$ in powers of
$R$.

## 3. The available spaces and actual products

For a right hand side $S(u)$ of (7), denote its solution by
$p_S,q_S,w_S$ and write $m_S=(p_S+q_S)/2$,
$j_S=(p_S-q_S)/2$. Use superscripts for the coefficients in $u$.
The labels and right hand sides used at the first three orders are
$$
\begin{array}{c|c|c}
\text{label}&\text{polynomial in }X& S\\ \hline
2&A&4u^6-\omega\\
B&B&4u^5\\
D&D&-u p_2q_2\\
C&C&4u^4\\
E&E&-p_2q_2\\
D_B&[AB/R]_+&-u(p_2q_B+p_Bq_2)\\
D_D&[AD/R]_+&-u(p_2q_D+p_Dq_2)
\end{array}                                                       \tag{9}
$$
The last four rows apply at $\Theta=a_0=b_0=0$. This table follows
by (8), including the third-order row $D$.

Define
$$
 M=\frac{F+G}{2h^4},\quad J=\frac{F-G}{2h^3},\quad
 C_h=[J/H]_+-\ell/h,\quad c=j_2^2,\quad \gamma=w_2-\beta c,
$$
where $j_2^2$ denotes the coefficient $[u^2]j_2$.
Set
$$
 A_h=\frac{W-\delta-\omega h^2 H-\beta h C_h}{\gamma h^2},
       \qquad R_h=C_h-hc A_h.                                      \tag{10}
$$
The constants $\gamma$ at our shapes are nonzero. For each label
$i$ other than $2$ put
$$
 s_i=j_i^2,\quad b_i=(w_i-\beta s_i)/\gamma,\quad a_i=s_i-c b_i,
\quad
 d_i=j_i^0+(\ell-j_2^0)b_i-k a_i,\quad
 e_i=m_i^0+(1/2-m_2^0)b_i-\ell a_i .                              \tag{11}
$$
Write $\mathbf b=b_B B+b_D D$ and similarly for the other letters.
Then
$$
        A_h=A+h\mathbf b+O(h^2),\qquad R_h=R+h^2\mathbf a+O(h^3).
$$
In fact $C_h=R+hcA+h^2\mathbf s+O(h^3)$ because the products of
degree-six polynomials with $A$ have degree below fourteen.
The same rule gives the next order using the final four labels of (9).

For a slope $t$ near its base value let $T=X^4+tX^3$ and put
$$
 I_h=\langle A_h,T, X^2,X,1\rangle,\quad
 V_h=I_h+\mathbb R R_h,\quad \mathcal W_h=V_h+\mathbb R H .
$$
The first four products attain $V_h$ by the free five-parameter
basis of [QUARTIC-56](QUARTIC-56.md), after triangular elimination.
Equations (10) give $C_h\in V_h$ and $W\in\mathcal W_h$.
The fifth product giving $H$ is proved in §7.

For products six and seven seek two positions $L/h$ satisfying
$$
        (H+L C_h/h)^2-Z^2=M+2L J/h\pmod{\mathcal W_h},
                     \qquad Z\in V_h.                              \tag{12}
$$
Two different real $L$ give both $M$ and $J/h$ by linear combinations.
Each left side is a single product of real factors. The final product
$(M+J/h)(M-J/h)$ plus $W/h^8$ is exactly (2).


## 4. Sixteen analytic equations

For each nearby $v$ there are unique $r,t_*$ near the indicated
base values such that
$$
        B-rD\in\langle A,X^4+t_*X^3,\Pi_2\rangle.
$$
Indeed the sixth, fifth, fourth and third rows in turn determine
the coefficient of $A$, $r$, the quartic coefficient and $t_*$.
We have $D_5=A_6^2\ne0$ and the quartic coefficient is nonzero.
Use $t=t_*+h\theta$. For $f\in\Pi_6$ let
$$
 \bar f=(A_h)_6 f-f_6 A_h,\qquad
 \pi_h f=\bar f_5,\qquad
 \sigma_h f=\bar f_3-t\bar f_4-\tau\bar f_5 ,
$$
where $\tau$ is chosen so that $\sigma_0D=0$.
Thus $\sigma_0B=0$ too. The pair $(\pi_h,\sigma_h)$ tests membership
in $I_h$. Use $\pi,\sigma$ for their limits.

For each position take six variables $p,L,z_A,z_T,z_2,z_1$ with
$p>0$. Define
$$
\begin{aligned}
 z_* &= 1-j_2^1,\qquad
 d=2cL^2+2z_*L-m_2^1,\quad y=d/(2p),\\
 Z_1&=z_A A_h+z_T T+z_2 X^2+z_1X,\qquad
 Z=pR_h/h+yA_h+hZ_1 .
\end{aligned}
$$
Together with $\ell,k,\theta,\Theta$ these give sixteen variables.
For each position subtract the right side of (12) from the left,
subtract the fourteenth coefficient times $H$, then write the result
$R g+f$ with $f,g\in\Pi_6$. Subtract $g(0)R_h$ and use $g,f$
for the updated decomposition with $g(0)=0$.
Use the eight equations
$$
    g_6,\ g_4,\ g_2,\ g_1,\ \pi_h g,\ h\pi_h f,\
                     h^{-1}\sigma_h g,\ \sigma_h f=0 .            \tag{13}
$$
For $h\ne0$ these are exactly (12).

For clarity, the cancellations making (13) analytic can be verified
before specializing any shape. The term in $R A/h$ cancels by the
definition of $y$. Modulo the low space $I_h$ the remaining order
$-1$ in $f$, and the order zero in $g$ modulo constants, are
$$
\begin{aligned}
 U&=(L^2-p^2)\mathbf b-2L\mathbf d-\mathbf e,\\
 V-2pZ_1&=2L^2\mathbf s-2p^2\mathbf a-d\mathbf b
          -2L\mathbf j^1-\mathbf m^1
          +\big((1+cL)^2-y^2\big)D-2pZ_1 .                        \tag{14}
\end{aligned}
$$
Here the boldface combinations use $B,D$ as in (11).
To obtain (14) replace $R^2$ by $H-A$, and use
$R=R_h-h^2\mathbf a+O(h^3)$ and
$A=A_h-h\mathbf b+O(h^2)$. For instance the terms $-m_0^1 R/h^3$
and $-2L j_0^1 R/h^3$ contribute
$(\ell+2Lk)\mathbf a/h$ modulo $R_h$.
All earlier negative powers in the projected low rows cancel.
Since $\sigma$ kills $B,D$ and $I_0$, (13) is analytic.

A symmetry will be used twice. Replace $h,\ell,\theta$ by
$-h,-\ell,-\theta$, keeping $k,\Theta,v,a_0,b_0$ fixed.
Exchange the two positions and negate their $L$'s, keeping their
$p$ and $z$ values after exchange. The two factors in (6) exchange
by uniqueness, $C_h,A_h,R_h$ are unchanged and $Z$ changes sign.
The zero equations are preserved even at zero by analytic extension
(the scaled rows only acquire signs). At a symmetric simple zero of
(13), $\ell,\theta$ are odd functions of $h$, and $k,\Theta,t,
A_h,R_h$ are even. In particular $A_h-A=O(h^2)$ on the branch.

## 5. Two symmetric zeros at the same high data

Choose
$$
 R=X^7,\quad A=X^6+X^4+X^3,\quad T_*=X^4+2X^3,\quad
 B=D/3+\kappa T_*,\quad C=\chi X^3,\quad
 Y_*=R^8+4AR^6+4BR^5+4CR^4 .                                    \tag{15}
$$
The precise $\kappa,\chi$ are defined below. This $Y_*$ already
has zero seventeenth coefficient. Here $r=1/3$, $t_*=2$, $\tau=2$.
At the base $\sigma f=f_3+f_6-2f_4-2f_5$, so
$$
    \sigma C=\chi,\qquad \sigma E=1,\qquad
    \sigma D_B=\kappa-2/3,\qquad \sigma D_D=-2 .                    \tag{16}
$$

Set $\ell=\theta=\Theta=a_0=b_0=0$.
There are two values of $k$ to be used,
$$
 k_1=1/8,\qquad
 192k_2^3-296k_2^2+112k_2-9=0,\quad .11<k_2<.12 .
$$
The cubic changes sign and is increasing on this interval.
Both satisfy $r(k)=1/3$ where
$$
 r(k)=\frac{3(8k^2-8k+1)(32k^2-16k+1)}
                  {32k(6k-1)(2k-1)^2}.
$$
The transfer (7) at $\ell=0$ gives
$c=m_2^1=0$, $\mathbf b=\mathbf e=\mathbf j^1=0$ and
$d_D+r(k)d_B=0$. Also, putting $r=r(k)$ in the following identities,
$$
\begin{aligned}
 a_*&=r a_B+a_D=-\frac{64k^2-24k+3}{16k(2k-1)^2(6k-1)},\\
 m_*&=r m_B^1+m_D^1=-\frac{32k^2-15k+2}{2(2k-1)^2(6k-1)},\\
 z_*&=-\frac{4k-1}{2(2k-1)},\qquad
 \gamma=-\frac{k(8k^2+4k-1)}{4(2k-1)} .
\end{aligned}                                                       \tag{17}
$$
For $\xi>1$ take
$$
   K=\frac{z_*^2\xi+m_*-1}{2a_*},\quad p=\sqrt{K/(\xi-1)},\quad
   L=\pm p\sqrt{\xi},\qquad
   \zeta=2K a_B-m_B^1 .
$$
For the two shapes $a_*>0$, $m_*>1$. By (14),
$U=-2L d_B\kappa T_*$, $V=\zeta\kappa T_*$.
Take $z_T=\zeta\kappa/(2p)$ and $z_A=z_2=z_1=0$.
This solves the first six rows of (13) for each sign.

For the last two rows let $i$ run through $C,E,D_B,D_D$. Define
$$
\begin{aligned}
 U_i^*&=K b_i-e_i+(1-z_*^2\xi)\mathbf1_{i=E},\\
 V_i^*&=z_* b_i+j_i^1\\
 &\quad+\mathbf1_{i=D_B}\left(-(1-z_*)a_B+\frac{z_*\zeta}{2p^2}\right)
 +\mathbf1_{i=D_D}\left(-(1-z_*)a_D-\frac{z_*\zeta r}{2p^2}\right).
\end{aligned}                                                       \tag{18}
$$
The two remaining rows evaluated at zero are
$\sum U_i^*\sigma i$ and $-2L\sum V_i^*\sigma i$, in reverse order.
For example the low row uses $A^2=RD+E$, giving the extra
$(1-z_*^2\xi)E$. In the high row the terms of order one from
$HC_h$, $R_h^2$, and $Z^2$ involving products with $A$ give,
after division by $-2L$ and projection,
$$
 -(1-z_*)[A\mathbf a/R]_+
       +\frac{z_*\zeta}{2p^2}[A(B-rD)/R]_+ .
$$
All the remaining terms use the order-four transfer in (9).
The direct polynomial recurrence in §6 also checks these rows.

Write $b_\ell=\partial_\ell(r b_B+b_D)$ and
$u_\ell=K b_\ell-\partial_\ell(r e_B+e_D)$ at $\ell=0$.
Then $u_\ell\ne0$ at the chosen points. The identities
$$
 \partial_\xi(U_i^*/u_\ell)=0,\qquad
 \deg_\xi(KV_i^*)\le2,\qquad
 (b_i-2a_*\mathbf1_{i=E})u_\ell=b_\ell U_i^*                         \tag{19}
$$
are rational identities from the six-by-six inverse in (7).
[The symbolic check](paired_identity.py) verifies (17)–(19)
with $r=r(k)$, including the $\ell$ derivatives. It also verifies
$\partial_\ell(r d_B+d_D)=0$ at this shape.
In particular the two equations
$$
     \chi U_C^*+U_E^*+(\kappa-2/3)U_{D_B}^*-2U_{D_D}^*=0
                  \qquad (k=k_1,k_2,\ \xi=2)                       \tag{20}
$$
determine real $\chi,\kappa$ accomplishing the low row for all
$\xi$ in question. For each $k_i$ use the root $2<\xi<3$ of
the corresponding equation with $V_i^*$ in place of $U_i^*$,
after multiplication by $K$. This is a quadratic by (19).
The interval computation below checks these choices. For orientation,
$\kappa$ is about $-2.967$, $\chi$ about $-4.119$, and the two
$\xi$ values about $2.678,2.314$.

## 6. A direct interval check of the derivative and the two limits

[The real interval check](paired_jet.py) uses Python and python-flint
with assertions enabled. It uses the ordered variables
$$
  z=(\ell,k,\theta,\Theta,
         p_+,L_+,z_{A+},z_{T+},z_{2+},z_{1+},
         p_-,L_-,z_{A-},z_{T-},z_{2-},z_{1-}).
$$
It encloses $k_2$ by rational bisection, solves (20), and uses
quadratic interpolation at $2,3,4$ and the quadratic formula.
All linear inverses and all distinct-from-zero tests use balls.
The equalities at $h=0$ follow algebraically from (14)–(20).
An enclosure containing zero is only a consistency check.

For details of the second test let $\mathcal R(h,z)$ be (13)
at the base data. Along $z=z_0+h d$ compute the first two Taylor
coefficients by (6)–(8) directly. The function `direct` uses the
fixed inverse (7) at order zero, moving higher-order changes of
$P,Q$ to the right hand side. It uses
$$
\begin{split}
 h^j:\quad Q(0) f_j+P(0) g_j+w_j
 &=\text{input}_j-\sum_{n=2}^{j-1}(Q_{j-n} f_n+P_{j-n}g_n)\\
 &\quad-\sum_{i+n=j}(f_i g_n\bmod R)
 -u\sum_{i+n=j+1}[f_i g_n/R]_+ .
\end{split}
$$
Here $Q(0),P(0)$ mean the shapes at $h=0$, the subscripts
$j-n$ are Taylor coefficients in $h$, and both product indices are
at least two. The auxiliary order-two transfer is differentiated
by the same linear inverse. Terms through $j=6$ suffice. Indeed
an omitted $j=7$ term with no $u$ is purely low and after division
by $h^4$ first contributes at order three to the low rows.
A term with $u$ first contributes at order four to the high rows.
The formula for $C_h$ needs through order five, $A_h$ through
order four, and $R_h$ through order five. The last high row is
divided by $h$ and the last low row is unscaled.

The coefficient $[h]\mathcal R(h,z_0+hd)$ is affine in $d$, so
subtracting its value at zero from its values at the sixteen
coordinate vectors gives the exact Jacobian $J_*$ at $h=0$.
The script verifies its invertibility on both branches and computes
$$
 z_1=-J_*^{-1}[h]\mathcal R(h,z_0),\qquad
 z_2=-J_*^{-1}[h^2]\mathcal R(h,z_0+h z_1).
$$
The two $\Theta$ entries of $z_2$ lie in $(-105,-104)$ and $(-99,-98)$.
For the first derivatives in $v$ use $B\mapsto B+hT_*$ and
$C\mapsto C+hX^3$ separately. Neither changes $r,t_*,\tau$.
These are variations only of coefficients among the 49 in the
theorem. The resulting two-by-two determinant lies between
$0.003$ and $0.004$. This proves (3) and gives the implicit
analytic branches of (13).

## 7. Closing the fifth gate

On each analytic branch $A_h-A$ and $R_h-R$ are divisible by
$h^2$. Seek a fifth product
$$
             (R_h+h^2 U_0)^2-h^2 Z_0^2
                          =H\pmod{V_h},\qquad
         U_0,Z_0\in\langle A_h,T,X^2,X\rangle.                     \tag{21}
$$
Add $A_h$ to the left before subtracting $H$ and dividing by $h^2$.
This gives an analytic equation modulo $V_h$ with eight rows.

Write $\ell_1=[h]\ell(h)$ at the base, and
$b^{(2)}=[h^2]A_h$. By evenness of $k$ and (11),
$$
 b^{(2)}=\sum_i b_i\, i+\ell_1\partial_\ell\mathbf b ,
$$
where the sum uses the four labels of (18) and the derivative
is at fixed $k$. We claim $b^{(2)}-2a_* E\in I_0$.
In fact the projected low equation one order after $U$ gives
$$
          \sum_i U_i^*\, i+\ell_1\partial_\ell U\in I_0 .
$$
Here $p,L$ changes do not affect the quotient, since at $\ell=0$
the first low expression is $-2L d_B(B-rD)$ for every $p,L$.
Also $I_h$ has zero first derivative. By (19) each of the four
coefficients of $b^{(2)}-2a_*E$ from the sum equals $b_\ell/u_\ell$
times its counterpart in the low equation. For the $\ell_1$ term
this holds modulo $I_0$ because $B=rD\bmod I_0$.
This proves the claim.

Now take
$$
          U_0=-a_B\kappa T_*,\qquad Z_0=\sqrt{2a_*}\,A
$$
at $h=0$. Since $[h^2]R_h=\mathbf a=a_*D+a_B\kappa T_*$,
the limiting residual of (21) is exactly $b^{(2)}-2a_*E$.
To check the derivative, the four $U_0$ directions cover
$R\langle A,T_*,X^2,X\rangle$. In the remaining high rows
$[A^2/R]_+=D$ and $[AT_*/R]_+$ have pivots 5 and 3,
so the $A,T_*$ directions of $Z_0$ are independent there.
The $X,X^2$ directions have zero high projection after removing
$R$ and the four mean directions. In fact $[AX/R]_+$ is constant
and $[AX^2/R]_+$ is affine. Their two
low reductions $AX\bmod R, AX^2\bmod R$ have $(\pi,\sigma)$
columns $(1,-4),(1,-1)$. Thus all eight directions are independent.
The real implicit function theorem supplies the fifth product on
both branches. To include nearby $v,a_0,b_0$ in (2), the
symmetric simple zero continues in these parameters. On the
resulting family $A_h-A$ and $R_h-R$ still vanish to order at
least two by the same parity and the initial values in (10).
Consequently the divided fifth equation is analytic in these
parameters as well and the implicit solution persists. This
completes (2) and the proof.


## 8. Two complete separating hyperplanes in the lower 35 coefficients

The leading equations give a further conclusion with no size
restriction on any of the lower 35 coefficients.

**Theorem.** Fix the top data $(Y_{35},\ldots,Y_{54})$ in a
neighborhood of the data (15). There are two real analytic scalar
values $q_i$ of these top data such that the two parallel affine
hyperplanes
$$
                            \sigma C=q_i,\qquad i=1,2,               \tag{22}
$$
in the remaining 35-dimensional real space are contained in the
closure of the true eight-product image. Each entire hyperplane
has dimension 34. The two values coincide at (15) and are distinct
on a nonempty open dense subset of a sufficiently small connected
neighborhood. More precisely, at any point of (22) **only the
coefficient $Y_{31}$ needs to be varied** to get actual solutions
arbitrarily close to it, with all other coefficients fixed.

The definition of $C$ in §2 is independent of $Y_{17}$ and all
lower coefficients. Likewise $R,A,B$ are determined by the top data
alone. For fixed top data the coefficient of $Y_{31}$ in $\sigma C$
is $A_6/4$, since $[X^{31}/R^4]_+$ is $X^3$ plus a polynomial of
degree at most two. In particular this coefficient is nonzero here.

Here are the details of the persistence for arbitrarily large changes.
At $h=0,\Theta=a_0=b_0=0$, the sixteen equations (13), as functions
of all the variables other than the high input, see $C$ only through
$\sigma C$ and do not see any lower coefficients. This also holds
for their full Jacobian, including the $\Theta$ column. Indeed the
first appearance of $C$ in (6) is $4h^4 C u^4$. Its response is
the row $C$ in (9). In (14) that row is still absent. In the next
low and high rows it enters linearly through a scalar multiple of
$C$, modulo $I_0$. To check this at arbitrary nearby shapes, its
changes in $A_h,R_h,C_h$ start respectively at
$h^2 b_C C,h^3 a_C C,h^3 s_C C$. In $M$ they start with
$m_C^0 C+h m_C^1 RC$, using only these two terms for the low
order zero and high order one. Similarly in $J$ they start with
$h j_C^0 C+h^2 j_C^1 RC$. In the projection of the low term of
order $-2$ a change of $A_h$ simply replaces $A$ by
$A_h-h\mathbf b-h^2 b_C C-\cdots$. The possible constant
multiple of $R_h$ removed from a high $RC$ term affects no
projected row at those orders. All other products with $C$
contribute later. These statements also hold with $\Theta$ free,
as its contribution to the same order is additive.

By (3) and the $\chi$ derivative of each $\alpha_i$, which lies
between $0.10$ and $0.13$, the equation $\alpha_i=0$ locally
determines a unique value $q_i$ of $\sigma C$. Both functions are
analytic in the top data. They cannot agree identically because
the two gradients in (3) are independent. At any fixed nearby top
data, choose an initial $C$ near the base with this projection.
For any other $C$ giving the same projection and **any** lower
coefficients, the preceding calculation gives exactly the same
limiting sixteen equations and Jacobian. The implicit function
theorem therefore supplies a branch at that point. Its neighborhood
can depend on the selected coefficients.

To check the fifth gate after this extension, at the symmetric limit
$\ell=\theta=0$, the row $\pi U=0$ forces $r=r(k)$ since $d_B\ne0$.
The row $\pi V=0$ gives the expression for $K$ of §5. The identities
(19) consequently apply at these nearby top data. In particular
$b^{(2)}-2a_*E\in I_0$ as in §7 regardless of the size of $C$.
In the limiting fifth equation take $Z_0=\sqrt{2a_*} A$ and take
$U_0=-a_B(B-rD)$ with its constant removed. The omitted constant times $R$ is free. This solves the limiting equation by exactly
the calculation of §7. Its Jacobian depends continuously on the
top data and stays invertible. Hence the actual fifth gate persists.

Finally solve (5) near $s=0$ for $Y_{31}$ instead of $s$, keeping
all other coefficients fixed. The derivative in $Y_{31}$ remains
nonzero by the same leading dependence. At every small $s>0$
the solution is actual and it tends to the requested point.
For fixed other coefficients its first variation is
$$
 \Delta Y_{31}(s)=
       s\,\frac{\Lambda-c_i(v)}{\partial_{Y_{31}}\alpha_i(v)}
                        +O(s^2).                                  \tag{23}
$$
Thus, when this numerator is nonzero, the adjacent one-sided
interval consists of actual solutions as well. In particular a
connected open gap over fixed top data cannot cross either plane
in (22). The closure statement does not assert exact evaluation
at every point of either plane.

## 9. Independent ordinary-power check

[The second derivative check](paired_rho.py) uses the two algebraic
starting points of §5 and recomputes the perturbation problem by
ordinary multiplication in $x=\rho X$ through order 56 in $\rho$.
Each positive order uses one 49-by-49 linear inverse for the two
corrections and the low remainder. It uses
$\widehat A=\gamma A_h$ and $C_h$ as coordinates, and takes
$$
  Z=p C_h/h+y'\widehat A+h(z_T T+z_2X^2+z_1X).
$$
Here $y'$ is independent. Multiply (12) by $h^4$, eliminate $H,C_h$
and project the two groups of six coefficients using $\widehat A$.
The raw thirteenth row is divided by $h^3$. The four other high rows
with indices $11,9,8,12$ use $h^4$, and the high transverse combination
uses $h^5$. The two remaining low rows use $h^3,h^4$.
The same two coefficients of $h^2$ in $\Theta$ and the same
two-by-two gradient determinant are enclosed independently in these
coordinates. This is a check of §6, not an additional hypothesis.


## 10. A global sufficient condition on the top 20 entries

There is also a form of the hyperplane conclusion independent of
the neighborhood of (15). In this section the top data
$(Y_{35},\ldots,Y_{54})$ are arbitrary real numbers. Define
$R,A,B,D,E$ and the projections $\pi,\sigma$ as above.
Assume $A_6\ne0$ and the quartic coefficient $\kappa$ in
$$
     B-rD=\kappa_A A+\kappa T_*+\Pi_2,\qquad
     T_*=X^4+t_*X^3
$$
is nonzero. Here $r=\pi B/\pi D$ and the equality determines $t_*$.
Put
$$
 d_0=\sigma D_D,\qquad
 \Delta=\sigma D_B-r\sigma D_D=A_6^2\kappa,\qquad
 \lambda=d_0/\Delta .
$$
The formula for $\Delta$ follows by dividing $A(B-rD)$ by $R$.
Only the $AT_*$ term survives $\sigma$.

**Global hyperplane criterion.** If
$$
                  r\le 1/3,\qquad \lambda\ge1/2,                    \tag{24}
$$
choose the smallest $k\in(0,1/8)$ with $r(k)=r$. Define
$$
\begin{aligned}
 u_B&=-\frac{16k^2+16k-3}{8k^2+4k-1},\\
 u_D&=\frac{(8k^2-8k+1)(512k^4+256k^3-416k^2+112k-1)}
                 {32k(2k-1)^3(8k^2+4k-1)} .
\end{aligned}
$$
Then the entire 34-dimensional affine hyperplane
$$
            \sigma C=r\,\sigma E-u_B\,\sigma D_B-u_D\,\sigma D_D     \tag{25}
$$
lies in the same-degree closure of the real eight-product image.
There is no size restriction on any of the coefficients.
When the two columns
$$
 (\pi,\sigma)(AX\bmod R),\qquad(\pi,\sigma)(AX^2\bmod R)              \tag{26}
$$
are independent, only $Y_{31}$ needs to be varied for approximation.
The adjacent one-sided conclusion (23) applies, with
$\partial_{Y_{31}}\alpha=k/4$.

Here are the details. The derivative of $r(k)$ is
$$
 \frac{3(4k-1)(256k^4-176k^3+64k^2-14k+1)}
               {32k^2(2k-1)^3(6k-1)^2}.
$$
The quartic in this expression is strictly decreasing on $[0,1/8]$.
Its second derivative is positive and its first derivative is negative
at $1/8$. Since $r(0+)=-\infty$, $r(1/8)=1/3$ and $r'(1/8)<0$,
the chosen inverse exists with $r'(k)>0$.
On this interval the determinant of the six nonconstant rows of (7)
is $-(2k-1)(8k^2+4k-1)/2$, $\gamma\ne0$, $a_*>0$, $m_*>1$,
and $d_B=4k(6k-1)/(8k^2+4k-1)\ne0$.
For $m_*>1$ use
$1-m_*=k(48k^2-24k+5)/(2(2k-1)^2(6k-1))$.

Use the two positions of §5 with
$$
    Z_1=\frac{\zeta}{2p}\,(B-rD-\text{constant})
$$
where the constant is the coefficient of $1$ in the displayed
basis of $I_0$. Formula (14) and the order-four projection (18)
apply without any condition that $R=X^7$. In particular the term
from $Z_1$ in (18) uses $D_B-rD_D$, since
$[A\cdot\text{constant}/R]_+=0$. Define the extra label $N$ by the
right hand side $4u^2$ of (7). It corresponds to varying $\Theta$
because $\sigma[X^{17}/R^2]_+=A_6$.

The symbolic identities simplify to
$$
 \frac{U_E^*}{U_C^*}=-r,\quad
 V_E^*=-r V_C^*,\qquad
 \frac{U_{D_B}^*}{U_C^*}=u_B,\quad
 \frac{U_{D_D}^*}{U_C^*}=u_D,\quad
 U_N^*=-U_C^*/k .
$$
Both $U_C^*$ and $u_\ell$ are nonzero. Their common potentially
vanishing linear factor is
$(4k-1)^2(8k-1)(\xi-1)-1<0$.
The other factors are checked in [paired_identity.py](paired_identity.py).
Thus (25) solves the transverse low equation independently of $\xi$.
After this substitution the high equation is
$$
                   \Delta f+d_0 g=0 .
$$
In terms of $y=\xi-1$, $t=1-4k$, $v'=1-6k$,
$w=16k^2-4k+1$ and $d'=(1-2k)(1-4k-8k^2)$, we have
$$
\begin{aligned}
 f&=V_{D_B}^*-u_B V_C^*
     =\frac{t^4v'y^2+t v'w y+4kw}{d'(t^2v'y+w)},\\
 g&=V_{D_D}^*-u_D V_C^*+r f=-\frac{w}{16k(1-2k)^3 v'} .
\end{aligned}
$$
All these rational identities are checked at the end of the symbolic
script. The function $-f/g$ increases strictly to infinity for $y>0$.
For the derivative the only constant term needing a sign check
is a positive multiple of $w-4kt=32k^2-8k+1$.
At $y=0$ its value is
$$
       \frac{64k^2(1-2k)^2v'}{(1-4k-8k^2)w}<1/2 .
$$
Indeed the difference from $1/2$ has numerator
$(1-8k)(1-104k^2+416k^3-384k^4)$ over twice the denominator,
and the second factor decreases to $3/32$ at $1/8$.
This proves existence of a simple real solution $\xi>1$.

For completeness one can check simplicity of all sixteen rows
without interval calculations. Eliminate the four $Z_1$ coefficients
at each position by the high rows $6,4,2,1$. Use $p_\pm,\xi_\pm$
as local coordinates with the chosen signs of $L$.
The two $\pi U$ equations solve for $\ell,k$, with columns
$\pi D\,u_\ell$ and $2L_\pm d_B\,\pi D\,r'(k)$ at the symmetric
point. Their derivatives in $p_\pm,\xi_\pm$ vanish there.
Next the $\pi V$ equations solve for $p_\pm$ since their derivatives
are $4a_*p_\pm(\xi_\pm-1)\pi D$.
The transverse low rows then solve for $\Theta,\theta$.
Their columns are $A_6 U_N^*$ and $2L_\pm d_B A_6\kappa$.
Their derivatives in the remaining two variables vanish by (25).
Finally the two transverse high equations solve separately for
$\xi_\pm$ by strict increase just proved. This gives the analytic
branches and $\partial_{Y_{31}}\alpha=k/4$ by the low rows.

The proof of the fifth gate in §8 now applies with (26).
For dependent columns the same closure conclusion follows by
continuity. Specifically one may first perturb $B$ in its $D$
direction to make $r<1/3$ and slightly vary $\kappa$ keeping
$t_*$ fixed to make $\lambda>1/2$. Then the rank condition can
be achieved by arbitrarily small perturbations in this open set.
It is the nonvanishing of a rational function nonzero at (15).
Adjust $Y_{31}$ to keep (25) and pass to the limit.
This last argument asserts closure in the full coefficient space,
allowing small changes in the top data.


## 11. Full actual fibers with 25 arbitrary intermediate entries

The following strengthening separates the quantifiers on the base.
The three adjustable coefficients suffice even for simultaneous
coverage of the entire six-dimensional fiber, with no size bound
on the 25 intermediate coefficients.

**Theorem.** Fix any top data $(Y_i)_{33\le i\le54,\ i\ne38}$
in a neighborhood of their values in (15). Prescribe **arbitrarily**
all $(Y_i)_{5\le i\le30,\ i\ne17}$. There is then a nonempty open set
of triples
$$
                             (Y_{31},Y_{32},Y_{38})
$$
such that **for every triple in this set**, all real values of
$Y_0,Y_1,Y_2,Y_3,Y_4,Y_{17}$ are simultaneously allowed. Each target
has an actual real evaluation of history 55. The open set of triples
can depend on the prescribed data. The construction also works
uniformly over any given compact set of the 25 intermediate entries.

**The leading equations.** In the two shapes near §5 write $k_i$
for the local roots of $r(k_i)=r$. These roots are simple by the
derivative of $r(k)$ in §10. The symmetric solution at $h=0$
has $\ell=\theta=0$ and the two $\pi$ equations impose $r(k_i)=r$
and the corresponding formula for $K$. The low transverse equation,
now with $\Theta$ free, gives
$$
 \frac{A_6}{k_i}\alpha_i=
        \sigma C-r\sigma E+u_i\Delta+v_i d_0,\qquad
 u_i=u_B(k_i),\quad v_i=r u_i+u_D(k_i).                             \tag{27}
$$
Here $u_B,u_D,\Delta,d_0$ are as in §10. The $\Theta$ entry follows
from $U_N^*=-U_C^*/k$ and $\sigma[X^{17}/R^2]_+=A_6$.
The formula applies locally at the common zero. In particular the
two conditions $\alpha_i=0$ require
$$
                  (u_1-u_2)\Delta+(v_1-v_2)d_0=0 .                \tag{28}
$$
At (15), varying $B$ by $T_*$ leaves $t_*,r,d_0$ unchanged and
changes $\Delta$ at rate one. The determinant in §6 thus implies
$u_1\ne u_2$. Since $\Delta\ne0$ and $d_0=-2$, also $v_1\ne v_2$.

Varying $Y_{38}$ instead changes $B$ by $(X^3+\Pi_1)/4$ per unit
and leaves $r,\kappa,\Delta$ unchanged. It changes $t_*$ at rate
$1/(4\kappa)$. Since $D_D$ has degree four and leading coefficient
$A_6^3$, $d_0$ varies at rate $-A_6^4/(4\kappa)$.
Thus (28) determines $Y_{38}$ near the initial value for each
allowed set of top data. For arbitrary $Y_{32}$, then choose $Y_{31}$
by the first condition in (27), whose derivative on the right is
$A_6/4$. Both conditions now hold. The two-by-two derivative in
$(Y_{38},Y_{31})$ has rank two by the same argument.

**Why arbitrary intermediate data are allowed.** On this simultaneous
locus, (13) has the same limiting solutions and the same nonsingular
Jacobians as at nearby data with the same top and same $\sigma C$,
by §8. The proof of (21) only requires this information and (19).
Thus $c_i$ is defined at every such base, for any finite intermediate
data. We claim that $c_i$ is a polynomial of total degree at most
two in all remaining lower data on this affine locus for fixed
$R,A,B$ and fixed $\sigma C$. Its coefficients vary continuously in
those top data.

Indeed the coefficients of (6) through order six depend affinely on
$C$ and the lower inputs. Every occurrence starts at order at least
four, and the first interaction of two of them has order at least
seven by (8). The changes in $A_h,R_h,C_h$ start at orders two,
three, three. Their coefficients through orders four, five, five
respectively are affine. In (12) a change in $Z$ starts at order two.
A product of two changes in $Z$ or in $C_h/h$ starts at order four.
A linear change in the raw residual starts at order zero in the low
part and order one in the high part. To see the same after reduction,
the coefficient of $R$ has initial order at worst $-3$ and its change
starts at order one, while $R_h-R$ changes at order three.
Thus eliminating $R_h$ introduces no earlier quadratic term.
The projections use $A_h$ linearly. Multiplying its change of order
two by the changed low and high residuals gives quadratic terms of
orders at least two and three respectively. In (13) the high
transverse row is divided by $h$, and the low transverse row is
unscaled. This proves that the first-order system coefficient is
affine and the second-order coefficient has degree at most two.
These statements hold as functions of the sixteen unknowns near
their limiting values. Since the order-zero equations are unchanged,
the two derivative solves of §6 prove the claim.

For the simultaneous locus vary $Y_{32}$ by $4d$ and adjust $Y_{31}$
as above. At (15) the resulting change in $C$ is exactly $dT_*$
and no lower coefficient of the expansion in $R$ is affected.
[The quadratic check](paired_extra.py) uses both coefficient
calculations at $d=0,1,2$ and verifies
$$
  -0.140 < (c_1-c_2)(2)-2(c_1-c_2)(1)+(c_1-c_2)(0)<-0.139 .
$$
This second difference is independent of all intermediate entries
by the total degree bound. It stays strictly negative on shrinking
the top neighborhood. This remains true when $R\ne X^7$, since
the change of the lower expansion coordinates along the line is
still affine and its direction depends only on the top data.

For any prescribed intermediate entries choose $Y_{32}$ avoiding
the at most two coincidences $c_1=c_2$. An arbitrarily small
variation suffices. For a prescribed compact set of such entries
one may instead take $|Y_{32}|$ sufficiently large, with the same
strict ordering on that whole set, by the negative quadratic
coefficient. Reorder the two branches so $c_1<c_2$.
Perturb $Y_{38},Y_{31}$ to arrange $\alpha_1>0>\alpha_2$
with arbitrarily small magnitudes. The rank just proved permits
this, and the quantities $\alpha_i$ are independent of the
intermediate entries. Use the scalar intersection of §1, now
splitting the line at a point between the two values of $c_i$.
On a compact set the neighborhoods, error constants and the strict
separation of the two $c_i$ may be taken uniform. For the last
assertion one can choose a common splitting point by observing
that the two separate quadratic leading coefficients in $Y_{32}$
are independent of the compact parameters and are different.
Their linear and constant terms stay bounded on the compact set.
All inequalities permit small simultaneous changes of the three
chosen entries. This proves the claimed open set and the exact
coverage for every fiber above it.


## 12. Uniform actual coverage on eight-dimensional affine planes

The two-scale argument can include **two more arbitrary directions**.
The high-degree leading terms of the extra directions are $X^{32}$
and $X^{33}$ up to nonzero scalars. Their lower entries are tied to
these according to (29) below.

**Theorem.** Take $v$ now to consist of the 47 coefficients
$Y_i$ with $5\le i\le54$ and $i\notin\{17,32,33\}$.
There exists a nonempty open subset of these data such that
each corresponding $Y_v$ admits the entire eight-dimensional
affine plane of exact history-55 evaluations
$$
 Y_v+4\Lambda X^{17}+a X^4+b X^3+\Pi_2+
                4V R^4 T_*+4W'(R^4 D-42 R^3 X^3) .                 \tag{29}
$$
Here $\Lambda,a,b,V,W'$ and the three low entries are all independent
arbitrary reals. The polynomials $R,D,T_*$ depend only on the fixed
top data in $v$. The notation $W'$ denotes a scalar, unrelated to
the remainder $W$ in (6). These affine planes together fill an open
set because the last two directions have distinct degrees 32 and 33,
do not change the data above 34, and have nonzero leading coefficients.

### 12.1. A uniform separation at the modified top data

Keep the shapes of §5 and their $\kappa,\chi$. Use
$$
\begin{aligned}
 R&=X^7,\quad A=X^6+X^4+X^3+6X,\quad T_*=X^4+2X^3,\\
 D&=[A^2/R]_+,\quad E=A^2-RD,\quad B=D/3+\kappa T_*,\\
 C&=(\chi-16)X^3-24000X,\qquad
 Y_\dagger=R^8+4AR^6+4BR^5+4CR^4 .                               \tag{30}
\end{aligned}
$$
Now $\sigma E=-47$, while $\sigma D_D=-2$ and
$\sigma D_B=\kappa-2/3$ are unchanged. The value of
$\sigma C-r\sigma E$ is unchanged since $r=1/3$. Equations
(18)–(20) give the same symmetric zeros. Alternatively the equalities
$U_E^*=-r U_C^*$ and $V_E^*=-rV_C^*$ give this at once.
The Jacobian proof of §10 applies to both values of $k$, including
the endpoint $k=1/8$, where its nonzero factors remain nonzero.
Here $\pi f=f_5$ and $\sigma f=f_3+f_6-2f_4-2f_5$ as before.
The columns in (26) are now $(1,-4),(1,5)$.

For each finite $V,W'$ the top change in (29) is exactly
$C\mapsto C+VT_*+W'D$ and a change $-42W'X^3$ in the
coefficient of $4R^3$ in the expansion of $Y_v$.
The projection $\sigma C$ is unchanged. By §11 at (30) the
difference $c_1-c_2$ is a quadratic polynomial of total degree at
most two in $(V,W')$. [The two independent interval computations](paired_eight.py)
evaluate it on the six pairs $(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)$.
For the form
$$
              d V^2+2eVW'+f W'^2+gV+jW'+l
$$
they both give
$$
  -.070<d<-.069,\qquad .0019<df-e^2<.0020,\qquad
 -590< l-\frac{fg^2+dj^2-2egj}{4(df-e^2)}<-589 .                 \tag{31}
$$
Thus the quadratic difference is strictly negative everywhere,
including a negative definite leading part.

### 12.2. Analytic dependence when the two coefficients escape

Use $\eta=h V$ and $\psi=h W'$ as independent small variables,
allowing their signs to be arbitrary. In the input to (6) the
additional terms are
$$
             4h^3(\eta T_*+\psi D)u^4-168h^4\psi X^3u^3.            \tag{32}
$$
In particular the analytic argument at $\rho=0$ applies unchanged.
In (11) and (14) the third-order labels now include
$\eta T_*+\psi D$ with right hand side $4u^4$. This additional
polynomial is killed by $\sigma$. The cancellation of all apparent
poles in (13) therefore still holds, even at fixed nonzero
$\eta,\psi$. The two real analytic mark solutions exist near
$h=\eta=\psi=0$ by the same invertible Jacobians.
They give functions $\Theta_i(h,\eta,\psi,v,a_0,b_0)$.
They are even under simultaneous sign reversal of $h,\eta,\psi$ by
the symmetry of §4, since (32) is unchanged when $u$ also changes
sign. This argument gives no separate evenness in each variable.

In particular the degree-two Taylor term in $h,\eta,\psi$ at
$a_0=b_0=0$, along $\eta=hV,\ \psi=hW'$, equals
$h^2 c_i(v,V,W')$. It agrees with the coefficient computed by fixing
the two real directions first, by uniqueness for each finite pair.
The Taylor coefficients vary continuously in $v$. It follows from
(31) that uniformly for nearby $v$ and all real $V,W'$,
$$
 c_2-c_1\ge c(1+V^2+W'^2),\qquad |c_i|\le C(1+V^2+W'^2)             \tag{33}
$$
for some $c>0$ and $C<\infty$. The two constants
$\alpha_i(v)=\Theta_i(0,0,0,v,0,0)$ still have independent
derivatives. This is verified in the two computations of (31),
or follows from (27) by the same $B,C$ variations as in §6.

### 12.3. Maintaining a genuine fifth product uniformly

The single-scale proof of the fifth product needs care here.
At fixed $\eta,\psi$, $A_h-A$ may start in order one. Write
$$
          A_h=A+h b'+O(h^2),\qquad R_h=R+h^2 a'+O(h^3)
$$
on the analytic mark solution, differentiating in $h$ at fixed
$\eta,\psi$. Then $\sigma b'=0$, since the third-order labels
for $b'$ belong to the span of $B,D,T_*$. Put
$$
     d_*=\sqrt{2a_*}>0,\qquad B_*=\frac{\pi b'}{2d_*},
$$
using $a_*$ at the corresponding reference shape (30).
In particular $B_*\to0$ as the parameters tend to the base.
For the fifth product take a mean and half-difference
$$
\begin{aligned}
 U &= R_h+h u_1 X+h^2(u_A A_h+u_T T+u_2 X^2),\\
 Z &= h(z_A A_h+z_T T)+w_1 X+w_2 X^2 .
\end{aligned}
$$
Seek $U^2-Z^2+A_h-H\in V_h$.
First solve coefficients $13,12,11,10,9$ divided by $h^2$
and coefficient $8$ divided by $h$. These quotients are analytic
also when $w_1,w_2$ are independent small variables. In the
first five rows the linearization of the mean directions and
half-difference directions has the respective pivots $13,11,9$
and $12,10$, the latter with nonzero multiplier $-2d_*$.
This uses the solution from §7 at the reference, with
$z_A=d_*, z_T=0$. The last row has derivative $2$ in $u_1$.
The implicit function theorem solves these six equations uniformly.
At $h=0$ the first five solved values are independent of $w_1,w_2$,
and $u_1=0$ at $w_1=w_2=0$.

Remove the coefficient at degree seven by $R_h$ and call the
remaining polynomial $f\in\Pi_6$. The last two equations are
$\pi_h f/h=0$ and $\sigma_h f=0$. At the reference with
$w_1=w_2=0$ their order-two constant residual before the division
vanishes by §7. More explicitly, as all variables approach the
reference,
$$
\begin{aligned}
 \frac{\pi_h f}{2d_* h}
 &= B_*-w_1-w_2+o(|h|+|w_1|+|w_2|),\\
 \sigma_h f
 &= 2w_2^2-2w_1w_2+
                   h(8d_* w_1-10d_*w_2)
                   +o\big((|h|+|w_1|+|w_2|)^2\big).                 \tag{34}
\end{aligned}
$$
Indeed the term $-(w_1X+w_2X^2)^2$ has zero fifth projection
and transverse projection $(A_h)_6(t w_2^2-2w_1w_2)$.
The two cross terms use the columns $(1,-4),(1,5)$ above.
Their degree-seven correction by $R_h$ instead of $R$ changes
the remainder only in higher orders. At $w_1=w_2=0$ the only
first-order term before projection is $h b'$. Its transverse
projection at zero is identically zero for all nearby parameters.
The remaining coefficients are continuous, giving the uniform
little-oh statements. In particular the first equation of (34)
is analytic.

Solve this first equation for $w_1$ by the implicit function theorem.
The second equation becomes
$$
   4w_2^2-(2B_*+18d_*h)w_2+8d_*hB_*
                     +o\big((|B_*|+|h|+|w_2|)^2\big)=0 .
$$
The quadratic part has discriminant
$4((B_*-7d_*h)^2+32d_*^2h^2)$, positive definite in $(B_*,h)$.
At the vertex the left hand side is strictly negative for small
parameters and $h\ne0$. At $w_2$ equal to a sufficiently large
fixed multiple of $|B_*|+|h|$ it is positive. Both points stay
in the implicit domain on shrinking the parameters. This gives
a real fifth product for every such parameter choice. No analytic
choice of its last scalar root is required.

### 12.4. The uniform intersections

Use $N=1+|\Lambda|+V^2+W'^2$. The exterior theorem bounds the
remaining search by $|a|+|b|\le C N^{53/39}$, since the other
growing terms have degrees at most 33 and coefficients
$O(1+|V|+|W'|)$, and $53/46<53/39$. These terms can also contribute
to the quartic and cubic coefficients, by at most this same linear
bound. For $s=h^2\le\epsilon/N$ the augmented analytic variables
are uniformly small. The Taylor estimate in (5) becomes
$$
 \alpha_i(v)-s(\Lambda-c_i(v,V,W'))+O(s^2 N^2)
$$
since $(|h|+|\eta|+|\psi|)^4=O(s^2N^2)$.
At each input (33) permits choosing one of $\Lambda-c_1>0$ and
$\Lambda-c_2<0$ with magnitude at least $c' N$ for a uniform
$c'>0$. Indeed take the first when $\Lambda$ lies above the midpoint
of the two $c_i$ and the second otherwise, and use the upper bound
in (33) if $|\Lambda|$ dominates. As in §1 choose a small fixed
$\epsilon>0$ and then a nonempty open set of $v$ with
$0<\alpha_1(v)<c'\epsilon/4$ and
$-c'\epsilon/4<\alpha_2(v)<0$.
Each input gives a crossing at positive $s$. The previous subsection
provides a genuine real fifth gate there, completing the theorem.
