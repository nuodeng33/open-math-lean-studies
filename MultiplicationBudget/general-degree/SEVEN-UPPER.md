# Real seven-product evaluation of the upper coefficients at degree 44

The [cubic-line theorem](CUBIC-LINE.md) gives the stronger
unrestricted projection omitting only degree three. The purpose of
this proof is to identify the exact restriction on a fixed prefix,
its removal by changing the fourth product, and the behavior of a
family with unbounded weights.

Work over $\mathbb R$, starting with $1,X$, with arbitrary free linear
combinations of the available polynomials. Count only nonscalar products.
Write $Y_i=[X^i]Y$. The main target $Y$ is monic of degree 44
with $Y_{43}=0$.

**Theorem.** If
$$
               Y_{41}\ne0,\qquad
               Y_{39}\ne \frac{10}{11}Y_{42}Y_{41},
$$
there is a real program using seven products whose polynomial agrees
with $Y$ at all degrees from 44 down to 11 and also at $8,4,2,1,0$.
The same program realizes all these coefficients together. The only
unspecified coefficients are
$$
                          10,\ 9,\ 7,\ 6,\ 5,\ 3 .
$$
Their errors need not be small. This proves exact coverage of the
indicated projection on a real Zariski open set. It leaves the
same-degree density question at 44 open.

We use the history of [SEVEN-FLAG](SEVEN-FLAG.md) and the real
two-product pencil of [PENCIL-44](PENCIL-44.md). The first part of
the proof explains why building the program from a degree-32 output
while keeping four old products can fail. It also identifies exactly
where that obstruction disappears when the fourth product is allowed
to change. The upper projection uses a different construction, first
with a tangent to the product map and finally with two distinct real
products.

## 1. Nine coordinates for the first thirteen drops

For a Laurent series at infinity, let $\operatorname{res}$ take the
coefficient of $X^{-1}$, let $[\,]_+$ and $[\,]_{>0}$ take the
nonnegative and strictly positive powers, and let $O(X^j)$ mean
Laurent degree at most $j$. A drop of $i$ means the coefficient $i$
places below a specified leading degree.

Put
$$
 E=\langle 1,X,X^2,X^4\rangle,\qquad E_+=\langle X,X^2,X^4\rangle,
 \qquad T=HL,\qquad V=E+\langle H,T\rangle ,
$$
where $H$ is monic of degree eight with $H_7=H_0=0$,
$L=X^4+L_2X^2+L_1X$, and $h=\operatorname{res}(H/L)\ne0$.
The space $V$ is available after four products. Compute $X^2,X^4$,
then multiply
$$
          (X^4+aX^2+bX)(X^4+cX^2+dX).
$$
Choose distinct reals $a,c$ with $a+c=H_6$, then solve
$b+d=H_5,\ ad+bc=H_3$. Correct by $E$ to obtain $H$, and multiply
by $L$ to obtain $T$. In the notation of PENCIL-44 the triple
$(H,L,T)$ here is $(s,q,H)$ there.

For the rest of this section and §2 take $n\ge2$ and $N=12n+8$.
Consider a monic polynomial $Y$ of degree $N$ whose drops $1,2,3,5$
agree with $T^nH$. Modulo degree at most $N-14$ write
$$
     Y=T^n(H+W)+A T^{n-1}H^2+T^{n-1}H v+C T^{n-2}H^3 ,
     \qquad W\in E_+,\quad v\in E,\quad A,C\in\mathbb R.            \tag{1}
$$
These are nine independent affine coordinates. Indeed the four
specified drops are unaffected, and on the displayed space
$$
 A=\operatorname{res}(Y/T^n)/h,\qquad
 W=[Y/T^n-H-AH/L]_{>0},\qquad
 C=\operatorname{res}\big(Y/(T^{n-1}H)\big)/h .
$$
For example $v/L$ and $H/L^2$ have degree at most zero and no
$X^{-1}$ term. In the last formula all other displayed terms give
polynomials after division. The four components of $v$ then enter
at distinct leading powers. The ambient dimension is also nine.

Multiplication by $T+bH+u$ with $u\in E$ increases $n$ by one and
induces
$$
                     (W,A,C)\longmapsto(W,A+b,C+bA).              \tag{2}
$$
The coefficient of the old $v$ in the new $v$ is the identity. The
cross terms beginning at drop 12 have vanishing drop 13 and can be
absorbed in the constant component of the new $v$. For instance the
term with $Wu$ uses $Wu/H$ after division by $T^nH$, of degree at
most zero with zero residue. Terms of drop at least 14 remain outside
the projection.

## 2. A sharp restriction at a fixed fourth space

At $n=2$ begin with the product of the three factors
$$
              H+W,\qquad T+aH+u,\qquad T+a'H+u',                 \tag{3}
$$
with $u,u'\in E$, using either order of multiplication. Allow all
readouts in the two endings with degree patterns $(20,32)$ and
$(24,32)$ after $V$. Then $A=a+a'$ and $C=aa'$.

To see that lower readouts cause no loss of generality, absorb a
multiple of the first product into the last factor as a constant,
up to a correction in $V$. For the $(24,32)$ order a constant
in the degree-eight factor can be absorbed into the $v$ coordinates
up to terms of degree at most 20. Write the extra
term as $d(T+aH+u)(T+a'H+u')$. Its only contribution above degree
20 is that of $dT^2$, which corresponds to adding $dL$ to
$v$ in (1), since $T^2=THL$ and $L\in E$. For the $(20,32)$ order
an addition from $V$ to the first product can be multiplied by the
last degree-twelve factor. Replace any $T$ in this addition by
$T+aH+u$ minus a term of degree at most eight. The new degree-24
contribution is again a scalar times the product of the two
degree-twelve factors. In either order the remaining contributions
of degree 20 are centered, and the terms below 20 have degree at
most 18 after the degree-20 heads are removed. They do not change
$A$ or $C$. Conversely varying $u$ already gives all four $v$
coordinates. Its leading multiplier is $TH$ with coefficient one,
and corrections to that multiplier start four drops later, giving
a triangular map with unit diagonal.

Following (3) by $n-2$ multiplications as in (2), with no additional
high corrections, gives the precise test
$$
                         C\le\frac{n-1}{2n}A^2 .                 \tag{3a}
$$
Indeed $A,C$ are the first two elementary symmetric functions of $n$
real numbers. The sum of squares of their deviations from their
mean is $(n-1)A^2/n-2C$, and can be any nonnegative number at a
prescribed sum. The thresholds at degrees 32, 44, 56 are respectively
$A^2/4,A^2/3,3A^2/8$. Dropping the thirteenth row removes the
restriction, since a change of $C$ can then be compensated in $v$
by subtracting the polynomial part of that change times $H/L$.

At $n=3$ a parallel pair realizes all nine coordinates at the
same prefix. Take
$$
             F=T^2+A TH+C H^2+T l,\qquad G=T(H+W),\qquad l\in E.
$$
At each of two distinct sufficiently large real positions $z$,
choose real $a\ne b$ with $a+b=A+z,\ ab=C$. Solve
$u+v=l+zW,\ av+bu=0$ in $E$. Then
$$
           (T+aH+u)(T+bH+v)=F+zG+uv .
$$
Subtract the degree-eight coefficient of $uv$ times $H$. The error
has degree at most six because $uv$ has no seventh slot. Interpolate
the two products at their positions to get $F,G$ up to errors of
degree at most six. Their product is correct through degree 31.
Varying $l$ prescribes $v$ in (1) by a unit triangular map.
Appending a multiplication by $T$ gives the same freedom at 56.

For a strict example set $H=X^8+X^3,\ L=X^4$ and
$Y=(T^2+H^2)TH$. The directions $T^2\pm3TH+H^2$ both split over
$\mathbb R$, so $Y$ is available in seven products. Here $A=0,C=1$.
There is no decomposition
$$
       Y=(T+bH+u)Y_{32}+\text{a polynomial of degree at most 30}
$$
with a degree-32 six-product output using the same fourth space.
For the two orders above this follows from (3a). For completeness
the fifth product has to reach degree at least 16 and at most 24.
If both inputs of the sixth use it, it must have degree 16, made
by $(12,4)$ or $(8,8)$. Otherwise the only possibilities are the
orders already treated. Indeed independent final products from
$V$ cannot reach 32, and degree above 32 at the last product
cannot be canceled by the old space.

For a degree-16 fifth product the drops $2,3,5$ of $Y_{32}$
must agree with $T^2 e^2$ for a monic quartic $e\in E$ in the
first case, or with $H^4$ in the second. Terms containing a lower
factor start at drop four with vanishing next coefficient. The
proposed decomposition also forces these drops to equal those
of $T^2 H$. The first case therefore requires $H_3=H_6H_5/2$.
The second first requires $H_6=2L_2,H_5=2L_1$ and then the same
condition on $H_3$. The example violates it. The strict exclusions
persist relatively on nearby compatible prefix and target pairs.

### Exactly what changes when the prefix can move

Write
$$
 D=[H/L]_{>0},\quad W=wD-q_2X^2-q_3X,\qquad
 \eta=-\operatorname{res}(W^2L/H)=h w^2-2q_2q_3 .
$$
For the last identity use $DL/H=1-D_0L/H-hX^{-5}+O(X^{-6})$,
where $D_0=[H/L]_0$. In particular $D$ is monic in $E_+$.
For fixed $Y,L$ vary $H$ by $\Delta\in E_+$. The four prescribed
drops and $h$ are unchanged. Differentiating (1) gives
$$
 \delta A=0,\qquad \delta W=-(n+1)\Delta,\qquad
 \delta C=-\frac n h\operatorname{res}(WL\Delta/H),\qquad
 \delta\eta=2(n+1)\operatorname{res}(WL\Delta/H).
$$
Indeed $\delta A=-n\operatorname{res}(Y\Delta/(HT^n))/h$,
where the leading term is a polynomial and $W\Delta/H$ and
$\Delta/L$ have zero residue. For $\delta C$ use
$-n\operatorname{res}(Y\Delta/(H^2T^{n-1}))/h$. The other
possible terms are polynomials, have degree below $-1$, or involve
$v\Delta/H$ and $\Delta/L$, both with zero residue. In $\delta\eta$ the
denominator variation has zero residue by the same missing slot.
Consequently
$$
                          C+\frac{n\eta}{2(n+1)h}                 \tag{4}
$$
is invariant. Since $W$ can be prescribed freely, $\eta$ ranges over
$\mathbb R$ and (3a) can always be achieved. For instance in the
example above $\Delta=-X^4/2$ gives $W=2X^4,A=0,C=-1/2$.

This change keeps the three-product space $E+\langle H\rangle$.
It really changes the fourth space unless $\Delta=0$. If
$(H+\Delta)L'-HL\in E+\langle H\rangle$, comparison in degrees
10 and 9 forces $L'=L$. Then $\Delta L\in E+\langle H\rangle$,
and division by $L$ followed by taking the residue forces the
coefficient of $H$ to vanish. This implies $\Delta=0$. Thus the
fixed-prefix example supplies no obstruction for a variable prefix
even on the nine coordinates.

## 3. A quotient with the required leading coefficients

Return to $n=3$. Choose $H,L$ so that $H^4L^3$ has the prescribed
drops $2,3,5$. Explicitly these equations are
$$
\begin{aligned}
 Y_{42}&=4H_6+3L_2,\qquad Y_{41}=4H_5+3L_1,\\
 Y_{39}&=4H_3+12H_6H_5+6L_2L_1+12(H_6L_1+H_5L_2).
\end{aligned}                                                     \tag{5}
$$
The three entries of $H$ at $4,2,1$ can be used to choose
$W$ by §2. Define
$$
 B=H+W,\quad \sigma=\operatorname{res}(WL^2/H),\quad
 I=C+3\eta/(8h)-A^2/3 .
$$
For now require $h,\sigma,q_2,q_3$ nonzero. Choices satisfying
these requirements will be made below. Given a scalar $g$ put
$$
 f=A-g,\quad k=C-fg,\quad c=f-2g,\quad
 K=k-fg+g^2=C-A^2/3+c^2/3 .
$$
For a scalar $d$ use the Laurent series
$$
\begin{aligned}
 G_0&=B(T+gH)+dT,\qquad Q_0=Y/G_0,\qquad q=Q_0/G_0,\\
 a&=Bq,\qquad p=B^2 q/G_0,\qquad b=Bq/G_0,\qquad
 \ell=B^3 q/G_0^2 .
\end{aligned}
$$
The letters $a,b,c,d$ are local to this construction. For each $d$
there are unique $v_0\in E_+$ and $u_0\in E$ with
$$
             Q_0=T^2+fTH+kH^2+T v_0+H u_0+O(X^7).                \tag{6}
$$
Indeed multiplying the proposed polynomial by $G_0$ gives in (1)
the prescribed $W,f+g=A,k+fg=C$. The three entries of $v_0$ and
the degree-four entry of $u_0$ prescribe the four $v$ coordinates
successively, with leading coefficients one in quotient degrees
$16,14,13,12$. Equation (1) now accounts for all quotient degrees
down to 11. The other three entries of $u_0$ match degrees $10,9,8$.

The $X^7$ coefficient of the residual in (6) is
$\operatorname{res}(Q_0/H)$. Its derivative in $d$ is
$-\operatorname{res}(qL)=\sigma$. To verify this and the later
coefficient formulas, divide (6) by $G_0$ and expand to get
$$
 q=L+(f-g)-WL/H+K/L+W^2L/H^2-(f-g)W/H
                 +v_0/H-dL/H+O(X^{-6}).                          \tag{7}
$$
The terms of degree at most $-4$ displayed after $-WL/H$ have
zero coefficient at $-5$. Hence, writing $q_5=-\operatorname{res}(WLX^4/H)$,
$$
\begin{gathered}
 q_{-1}=0,\quad q_{-2}=q_2,\quad q_{-3}=q_3,\quad q_{-5}=q_5,\quad
 \sigma=-q_5-L_2q_3-L_1q_2,\\
 \operatorname{res}(qZ)=-\operatorname{res}(WLZ/H)\quad(Z\in E),\\
 \operatorname{res}(qW)=\eta,\qquad \operatorname{res}(qD)=wh .
\end{gathered}
$$
Here and below a negative subscript denotes a Laurent coefficient.
We use the unique $d$ making $\operatorname{res}(Q_0/H)=0$.
The error term in (6) is now $O(X^6)$. Also
$$
\begin{aligned}
 a&=T+(f-g)H+K H/L+v_0-dL+\text{constant}+O(X^{-2}),
       &\operatorname{res}a&=Kh,\\
 p&=1+c/L+O(X^{-8}),&
 b&=1/H+O(X^{-12}),\qquad
 \ell=1/T+O(X^{-16}).
\end{aligned}                                                     \tag{8}
$$
For the first identity divide $Q_0$ by $T+gH+dT/B$. The
strictly positive part of $-dT/B$ is $-dL$ and it has zero
residue. For the second divide $Q_0$ by the square of that
denominator.

## 4. Two products approaching a tangent

Take a polynomial $r$ in $\langle X^2,X\rangle$, scalars $e,j$,
a polynomial $J\in E_+$, and $v,u,Z\in E$. The letter $v$ here
is a fresh variable. Use
$$
\begin{aligned}
 R&=T+gH+r,& G&=BR+dT+eB+J+j,\qquad Q=Y/G,\\
 P&=T+(f-g)H+v-r,& U&=KH+u-gv-cr-KW,\\
 F&=RP+BU+Z=T^2+fTH+kH^2+Tv+Hu+M+Z,\\
 M&=r(v-r)+W(u-gv-cr-KW).
\end{aligned}                                                     \tag{9}
$$
A program with two additional products can compute $BR$ and
$(B+tP)(R+tU)$. At any $t\ne0$ their difference divided by $t$,
plus $Z$, gives $F+tPU$. One further product gives $(F+tPU)G$.
The case $t=0$ is used only to solve equations in this enlarged
chart. Section 10 returns to actual nonzero $t$.

We first impose $F=[Q]_+$. The expansion through $X^{-7}$ is
$$
 Q=Q_0-a(r+e)-q(J+j)+p(r+e)^2+2b(r+e)(J+j)
                       -\ell(r+e)^3+O(X^{-8}).                 \tag{10}
$$
It is the reciprocal series for $G=G_0+B(r+e)+J+j$. In
nonnegative degrees, $q(J+j)$ agrees with $LJ$ modulo $E$.
Indeed $[WLJ/H]_+$ has degree at most four with zero cubic slot.
Likewise $[p(r+e)^2]_+$ agrees with $r^2$ modulo $E$.

For a free scalar $\zeta$ one obtains
$$
             v=v_0-r-e-\zeta,\qquad
             u=u_0-(f-g)r+\zeta L+\text{constant}.               \tag{11}
$$
The constant in $u$ solves degree eight once all higher rows have
been matched. The seventh row vanishes automatically by (6), (8)
and (10). For the remaining comparison use
$$
 \pi:\{A'\in\mathbb R[X]_{\le8}:A'_7=0\}
       \longrightarrow \{A'\in\mathbb R[X]_{\le8}:A'_7=0\}/(E+\langle H\rangle).
$$
This quotient has dimension three. The map
$J\mapsto\pi(LJ)$ on $E_+$ is invertible by the division argument
at the end of §2. Neither the constant correction to $u$ nor the
dependence of (11) on $e$ enters the projected residual. After
solving for $J$, the four entries of $Z$ finish the comparison.

More precisely,
$$
   J=J_{\rm base}(r)-\zeta W,\qquad
   \pi(LJ_{\rm base}(r))=\pi(3r^2+rN_0+N_1)                     \tag{12}
$$
for $N_0\in E$ and $N_1$ independent of $r,e,j,\zeta$.
To see this, the term $M$ contributes $-2r^2+\zeta WL$ besides
terms constant and linear in $r$ modulo $E$, while (10) contributes
$r^2$. In the remaining linear term from $ar$, (8) leaves only
multiplication of $r$ by an element of $E$ after the higher terms
have been matched. The negative part of $a$ times $r$ contributes
only to $E$. These computations also give the nonsingular
eliminations for the polynomial part. One may solve the eighth
row simultaneously with the three projected equations, since
the constant in $u$ changes that row by one and its effect
modulo $E+\langle H\rangle$ is zero.

## 5. First five negative rows

Use a large positive parameter $s$ and write
$$
\begin{gathered}
 V_0=X^2+\alpha X,\quad r=sV_0,\quad \zeta=-s^2\beta,\quad
 e=s^2 E_0,\quad j=s^3 z,\\
 J=s^2 P_0+sJ_1+J_0,\qquad
 P_0=-(6\alpha/h)D+\beta W,\qquad m=(P_0)_4=-6\alpha/h+\beta w .
\end{gathered}                                                     \tag{13}
$$
Indeed $\pi(LD)=\pi(-hX^3)$ by division of $H$ by $L$, while
$\pi(3V_0^2)=\pi(6\alpha X^3)$. Equation (12) gives (13).

Divide $Q_{-1},\ldots,Q_{-5}$ by $s^2,s^3,s^3,s^4,s^3$,
respectively. The five row functions are regular in $1/s$ at zero.
Their limiting equations are
$$
\begin{aligned}
 0&=-Kh E_0+2\alpha(c+3w)-\beta\eta,\\
 0&=2(cE_0+m)-zq_2,\\
 0&=2\alpha(cE_0+m)-zq_3,\\
 0&=E_0(cE_0+2m),\\
 0&=2c E_0[V_0/L]_{-5}+2[V_0 P_0/H]_{-5}-zq_5 .
\end{aligned}                                                     \tag{14}
$$
For the first row use $\operatorname{res}(qP_0)=-6\alpha w+\beta\eta$
and $\operatorname{res}(cV_0^2/L)=2\alpha c$.
For the fifth, $1/L$ and $P_0/H$ have no term at $-5$, so the
possible $s^4$ term disappears. The two coefficients needed there are
$$
 [V_0/L]_{-5}=-L_1-\alpha L_2,\quad
 [V_0P_0/H]_{-5}=-\beta(q_3+\alpha q_2)-m(L_1+\alpha L_2).
$$

As a first consequence, at a fixed compatible prefix we can generically
match through degree 15. Set $E_0=0$. Then
$$
 \alpha=q_3/q_2,\qquad z=2m/q_2,\qquad
       \beta(2q_2q_3-w\sigma)=-6\alpha\sigma/h .
$$
The first row determines $c$, hence $g$. In addition to the current
guards require $m(2q_2q_3-w\sigma)\ne0$. These conditions occur for
$H=X^8+X^3,\ L=X^4,\ W=X^4+X^2+X$. The fourth row solves $E_0$
with derivative $2m$, and all the other eliminations above have
nonzero derivative. This gives a simple real limiting solution.
The passage to finite parameters is detailed in §10.

## 6. A sixth row and a variable prefix

Dividing $Q_{-6}$ by $s^4$ gives at $1/s=0$
$$
       0=-c L_2 E_0^2+2E_0((P_0)_2-H_6m)+2z .                  \tag{15}
$$
The last term comes from $2b r j$. The cubic in (10) contributes
at most $s^3$ in this row. Choose the other solution of the fourth
row of (14), with $m c\ne0$. Successively that row, the second,
the third, and (15) give
$$
 E_0=-2m/c,\qquad z=-2m/q_2,\qquad
 \alpha=q_3/q_2,\qquad c=\beta q_2^2 .                            \tag{16}
$$
For elimination one may use $E_0,m,c$ as expressions involving
$\alpha,\beta$ and the fixed data at each stage. Equivalently
the third row minus $\alpha$ times the second gives
$z(\alpha q_2-q_3)$, and $(P_0)_2=m(H_6-L_2)-\beta q_2$
reduces (15) to $2z-2E_0\beta q_2=0$.
All four eliminations are regular. The remaining two equations are
$$
         2\beta q_2q_3+m\sigma=0,\qquad
         2hKm/c+2\alpha(c+3w)-\beta\eta=0 .                      \tag{17}
$$

For an intermediate result take $L_2=Y_{42}/11,\ L_1=Y_{41}/11$,
so (5) gives $H_6=2L_2,\ H_5=2L_1$ and determines $H_3$.
Then $D=L$, $h=H_3-2L_2L_1$ and $\sigma=-hw$.
For this paragraph suppose $hI\ne0$. By §2 we may specify
$W$ without changing $I$. Choose a fixed nonzero $q_2$ and put
$q_3=\rho h w^2/q_2$ for $\rho\notin\{0,1/2\}$. Thus
$\eta=h w^2(1-2\rho)$. Equations (16) and the first of (17)
yield
$$
 \beta=6\alpha w/\eta,\qquad c=\frac{6\rho w}{1-2\rho},
 \qquad m/c=\frac{2\alpha}{h w}.
$$
The other equation becomes $K+cw/2=0$, equivalently
$$
 I+w^2\Phi(\rho)=0,\qquad
 \Phi(\rho)=-3(1-2\rho)/8+12\rho^2/(1-2\rho)^2+3\rho/(1-2\rho).
$$
The values at $1/100$ and $1/4$ have opposite signs. Choose the
sign opposite to $I$ and take $w>0$. Each elimination is invertible
locally, ending with derivative $2w\Phi(\rho)\ne0$. This proves the
six-row result through degree 14 with the stated extra assumption.
The next argument does not need $I\ne0$.

## 7. A seventh row and its first nonautomatic order

For the rest of the proof fix $L_2=\lambda$ and use a second large
positive parameter $x$, distinct from $X$. Write
$$
 \begin{gathered}
 j_* = Y_{41}/11,\qquad h_*=(Y_{39}-10Y_{42}j_*)/4,\qquad
 H_6=(Y_{42}-3\lambda)/4,\\
 L_1=(Y_{41}-4\delta/x)/11,\qquad H_5=2L_1+\delta/x,\qquad
 q_2=x,\qquad q_3=h y/x .
 \end{gathered}                                                   \tag{18}
$$
Use (5) to determine $H_3$. Thus $h\to h_*$ as $x\to+\infty$.
Indeed $h=H_3-H_6L_1-H_5L_2+2L_2L_1$, and substituting the
limiting $H_5=2j_*$ gives $Y_{39}=4h_*+10Y_{42}j_*$.
Both $h_*$ and $j_*$ are nonzero by hypothesis. The coefficients
of $H$ at $4,2,1$ are chosen to realize $W=wD-q_2X^2-q_3X$ by
§2. Direct expansion gives
$$
 \eta=hw^2-2hy,\qquad
 \sigma=-hw+\delta+(H_6-2L_2)hy/x,\qquad
 D=X^4+(H_6-L_2)X^2+(H_5-L_1)X.
$$
The invariant $I$ is bounded and smooth in $1/x$ for fixed
$\lambda$, since it can be computed before the change of $H$
at $4,2,1$. Its limit $I_*$ is independent of $\delta,w,y,c$.

After (16), with $c,w,y,\delta$ still variable,
$$
\begin{gathered}
 \alpha=hy/x^2,\qquad \beta=c/x^2,\quad E_0=\bar E/x^2,\qquad
 \bar E=12y/c-2w,\\
 m=-cE_0/2,\qquad z=-2m/x,\qquad P_0=mD-cV_0/x .
\end{gathered}                                                     \tag{19}
$$
Define two linear operations on Laurent series by
$$
 \mathcal D_3(F)=F_{-3}-\alpha F_{-2},\qquad
 \mathcal D_7(F)=F_{-7}-\alpha F_{-6}+(L_1-\alpha L_2)F_{-4}.
$$
At the limiting solution of the first six rows the additional equation
for $Q_{-7}$ becomes
$$
\begin{split}
 S={}&\mathcal D_7(2E_0 p V_0+2b V_0P_0-zq-\ell V_0^3)\\
     &-\frac{2}{x}\mathcal D_3(-E_0 a-qP_0+pV_0^2)=0 .            \tag{20}
\end{split}
$$

Here it is important to combine rows **before** taking $1/s=0$.
From (10) the $s^4$ term in $\mathcal D_7(Q)$ is
$-2E_0\beta(q_3-\alpha q_2)$, while the $s^3$ term in
$\mathcal D_3(Q)$ is $-z(q_3-\alpha q_2)$. For instance the
$s^4$ term in $Q_{-7}$ is
$-cL_1E_0^2+2E_0((P_0)_1-H_5m)+2\alpha z$. Therefore the function
$$
        s^{-3}\left(\mathcal D_7(Q)
                  -s\,\frac{2E_0\beta}{z}\mathcal D_3(Q)\right)     \tag{21}
$$
is regular in $1/s$ wherever $z\ne0$, without assuming (16).
Once (16) holds the ratio is $2/x$. The only possible missing
terms of (20) from $J_1$ are
$2E_0\mathcal D_7(bJ_1)$ and $-(4/x)\mathcal D_3(bV_0J_1)$.
Both vanish. Indeed the linear term of (12) gives
$\pi(LJ_1)=\pi(V_0N_0)$, so comparing degrees six and five gives
$$
  (J_1)_1-(H_5-L_1)(J_1)_4
         =\alpha\big((J_1)_2-(H_6-L_2)(J_1)_4\big).
$$
This is precisely the first vanishing by (8).
For the second use $(V_0J_1)_5=\alpha(V_0J_1)_6$.
Thus (21) gives (20), including the effect of imposing the first
six equations to the next order.

### The large-$x$ limit

On (19) one has
$$
                      \lim_{x\to+\infty} xS
                           = (6c-3\bar E/4)j_* .                  \tag{22}
$$
We give details since taking a leading row without (21) would
give a different equation. The following expansions are on
$c\ne0,\ \lim\sigma\ne0$. Write $H=\bar H+\Delta,\ B=\bar B-3\Delta$
with $\Delta=xX^2/4$. The barred polynomials have bounded coefficients
by the change of $W$ in §2. The formula
$$
          d=-\operatorname{res}\big(Y/(BH(T+gH))\big)/\sigma
$$
uses only the first 17 drops. The unbounded coefficients start
at drop six, so $d=O(x^2)$.

In (20) one can compute the limit with $d=0$. The change from zero
to the actual $d$ in $q$ is $-2dL/H$ through slot $-7$.
Its $\mathcal D_7$ value is $O(x)$ since
$$
       \mathcal D_7(L/H)=-(H_5-2L_1)+\alpha(H_6-2L_2).
$$
It is multiplied by $z=O(x^{-3})$. In $\mathcal D_3(qP_0)$ the
change is zero since $DL/H=1+O(X^{-4})$ and
$\mathcal D_3(V_0L/H)=0$. In $a$ the change through $-3$ is
$-2d\,q|_{d=0}\,L/(L+g)$, killed by $\mathcal D_3$ since
$q_3=\alpha q_2$ and $q|_{d=0}/(L+g)=1+O(X^{-4})$.
In $p$ only the $-8,-9$ slots used here could change. The change
at $-9$ is zero and that at $-8$ cancels in $\mathcal D_7(pV_0)$.
For $b$ the correction to $1/H$ starts at $-12$ with no $-13$
slot, so cancels using $(V_0P_0)_5=\alpha(V_0P_0)_6$.
Only $1/T$ matters in $\ell$.

The contributions to $xS$ divided by $j_*$ are

| Expression in $S$ | Contribution |
|---|---:|
| $\mathcal D_7(2E_0 p V_0)$ | $0$ |
| $\mathcal D_7(2b V_0 P_0)$ | $2c$ |
| $\mathcal D_7(-zq-\ell V_0^3)$ | $0$ |
| $(2E_0/x)\mathcal D_3(a)$ | $-3\bar E/4$ |
| $(2/x)\mathcal D_3(qP_0)$ | $2c$ |
| $-(2/x)\mathcal D_3(pV_0^2)$ | $2c$ |

Indeed $q=Y/(B^2 H^2(L+g)^2)$ at $d=0$ has leading degree four,
so its slots through $-7$ are at most linear in $\Delta$.
In $p=Y/(BH^3(L+g)^3)$ the logarithmic variation in $\Delta$
is $3\Delta(1/B-1/H)=O(X^{-10})$, so the slots through $-9$
are independent of $\Delta$ when the barred data are fixed.
Furthermore
$$
      (p_{-4},p_{-5},p_{-6},p_{-7})=(c,0,-cL_2,-cL_1).
$$
In $a=Y/(BH^2(L+g)^2)$ only the quadratic term in $\Delta$ contributes
to the limit of $a_{-3}/x^2$. The reciprocal factors give $9-6+3=6$.
After removing $6\Delta^2 X^{-4}$, the third drop is
$Y_{41}-5H_5-2L_1=-L_1+O(1/x)$, independently of $H_6$.
Thus $a_{-3}=-3L_1x^2/8+O(x)$ and $a_{-2}=O(x^2)$.
Finally
$$
 \mathcal D_7(V_0^2/H)=-L_1+o(1),\qquad
 \mathcal D_3(q V_0)=q_5-\alpha^2q_3=-L_1x+O(1).
$$
Together with (19) these give every entry of the table.
All functions are rational in $1/x$ and the remaining data.
The cancellations hold identically on the indicated open set,
so after removing the indicated powers the limits extend smoothly
in a neighborhood of each solution with the stated guards.

### Matching through degree 13 even if $I_*=0$

Multiply the two equations in (17) by $x^2$ after (19), and use
(22). At $1/x=0$, after nonzero scalar divisions and reordering,
the equations are
$$
\begin{aligned}
 -K_*\bar E+2y(c+3w)-c(w^2-2y)&=0,\qquad
 K_*=I_*-3(w^2-2y)/8+c^2/3,\\
 2c h_*y+(wc-6y)(-h_*w+\delta)&=0,\\
 \bar E&=8c .
\end{aligned}                                                     \tag{23}
$$
The last equation gives $y=c(4c+w)/6$. Then $wc-6y=-4c^2$,
so the second equation solves for $\delta$, with
$\lim\sigma=h_*y/(2c)$. The first reduces to
$$
                       3w^2+11cw/3-4c^2=8I_* .                   \tag{24}
$$
For any $I_*$ take a sufficiently large nonzero $c$ and solve
for $w$. Both roots are then simple, and neither $w=0$ nor
$w=-4c$ occurs. Indeed the limiting quadratic for $w/c$ has two
simple roots distinct from $0,-4$. This also applies to $I_*=0$.
In particular $y\ne0$, $x^2m\to-4c^2$, and $\lim\sigma\ne0$.
The three equations are nonsingular in $y,\delta,w$.
They therefore give the seven negative rows through $-7$ by
the steps in §10. No sign condition on $I_*$ is needed here.

## 8. Matching degree 11 without constraining degree 12 in the quotient

When $F=[Q]_+$ and $Q_{-1},\ldots,Q_{-7}$ vanish,
the remaining $Y-FG$ has degree at most 12. Its degree-12
coefficient is $Q_{-8}$ and can be supplied by adding $Q_{-8}T$.
Since $T_{11}=G_{19}=0$, the degree-11 condition is $Q_{-9}=0$.
We can therefore skip the eighth negative row.

The function $Q_{-9}/s^4$ extends regularly to $1/s=0$.
Indeed the possible $s^5$ term $2E_0z b_{-9}$ is zero.
The term $(Y/G_0^3)(J+j)^2$ omitted in (10) starts at $-8$
and has zero $-9$ slot by centering and the missing cubic in $J$.
Mixed cubic terms have coefficient series starting at degree at
most $-20$ and numerator of degree at most eight. A term of order
four in $r+e$ has coefficient series starting at $-24$ and numerator
of degree at most eight. Higher orders start still lower.
The $s^4$ coefficient is
$$
 E_0^2 p_{-9}+2E_0 (bP_0)_{-9}+2z(bV_0)_{-9}
                                  -3E_0(\ell V_0^2)_{-9} .          \tag{25}
$$
The required entries are
$$
\begin{aligned}
 p_{-9}&=2c L_2L_1,\\
 (bP_0)_{-9}&=m(2L_2L_1-h)+\beta q_2(H_5+\alpha H_6),\\
 (bV_0)_{-9}&=-(H_5+\alpha H_6),\qquad
 (\ell V_0^2)_{-9}=2\alpha .
\end{aligned}
$$
For the first entry, in $p=Q_0/(T+gH+dT/B)^2$ all terms besides
$1+c/L$ start at $-8$ with missing next slot or at lower degree
than $-9$. For the second, $[D/H]_{-9}=2L_2L_1-h$ by division.
The correction to $1/H$ in $b$ has zero slot at $-13$.

Only after imposing (16), use $cE_0=-2m$, $z=\beta xE_0$ and
$m=-6\alpha/h+\beta w$ to simplify (25) to
$$
                           E_0(6\alpha-2\beta wh).                \tag{26}
$$
Now multiply (26) by $x^4$ on (19). At $1/x=0$ it gives
$\bar E h_*(6y-2cw)=0$. On the nonzero branch of (23) this implies
$$
       \bar E=8c,\qquad y=c(4c+w)/6=cw/3,\qquad
       w=4c,\qquad y=4c^2/3 .
$$
As before the second equation of (23) solves for $\delta$.
Equation (24) becomes $8I_*=(176/3)c^2$. If $I_*>0$ take either
nonzero real root. All four eliminations in $y,w,\delta,c$ are
regular. In particular the last derivative in $c$ is nonzero.

## 9. A prefix giving $I_*>0$ for every target in the theorem

Take $1/x=0$ first in (18). Now $L_1=j_*$, $H_5=2j_*$,
$H_3=h_*+H_6 j_*$ and $h=h_*$ for all $\lambda$. Use (4) to
compute $I_*$ in the gauge $H_4=H_2=H_1=0$. In the rest of this
section $A,C,W,D$ refer to that gauge and these limiting data.
As $\lambda\to+\infty$ we have
$$
         A=\frac{77j_*}{32h_*}\lambda^3+O(\lambda^2),
                     \qquad C=O(\lambda^5).                     \tag{27}
$$
For $A$ take the ninth drop in $Y/T^3$. Each occurrence of
$\lambda$ costs at least two drops. At total order three in
$\lambda$ and drop nine, use the reversed variable $u=1/X$ and
write $t=\lambda u^2$. The relevant parts of the reversed
$H,L,Y$ are respectively
$$
  a+(a+1)j_*u^3,\quad 1+t+j_*u^3,\quad 1+11j_*u^3,
                 \qquad a=1-3t/4 .
$$
Indeed any omitted constant-coefficient term at drop two would
require another drop of one to accompany three powers of $\lambda$,
and there is no such drop. The desired coefficient divided by
$j_*$ is the coefficient of $t^3$ in
$$
   (a(1+t))^{-3}\left(11-\frac{3(a+1)}a-\frac3{1+t}\right)
                 =2-\frac34 t+\frac{77}{32}t^3+O(t^4).
$$
For $C$ use drop 13 in $Y/(HT^2)$. A term of degree six in
$\lambda$ would again need a missing drop of one.

Write $W=F_*-AD$ with $F_*=[Y/T^3-H]_{>0}$. Drops 4, 6 and 7 give
$$
 (F_*)_4=O(\lambda^2),\quad (F_*)_2=O(\lambda^3),\quad
 (F_*)_1=O(\lambda^2).
$$
Therefore
$q_2=(F_*)_4D_2-(F_*)_2=O(\lambda^3)$ and
$q_3=(F_*)_4D_1-(F_*)_1=O(\lambda^2)$.
Since $w=(F_*)_4-A$, (27) gives
$$
          I_*=C+3\eta/(8h_*)-A^2/3=A^2/24+O(\lambda^5)>0
$$
for all sufficiently large $\lambda$. Fix one such finite $\lambda$.
The estimates of §§7–8 then apply to this fixed choice. In particular
the argument for (22) only used $H_5=2L_1+O(1/x)$, and never
needed $H_6=2L_2$.

## 10. From limiting equations to seven actual real products

Here are the applications of the real implicit function theorem
in their order of use.

1. After (16) use (17), (20) and (26) with the scalings
   giving their limits in §§7–8. The equation from (22) has been
   divided by a nonzero constant to write $\bar E=8c$.
   The four derivatives in $y,w,\delta,c$ are invertible by §8.
   Thus for all sufficiently large finite $x$ there is a real
   solution of the limiting $s$ equations. The quantities
   $q_2,q_3,\sigma,h,c,m,E_0,z$ are nonzero there. Restoring the
   four regular eliminations (16) gives an invertible eight-row
   derivative in $\alpha,E_0,z,\beta,y,w,\delta,c$. The nonzero
   powers of $x$ used in the reduced equations only rescale
   the rows for this fixed $x$.
2. Keep $x$ fixed. Use the scaled five rows (14), the scaled sixth
   row (15), the combination (21), and the scaled row $Q_{-9}/s^4$.
   These are regular functions of $1/s$ near zero by the
   cancellations already proved. The same implicit function
   theorem gives real solutions for sufficiently large finite $s$.
   At such $s$ the row operations are invertible, so the original
   Laurent coefficients $Q_{-1},\ldots,Q_{-7},Q_{-9}$ vanish and
   have full derivative after the polynomial equations have been
   solved. The assertions through 13, 14 or 15 alone use the
   corresponding smaller regular systems of §§7, 6 or 5. Only
   the first of those needs the $1/x$ step.
3. Keep both $x$ and $s$ fixed. Replace $F$ by $F+tPU$ and impose
   $F+tPU=[Q]_+$ together with the eight original negative rows.
   At $t=0$ the preceding eliminations give a nonsingular system
   when the variables previously solved are restored. In detail,
   drops $0,1,2,3,5$ of the product are identities by (5), also
   after perturbation since $PU$ has degree at most 20 with
   missing nineteenth slot. In the first thirteen drops, (1)
   first recovers the three independent coefficients of $W$ in
   $B$, and $f,k$ at fixed $g$, with $A=f+g,\ C=k+fg$.
   In doing this keep $H$ as prescribed by the moving data,
   treating the actual entries of $W$ in $B$ as additional
   independent unknowns. The other four coordinates at these
   drops are matched by the three positive slots of $v$ and
   degree four of $u$. The constant of $v$ stays fixed by
   $-e-\zeta$. Quotient degrees 10 and 9 then solve degrees
   two and one of $u$. Degree seven solves $d$ with derivative
   $\sigma$ after those higher eliminations, since none of
   $r,e,J,j$ affects the seventh equation after reduction by
   $H$. Degree eight and the remaining seven lower slots solve
   the constant of $u$, $J$ and $Z$ by §4. Equivalently one
   may first solve degree eight and then compare the seventh
   coefficient, since $H_7=0$. These are 20 equations with
   invertible derivative besides the eight negative rows. With
   $c$ an independent variable in the reduced system, use
   $g=(A-c)/3$ where $A$ is computed from the chosen $Y,H,L$,
   and in (9) use $f-2g,\ k-fg+g^2$ for the two expressions
   involving the independent $f,k$. At $t=0$ this restores
   precisely the reduced equations. It follows that all
   equations are solvable for sufficiently small nonzero
   real $t$.

The two products from §4 are now genuine and $G$ and $F+tPU$
are available in their linear span with $V$. Their product is
the seventh gate. The residual at degree 12 is removed by the
free $T$ readout, leaving degree 11 correct. The five other
readouts in $V$ set $8,4,2,1,0$ successively without changing
any higher slot. This proves the theorem.

## 11. Limitation of this branch and arithmetic checks

For fixed sufficiently large $x$ and at $t=0$, along the solutions
as $s\to+\infty$ the limit of $Q_{-8}/s^5$ is $2E_0z\ne0$.
After correcting row 12 the residual at degree 10 is
$$
             Q_{-10}+(G_{18}-T_{10})Q_{-8} .
$$
Here $G_{18}-T_{10}=H_6$, and $Q_{-10}/s^5$ tends to
$-2E_0zH_6-3E_0^2$ by (10) with the terms retained in §8.
The contributions are from $2b e j$ and $-3\ell e^2 r$.
Thus the corrected residual divided by $s^5$ tends to
$-3E_0^2\ne0$. This excludes matching degree 10 on that
successive limit branch. It gives no exclusion of other branches
or of other relative rates of the parameters.

The exact arithmetic checks in `seven_upper.py` and `seven_limit.py`
test the coefficient identities on rational specializations and
the large-$x$ expansion using formal Laurent coefficients. See
`seven-upper-replay.txt` for the replay. The general identities,
the choices of signs and the applications of the implicit function
theorem are justified above. The result is a classical proof.
