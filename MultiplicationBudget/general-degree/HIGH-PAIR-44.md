# Constructing both real product positions at degree 44

**Theorem.** For **every** real monic centered degree-44 target
there is a genuine seven-product output with all rows from 44
through 17 correct. The entries at $12,8,4,2,1,0$ are also arbitrary.
Two distinct finite real pencil positions and any nonsquare monic quadratic $p$
positive at both can be prescribed in advance, where the values
of $p$ are the squares of the two input differences in the octic
coordinate. The only uncontrolled rows here are
$$
                         16,15,14,13,11,10,9,7,6,5,3 .
$$
The proof constructs two distinct positions in the pencil, with
real input pairs at both positions. It uses linear equations, real
square roots and a real cubic. In particular, this assertion includes the monomial
and uses no genericity assumption on the specified coefficients.
It is a projection theorem. It gives no conclusion about all
eleven residual entries at once.

**Full-dimensional version.** Through row 18 there is a rational
family with twelve free real parameters, with no loss of generic
true inverses. Six parameters specify the four-product space
and $c$ as in [PENCIL-44](PENCIL-44.md) up to an invertible
affine change of the sixth parameter. Six specify the two real
factorizations and remaining choices. One can even prescribe
*any two distinct finite real positions* in advance if the
other parameters may be chosen accordingly. A prescribed pair
can require square roots for the input differences. Without
prescribing the positions the parametrization is rational.
After the six old readouts this formulation leaves twelve
equations for twelve parameters.

The step to row 17 will first use a special choice of the
parameters. A general row-17 value also permits an open family
of ordinary solutions of the row-17 equation by perturbing
that choice. This construction directly addresses the extra
condition in [ONE-DIRECTION](ONE-DIRECTION.md). That theorem
already matches every coefficient with one true position. Here
we keep both positions true throughout and vary the target
entries below the indicated cut.

## 1. The high target and the eight pencil parameters

Write
$$
 L=X^4+dX^2+eX,\quad
 H=X^8+uX^6+vX^5+b_4X^4+wX^3+b_2X^2+b_1X,\quad T=HL,
 \qquad V=\langle 1,X,X^2,X^4,H,T\rangle .
$$
Use the three top equations of [PENCIL-44](PENCIL-44.md) so that
$Y$ agrees with $H^4L^3$ at drops $2,3,5$.
Set
$$
 U=u-2d,\quad D=v-2e,\quad h=w-ue-vd+2de\ne0,
 \quad \mathcal B=(H^2,HX^2,HX,LX^2,LX,X^3).
$$
The basis of $V^2/V$ consists of $T^2$, the four products of $T$
by $(H,L,X^2,X)$ and $\mathcal B$. We use the same square test
as [MARKED-CURVE](MARKED-CURVE.md). In this basis write
$$
 \begin{aligned}
 G&=TR+[n]_{\mathcal B}+tT+g,\qquad
          R=H+rL+r_2X^2+r_3X,\qquad g\in\langle H,X^4,X^2,X,1\rangle,\\
 F&=[Y/G]_+=T^2+TP+[m]_{\mathcal B}+f+\eta X^7,\qquad f\in V,\\
 P&=aH+bL+p_2X^2+p_3X.
 \end{aligned}                                                       \tag{1}
$$
Only target entries of degree at least 20 are used in (1).
The extra term $\eta X^7$ records the last residual in $F$.
To justify the coordinates, first write $G=H^2(L+c_G)+\cdots$
in the direct basis of PENCIL-44 §1, and
$F=H^2(L^2+c_F L)+\cdots$. Row 40 fixes $c_F+c_G$, and
$c_F-c_G=c$ fixes both. Enforce the three missing rows
$18,17,15$ of $F$ exactly as in PENCIL-44 §2. This fixes the
coefficients on $HX^6,HX^5,HX^3$ in the direct basis of $G$.
Together with $c_G$ these fix $R,n_1$ uniquely, since
$$
         TL=H^2-U TX^2-D TX-hHX^3
                       \pmod{H\langle 1,L,X^2,X\rangle}.
$$
One has $a=c_F$ and $r+n_1=c_G$.

Varying $G$ from a reference point by $\delta G$ of degree at most
12 changes $F$ by
$$
 \delta F=\left[-(Y/G^2)\delta G+(Y/G^3)(\delta G)^2\right]_+ .
$$
Put $c=c_F-c_G$ and $W=L+c$. Then $Y/G^2=W+O(X^{-2})$ and $Y/G^3$ is monic of degree $-16$
with zero next coefficient. The quadratic term has degree at most
eight and zero seventh coefficient. Taking $\delta G$ first on
$T$, then on $HX^2,HX,LX^2,LX,X^3$, gives the following exact
rules.

* Both $m_1$ and $n_1$ are fixed even when $t$ varies. Indeed the
  degree-16 change from $t$ is absorbed by $-t TL$ in the $T P$
  part. No other varying direction reaches 16.
* Fix any $t$. Then $b$ is fixed. For $j=2,3$ use variables
  $x_j=n_j,\ y_j=n_{j+2}$. With constants obtained at
  $x_j=y_j=0$ for both indices,
  $$
                 p_j=p_j^0-x_j,\qquad
                 m_j=m_j^0-cx_j-y_j .                              \tag{2}
  $$
  For instance $WHX^2=TX^2+cHX^2$ and $WLX^2$ contributes
  one $HX^2$ and zero $HX$ after reduction. The analogous formulas
  with $X$ in place of $X^2$ follow from the same identity for $L^2$.
  The errors $(Y/G^2-W)\delta G$ then have degree at most eight.
* The condition $\eta=0$ determines $n_6$ affinely in the four
  variables of (2), with pivot $-1$ since $WX^3$ starts at degree
  seven. Changing $g$ has no effect on these equations. Indeed
  $WH=T+cH$ and the errors from $H$ have degree at most six.
  The other terms of $g$ have no degree-seven contribution.
* With these choices made the three entries $m_4,m_5,m_6$ are
  completely free. Change $g$ by a combination of $X^4,X^2,X$.
  After removing the octic, the change of the ordinary
  coefficients of $F$ in rows $6,5,3$ has matrix
  $$
    -\begin{pmatrix}d-u&1&0\\e-v&0&1\\-w&e&d\end{pmatrix},
  $$
  whose determinant is $h$. To get the actual coordinates on
  $LX^2,LX,X^3$, subtract $e$ times the first row and $d$
  times the second from the third. The determinant is unchanged.
  Terms of degree at most two are old.

Thus the eight independent real pencil coordinates at fixed high
data are $t,x_2,x_3,y_2,y_3,m_4,m_5,m_6$. All have been kept
until the two markings are imposed.

## 2. Removing both square tests

The first square coordinate at position $\ell$ is the fixed monic
quadratic
$$
             p(\ell)=(a+\ell)^2-4(m_1+\ell n_1).
$$
Choose any two distinct positions $\ell_i$ with
$A_i^2=p(\ell_i)>0$ and choose a real square root at each.
For a rational parametrization put $a_0=a-2n_1$,
$\delta=a^2-4m_1-a_0^2$, and use two nonzero free parameters $s_i$:
$$
          A_i=(s_i+\delta/s_i)/2,\qquad
          \ell_i=(s_i-\delta/s_i)/2-a_0 .
$$
Both signs can be allowed since exchanging the factors changes all
entries of a difference by a common sign. Write those differences as
$$
          Z_i=A_i H+B_i L+C_{i2}X^2+C_{i3}X .
$$
The two numbers $B_i$ are free. Put
$b_i=b+\ell_i r,\ d_{ij}=p_j^0+\ell_i r_j-x_j$,
$\gamma_i=2c-a-3\ell_i$, and $\rho_i=B_i/A_i$.
The second and third square coordinates determine the $C_{ij}$ by
$$
 A_i C_{ij}
  =(a+\ell_i)(p_j^0+\ell_i r_j)-2m_j^0+\gamma_i x_j+2y_j.           \tag{3}
$$
The fourth and fifth equations are
$$
      2b_i d_{ij}-U_j b_i^2-4(m_{j+2}+\ell_i y_j)
          =2B_i C_{ij}-U_j B_i^2,\qquad (U_2,U_3)=(U,D).          \tag{4}
$$
For any expression indexed by $i$ let $\Delta$ denote its second
value minus its first, and let $d_\ell=\ell_2-\ell_1$.
On subtracting (4) and using (3), the coefficient of $y_j$ after
moving terms is $4(d_\ell+\Delta\rho)$. Require it nonzero.
This gives
$$
 y_j=y_j^0+\omega x_j,\qquad
      \omega=-\frac{d_\ell r+\Delta(\rho\gamma)}
                       {2(d_\ell+\Delta\rho)} .
$$
The constants $y_j^0$ come from the same linear equation at $x_j=0$.
Then (3) gives $C_{ij}=C^0_{ij}+\sigma_i x_j$ with
$\sigma_i=(\gamma_i+2\omega)/A_i$. Either instance of (4) determines
$m_{j+2}$.

The sixth square equation is
$$
   2d_{i2}d_{i3}-h b_i^2-4(m_6+\ell_i n_6)
                    =2C_{i2} C_{i3}-hB_i^2 .                       \tag{5}
$$
Its difference is **bilinear** in $(x_2,x_3)$ with mixed coefficient
$-2\Delta(\sigma^2)$ when the right side is subtracted from the left.
Indeed the mixed terms from $d_{i2}d_{i3}$ cancel and $n_6$ is
affine by §1. Require $\Delta(\sigma^2)\ne0$. Then choose $x_2$
freely except for one value, solve linearly for $x_3$, and recover
$m_6$ from (5). This uses exactly the six real parameters
$$
                       t,\ s_1,\ s_2,\ B_1,\ B_2,\ x_2 .            \tag{6}
$$
All choices recover real products
$$
       (T+(P+\ell_i R+Z_i)/2)(T+(P+\ell_i R-Z_i)/2)
                             \equiv F+\ell_i G\pmod V .
$$
Their difference recovers $G$ and hence $F$. This is sufficient
for the last three multiplications.

For a general fixed head assume $\delta\ne0$. Then $p$ is not a
square. The two extra nonvanishing requirements in this section
hold on a nonempty real open parameter set for every $t$.
For the proof only, put $B_1=B_2=0$. Then $\omega=-r/2$ and
$\sigma_i^2=(2c-a-r-3\ell_i)^2/p(\ell_i)$, a nonconstant rational
function. In particular two large distinct real positions can
be used. In fact for **each** prescribed pair of distinct positions
with $p>0$ and general $B_i$ the requirements hold unless
$p(\ell_1)=p(\ell_2)$ and $\gamma_1=\gamma_2$ simultaneously,
which is impossible. To see this, varying $\rho_1=\rho_2$ makes
$\omega$ range over the whole line, and
$(\gamma_2+2\omega)^2/p(\ell_2)-(\gamma_1+2\omega)^2/p(\ell_1)$
is a nonzero polynomial. Thus, in this section $\delta\ne0$ is only needed for the
single rational chart with all choices of square-root signs. For a
square $p$ one can still take exterior positions in this section,
but the next shift in §3 then has zero pivot.

## 3. The two remaining old shifts

We now impose rows 19 and 18 independently. Put $J=F/G$.
Choose the unique $Q_0\in H+\langle X^4,X^2,X\rangle$ with
$P_0=[JQ_0]_+\in V$ by the matrix of §1. For arbitrary $s,v_0$ set
$$
        G'=G+sQ_0+v_0,\qquad
        F'=F-sP_0-v_0 W+s^2 .
$$
Both classes modulo $V$ are preserved. The product changes by
$$
 \begin{aligned}
 F'G'-FG={}&s(FQ_0-GP_0)+v_0(F-WG)+s^2(G-P_0Q_0)\\
            &-sv_0(P_0+WQ_0)-v_0^2W+s^3Q_0+s^2v_0 .               \tag{7}
 \end{aligned}
$$
The first summand has degree at most 19. The second and third
have degree at most 18 by centering. The later terms have degree at most 12. Modulo $V$ the only additional contribution is $-s v_0 WQ_0$.
Thus if
$$
                j=\operatorname{res}(JQ_0)\ne0,\qquad
                a_{18}=[X^{18}]\,(F-WG)\ne0,                         \tag{8}
$$
first solve linearly for $s$ at row 19, then for $v_0$ at row 18.
Even the apparent quadratic term in (7) contributes only determined
data in this order.

The pivots in (8) depend only on the high data. Indeed
$J=Y/G^2+O(X^{-21})$ at the relevant orders. To find $Q_0$
one uses only the entries of $J$ at degrees $-2,-3,-5$. The entry at $-4$ may vary with $t$. In fact changes to $G$ in (1) leave the three needed entries unchanged. The factor $-2Y/G^3$ multiplying such a change has degree $-16$ and zero next slot, and the only direction of degree above 10 is centered $T$. For $j$, change $G$ by
$\delta G$ of degree at most 12 from the reference in (1).
Only the term $-2YQ_0\delta G/G^3$ can affect its residue.
For $\delta G$ of degree at most six this vanishes by degree.
For $\delta G=H$ it vanishes by centering. The remaining directions
$T,HX^2,HX$ give zero because $YH^2/G^3$ agrees with 1 through
drops $2,3,5$ and $Q_0/H$ starts with 1 and has no next term or
drop five. More explicitly, the first direction tests drop five
of $(YH^2/G^3)(Q_0/H)L$, the next ones test drops three and two
of $(YH^2/G^3)(Q_0/H)$. These are zero by the top equations.
Here in all three tests one must include the factor $H$ in the
direction, so the products are $YQ_0 H/G^3$ times $L,X^2,X$.

With the other head data fixed, $j$ has slope 1 in $Y_{31}$ and
$a_{18}$ has slope $-1$ in $Y_{38}$. These follow respectively
from $J=Y/G^2+O(X^{-21})$ and the first missing row of $F$ in
PENCIL-44 §2. The changes of $G$ in the first claim are confined
to the free lower directions just treated. Thus the single guard
$h j a_{18}\ne0$ suffices for existence of an open set of the six
free parameters in (6). No sign of these three pivots is prescribed.

After (7) impose the six free readouts in $V$ by triangular
reduction. The residual rows are
$$
                      17,16,15,14,13,11,10,9,7,6,5,3.
$$
The six original choices and (6) remain for these twelve rows.


## 4. Row 17 by a deliberate linear degeneration of (5)

There is a second choice of the input parameters that reaches **all
rows from degree 17 upwards**. In this section we retain the
nonzero denominator $d_\ell+\Delta\rho$ but set
$\Delta(\sigma^2)=0$. Thus the three linear solves in §1 and the
first two in §2 are unchanged. The last equation in §2 becomes
linear instead of bilinear. In exchange, the next target row after
the two old shifts is an odd cubic. This constructs a subfamily
for the projection, without claiming a full solution of the low
rows on this smaller family.

Write
$$
  J=F/G,\qquad A=[X^{-2}]J,\qquad B=[X^{-3}]J,\qquad
  k_4=[X^{-4}]\,(YH^2/G^3).
$$
All three entries are fixed before choosing the eight pencil
parameters. Indeed the entries of $J$ at $-2,-3,-5$ are fixed, as are the
first four drops of $G$. The first pivot $A=a_{18}$ in (8) is
nonzero. We require in addition
$$
    L_j=2J_{-j}-r_j+U_jr\quad(j=2,3),\qquad
              L_2 L_3(AL_3+BL_2)\ne0 .                           \tag{9}
$$
The data satisfying these guards are general. To see this, in
PENCIL-44 the two coefficients of $HX^6,HX^5$ in the direct
description of $G$ are $r_j-U_jr$. They have respective slopes
$1,1$ in $Y_{38},Y_{37}$, each independent of the other target
row. This is because the upper corrections affect the missing
slots 18 and 17 respectively with centered leading terms. Thus
$A,B$ have slopes $-1,-1$ in those rows and the two $L_j$ have
slopes $-3,-3$. The leading mixed coefficient in $AL_3+BL_2$ is 6.

Choose two distinct exterior positions with $A_1,A_2$ real, nonzero and
distinct. By (18) in §6, the pivot $j$ excludes square $p$. Set
$$
   \sigma=-3d_\ell/(A_2-A_1),\qquad
   \omega=(\sigma A_1-\gamma_1)/2,\qquad
   \rho_1=\rho_2=(2\omega+r)/3 .
$$
Then (3) gives $\sigma_1=\sigma_2=\sigma$. The secant of the two
chosen points of the conic $A_i^2=p(\ell_i)$ has freely varying
slope and intercept on an open set. Indeed a line through two
distinct finite points cuts the smooth conic simply at each, so
both intersections vary locally with the line. The slope and intercept are $-3/\sigma$ and
$(2c-a+2\omega)/\sigma$, so the
pair $(\sigma,\omega)$ varies over an open set. We may require
$\sigma^2\ne1$ and avoid any one further prescribed value of
$\omega$ depending only on the fixed high data.

Write $x=x_2,\ y=x_3$. We give the effect of $n_6$ explicitly.
Its slopes in $x,y$ after (4) are
$$
                D\omega-B,\qquad U\omega-A.                         \tag{10}
$$
For instance varying $x$ by one varies $G$ by
$HX^2+\omega LX^2$ plus the unknown change on $X^3$ and old
entries. In $[J\delta G]_+$ subtract $TX^2+(c+\omega)HX^2$.
The seventh entry left is $B+(2e-v)\omega$ plus that unknown
change. For $y$ the same calculation with $HX+\omega LX$ gives
$A+(2d-u)\omega$. Equation (10) follows.

Using (10), the difference of (5) has linear part
$-2(\zeta_3 x+\zeta_2 y)$, with
$$
          \zeta_j=d_\ell\{r_j+2(U_j\omega-J_{-j})\}
                                  +\sigma\Delta(C^0_j) .
$$
The dependence on $t$ in (1) is affine. In fact $db/dt=-1$,
$dp_j^0/dt=0$, $dm_j^0/dt=-J_{-j}$ by the expansion in §1.
Since $\rho_1=\rho_2$, differencing (4) at $x_j=0$ gives
$dy_j^0/dt=(U_jr-r_j)/2$, using (3). Therefore
$$
                  d\zeta_j/dt=\sigma\Delta(1/A_i)L_j .
$$
By (9) one can choose $t$ outside a finite set so that (5) gives
$$
                    y=m x+n,\qquad m\ne0,\quad m\ne B/A .            \tag{11}
$$
Here $m=-\zeta_3/\zeta_2$ is a slope, unrelated to the list in (1).

Now $m_4,m_5$ depend affinely on $x$ by (4), but $m_6$ has quadratic
coefficient $m(1-\sigma^2)/2$ by (5). Before restoring $g$ in (1),
the quadratic change in $F$ comes only from
$[(Y/G^3)(\delta G)^2]_+$ with $\delta G$ linear in $x$ of degree
ten. It has degree at most four and its cubic slot has coefficient
$2m$, since the leading two coefficients of $\delta G/x$ are
$1,m$. Thus the quadratic change still to be made in $m_6$ is
$$
                    -m(3+\sigma^2)/2\ne0.                           \tag{12}
$$
There is no quadratic change to be made in $m_4,m_5$. We included
the quadratic term of the quotient here, which survives at degree
three even though it does not affect row seven.

## 5. The cubic coefficient and the free guard

Choose the solution at $x=0$ as reference $G_*$, including its
two old shifts to match $Y_{19},Y_{18}$. For the other $x$, after
imposing $Y_{19}$ the full degree-20 input can be written
$$
           G(x)=G_*+xP+x^2 Q+v_0(x),                               \tag{13}
$$
where $v_0$ is the remaining scalar shift, $Q$ is in
$\langle H,X^4,X^2,X\rangle$, and the nonold terms of $P$ are
$HX^2+mHX+\omega LX^2+m\omega LX$ and a multiple of $X^3$.
Here $P$ denotes the change in $G$, unrelated to the earlier
mean coordinates. Put $J_*=F_*/G_*$ and $R_*=Y/G_*^3$.

We justify (13) and compute $Q$. Before the row-19 change the
coefficients are at most quadratic by (12) and the constant matrix
in §1. For a perturbation $D'=G(x)-G_*$ of degree at most ten
the first three negative Laurent coefficients of
$$
                      J_*D'-R_*D'^2                                \tag{14}
$$
give the changes in rows $19,18,17$, in that order, with the
third corrected by $[X^{18}]G_*$ times the first. This follows
by expanding $Y/G(x)$, since the cubic term has degree at most
$44-80+30=-6$, and multiplying its discarded tail by $G(x)$.
Using the full prescribed $Y$ in this calculation does not affect
the differences since changes of $G$ have degree at most ten.

One has
$$
 R_*H^2=1+k_4 X^{-4}+O(X^{-6}),\qquad
 P/H=X^2+mX+p_0+\omega X^{-2}+m\omega X^{-3}+O(X^{-4}),
$$
and $Q/H=q+q_4X^{-4}+O(X^{-6})$ with $q=Q_8,\ q_4=(Q-qH)_4$.
These expansions work before or after adding a multiple of $Q_0$
to the changes. In particular
$$
   [X^{-1}]\,(R_*P^2)=2m(k_4+2\omega),\qquad
   [X^{-1}]\,(R_*PQ)=[X^{-1}]\,(R_*Q^2)=0 .
$$
This proves that the row-19 correction is at most quadratic.
Consequently $Q$ is characterized by
$$
 \begin{aligned}
 \operatorname{res}(J_*Q)&=2m(k_4+2\omega),\\
 [J_*Q]_+&\equiv m(3+\sigma^2)X^3/2\pmod V .
 \end{aligned}                                                     \tag{15}
$$
The four equations are invertible by §1 and $j\ne0$. Their matrix
depends only on the fixed high data. For the residue on $H$ this
follows by the same calculation as for $j$ in §3. Thus
$(q,q_4)$ is a fixed invertible two-by-two linear transform of
$$
                 m\big(2(k_4+2\omega),(3+\sigma^2)/2\big).
$$
Indeed the zero sixth and fifth slots of the second equation of
(15) determine $Q_2,Q_1$ uniquely given $q,q_4$ by §1.
In particular $(q,q_4)$ cannot both vanish.

The square term $R_*Q^2$ has no entries at $-2,-3$ either,
and those two entries of $R_*PQ$ are
$$
                       (q_4+q(k_4+\omega))(1,m).
$$
Terms involving $v_0$ in $R_*D'^2$ have degree at most $-6$.
It follows that $v_0(x)$ is of degree at most three, obtained
from the second slot of (14) with constant pivot $A$.
In the third slot, after this adjustment, the cubic coefficient is
$$
                -2(m-B/A)\{q_4+q(k_4+\omega)\}.                      \tag{16}
$$
It is nonzero on an open set of the chosen secants. In fact by
(15) the bracket divided by $m$ is a polynomial in
$\omega,\sigma^2$. Its coefficient of $\sigma^2$ is a nonzero
affine polynomial in $\omega$, because the second column of
the invertible transform in (15) is nonzero. Avoid its possible
one root and then at most one value of $\sigma^2$. This choice
is independent of $t$, which can subsequently be chosen as in (11).

The resulting real cubic in $x$ takes every real value. All previous
denominators and the two input square roots are independent of $x$.
This proves the row-17 assertion. The remaining rows after the last
readout are $16,15,14,13,11,10,9,7,6,5,3$.

## 6. The discriminant in independent coordinates

There are no exceptional high targets in this construction. In fact
at fixed $Y$ and **every** fixed $L$ with $h\ne0$, the entire
quadratic $p$ may be prescribed. In the nonsquare case one can
also prescribe any two distinct positions at which it is positive
and still get through row 17. Here $p$ is monic and real. The
nonsquare requirement refers to its coefficients, not the signs of
its values.

Choose $d,e$ freely and solve for $u,v,w$ by the upper equations in
§1. Thus
$$
 u=(Y_{42}-3d)/4,\quad v=(Y_{41}-3e)/4,\quad
 w=uv+(Y_{39}-Y_{42}Y_{41}+3de)/4 .
$$
The coefficient of $de$ in $h$ is $77/16$, so one can always
arrange $h\ne0$. For the rest of this section hold $L$ fixed.
Use $A=J_{-2}$, $B=J_{-3}$, $C=J_{-5}$ and put
$$
      \psi=X^4+(u-d)X^2+(v-e)X,\qquad \Theta=AX^2+BX .
$$

**Head identities.** Take
$G=H^2(L+c_G)+H(D_6X^6+D_5X^5+D_3X^3+\cdots)$ after solving
the three missing upper rows of $F=[Y/G]_+$. Here the ellipsis
allows changes at $4,2,1,0$. The missing rows of $F/H=J(G/H)$
at $10,9,7$ after removing $HL^2+aHL$ give
$$
          D_6=-A,\qquad D_5=-B,\qquad D_3=-C-uB-vA .
$$
Use $J-W$ times $HL+c_G H$, and $W$ times the three indicated
corrections. Thus $L_2=3A,L_3=3B$ in (9). Comparing to (1) gives
$$
 \begin{gathered}
 r=\{C+(u-d)B+(v-e)A\}/h,\qquad
             R=H+r\psi-\Theta=Q_0,\\
       n_1=c_G-r,\qquad k_4=a-2c_G=2c-a,\qquad a_0=k_4+2r .
 \end{gathered}                                                     \tag{17}
$$
For the first two identities use
$D_6=r_2-Ur,\ D_5=r_3-Dr,\ D_3=-hr-eA-dB$.
Multiplying $R$ by $J$ shows that $[JR]_+$ lies in $V$, proving
the claim about $Q_0$. The two real sign tests are related by
$$
          j=\operatorname{res}(JR)
           =h(m_1-a n_1+n_1^2)=-h\delta/4.                        \tag{18}
$$
This is also the residue in [SEVEN-ENDINGS §2](SEVEN-ENDINGS.md).
Indeed $m_1 h=\operatorname{res}(F/T)$ since among the basis vectors
only $H^2$ contributes and $\eta X^7$ has no effect. Similarly
$\operatorname{res}(G/T)=n_1 h$. In
$JR=F/T-J(G-TR)/T$ only the $n_1H^2$ term in $G-TR$ contributes
to the second residue. Here
$\operatorname{res}(JH/L)=(c+r)h=(a-n_1)h$ by (17).
This proves (18) even before the row-7 constraint on $F$.

**A quadratic pairing.** Set
$$
 Z=(Y/L^3)^{1/4},\qquad \eta_0=\mathrm{res}(Z)/h,\qquad
 \xi=4\,\mathrm{res}(ZL)/h+2\eta_0^2/3 .
$$
Choose the monic Laurent fourth root. Its entries at $6,5,3$ agree
with $H$ by the top three constraints. At fixed $Y,L$, the four
entries $b_4,b_2,b_1,c_G$ can be replaced by **arbitrary**
$r,A,B,a_0$. Their exact effect on the discriminant is
$$
  \boxed{\displaystyle
   -\frac{\delta}{4}=\frac jh
    =\xi+\frac{a_0^2}{3}-\frac{3r^2}{8}+\frac{3AB}{4h}.}           \tag{19}
$$
In particular $\xi$ needs no prior solution of the program.

To verify this take $D_*=-L\Theta-rhX^3$, and use the representative
$G=H^2(L+c_G)+H D_*$. Its three relevant direct entries are precisely
those above. Write $E'=Z/H-1$, $M'=G/(H^2L)-1$, both of degree
at most $-4$ with missing $-5$. The angle brackets in this section
will denote just the entries $8,6,5,3$. Put
$$
      \lambda=(a+c_G)/4,\qquad P'=HL E',\qquad Q'=HL M'=c_G H+D_* .
$$
Since $J$ agrees through the needed rows with
$L(1+E')^4/(1+M')^2$, we have
$4P'=H(J-L)+2Q'+O(X^4)$, where the error misses degree three
since the quadratic terms have degree at most four with that gap.
In these four entries $H(J-L)$
agrees with $cH-D_*$. Therefore
$$
                \langle P'\rangle=\langle\lambda H+D_*/4\rangle .
$$
Taking the residue after division by $L$ gives
$\eta_0=\lambda-r/4$. The first three entries give
$$
 \begin{aligned}
 b_4&=Z_4-\lambda,\quad b_2=Z_2+(d-u)\lambda+A/4,\quad
 b_1=Z_1+(e-v)\lambda+B/4,\\
 c_G&=(4\lambda+2r-a_0)/3,\qquad a=4\lambda-c_G .
 \end{aligned}                                                     \tag{20}
$$
These relations invert the change of four parameters: the original
parameters determine the four new ones everywhere on $h\ne0$,
and conversely the affine expressions (20) recover the original
four. In particular the affine map back is surjective in equal
dimensions, hence invertible.

For series of degree at most 8 missing slot 7 use
$$
                      b_*(U_1,U_2)=\mathrm{res}(U_1U_2/T).
$$
The pairing sees just the four indicated entries: the numerator
needs degree at least 11, and a degree-four entry could only pair
with degree seven, or with degree eight at a missing drop one.
We have
$$
 b_*(H,H)=h,\qquad b_*(H,D_*)=-rh,\qquad b_*(D_*,D_*)=2AB.
$$
Expand $Y/(GT)=HL(1+E')^4/(1+M')$. Cubic terms start in degree
zero and miss degree $-1$. The linear terms contribute
$4\mathrm{res}(ZL)$. The quadratic contribution is
$$
 \begin{aligned}
 6b_*(P',P')-4b_*(P',Q')+b_*(Q',Q')
   &=h\big(6\lambda^2-4\lambda c_G+c_G^2+r(\lambda-c_G)\big)
      +3AB/4 .
 \end{aligned}
$$
The full residue is $hm_1$ since $F=[Y/G]_+$. Use (18), (20)
and $n_1=c_G-r$ to obtain (19). In particular at fixed
$b_4,c_G$ varying $(b_2,b_1)$ by $(s,t')$ varies $(A,B)$ by
$(4s,4t')$. The quadratic part in $s,t'$ of either $j$ or $hm_1$
is $12st'$.

**Prescribed conic and positions.** Fix $p=(\ell+a_0)^2+\delta$
with $\delta\ne0$ and any two distinct positions with positive
values. Use opposite signs for $A_1,A_2$ to guarantee that they
are distinct. Thus $\sigma$ in §4 is finite and nonzero.
Put $D_\sigma=(3+\sigma^2)/2$ and
$z_*=\sigma A_1+3\ell_1=k_4+2\omega$. Both are fixed independently
of $r$. To see precisely which choices to exclude, (15) gives
$$
 Q=qR-(mD_\sigma/h)\psi,\qquad
 j q=m(2z_*+rD_\sigma).
$$
Here $[J\psi]_+\equiv-hX^3\bmod V$ and
$\operatorname{res}(J\psi)=hr$. Hence
$$
 \frac{q_4+q(k_4+\omega)}m
           =\frac{(2z_*+rD_\sigma)(a_0+z_*)}{2j}
                       -\frac{D_\sigma}h .
$$
If $a_0+z_*=0$ this never vanishes. Otherwise avoid just one $r$.
This uses no restriction $\sigma^2\ne1$: even then the correction
(12) is nonzero. Choose $r$ also to make the prescribed $AB$
from (19) nonzero, possible because the coefficient of $r^2$
does not vanish. Take any $A\ne0$, solve for $B$, and use (20).
This gives (8), (9). Now choose $t$ as in (11) and solve the
real cubic. Thus the two marks can be fixed even at row 17.
Equivalently, any two distinct positions and any two prescribed
positive squared $H$-coordinates of the input differences work
if the unique monic quadratic interpolating the two values is
not a square. For existence without prescribing them one may
simply take $p=\ell^2+1$.

## 7. Coverage of the general incidence and exact checks

Every general seven-product inverse gives a point of the family
through row 18. Use both actual marked positions as in
[PENCIL-44](PENCIL-44.md), recording the differences of the two
inputs at each. The first coordinates of those differences give
$A_i$, and $s_i=A_i+\ell_i+a_0$ inverts the conic parametrization
on $\delta\ne0$. The remaining free coordinates in (6) are
read directly. Equations (3)–(5) then invert in order, including
the linear solve for $x_3$. The two remaining old shifts are
forced by (8). Each excluded denominator is nonzero somewhere
on the actual ordered source by the construction of §§1–3,6.
For example one can choose the two positions on the conic, make
both differences of §2 nonzero, and avoid the single forbidden
$x_2$. The normalized ordered source in
[POLAR-LIFT §1](POLAR-LIFT.md#1-ordered-charts) is irreducible of
dimension 43. Consequently every excluded proper source locus has
a nondominant image. The argument is independent of an assumed
answer to the full real problem.

In the special construction of §§4–5 the row-17 output is a real
cubic with nonzero leading term. For a real right side other than
a possible triple critical value, at least one of its real roots
is simple. The line solve (11) and this root together have an
invertible two-variable derivative. Small perturbations of the
other parameters, including off the locus $\Delta(\sigma^2)=0$,
therefore admit real solutions to both equations. This gives
eleven free parameters locally on the general projection.

Run `python -B high_pair_44.py` with SymPy. The
[exact checks](high_pair_44.py) construct actual products using
rational coefficients on a monomial and on a dense-coefficient
target, verify the two true markings separately and reconstruct
the original final product. They compare the fourth-root law for both signs of the minimum,
the exceptional square case and the mixed terms in §6, the linear and bilinear cases of (5), both conditions in
(15) and the actual residual at 17 against (16) with the opposite
sign for target minus output. See the [replay](high-pair-44-replay.txt).
This is a classical proof with supplementary exact checks.
