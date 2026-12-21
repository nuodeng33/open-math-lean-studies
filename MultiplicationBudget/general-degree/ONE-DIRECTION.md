# One actual product direction for every real degree-44 target

Use the centered monic slice of [CUBIC-LINE](CUBIC-LINE.md).
Write $V=\langle1,X,X^2,X^4,H,T\rangle$, where $H$ is monic of
degree eight with no seventh or constant term and
$$
 L=X^4+dX^2+eX,\qquad T=HL,\qquad
 U=(H,X^4,X^2,X),\qquad V_0=(T,U,1).
$$
Four actual real products give this prefix. Let $V^2$ denote the
**linear span** of products of pairs of elements of $V$.

**Theorem.** For every centered monic real target $Y$ of degree
44 and every sufficiently negative $d$, there exist real data
$$
\begin{aligned}
 G&=H^2(L+c)+H C+D,\qquad \deg C,\deg D\le6,\\
 A&=(T+u)(T+v),\quad u,v\in\langle U\rangle,\\
 F&=A+bG+F_0,\qquad Y=FG+E,\quad F_0,E\in V.                      \tag{1}
\end{aligned}
$$
They have $h=\mathrm{res}(H/L)\ne0$, so $F,G\in V^2$ by
[PENCIL-44 §1](PENCIL-44.md#1-a-basis-and-its-product-space).
The choices can be made real analytically on a tail in $d$,
uniformly for bounded target data. In particular all coefficients
of $Y$ are matched in (1) and the line $A+\lambda G$ already
has one genuine real product at $\lambda=0$.

For this same branch there are two further real positions of
opposite signs, each of which becomes an actual product modulo $V$
on adding just a multiple of $X^3$. The two required multiples have
opposite signs. However **there is no second exact product direction**
on any of these pencils, even over the complex numbers. This latter
property is certified on the same tail. Thus the one-direction
condition in (1) always holds but, for an individual choice of the
data, need not give a seven-product evaluation. Another choice
could have two directions.

## 1. A regular monomial for the weaker condition

First fix $d=-1/2$. Use $z_0=e$ and $z_{1:7}$ for the entries of
$H$ at $6,5,4,3,2,1$. The next two lists $z_{7:11}$ and
$z_{11:15}$ give $u,v$ in $U$. Use $z_{15}=c$, $z_{16:23}$
and $z_{23:30}$ for $C,D$ in **decreasing** degrees 6 through 0,
$z_{30}=b$ and the two six-entry lists starting at 31 and 37
for $F_0,E$ in $V_0$. These 43 coordinates give a polynomial map
$\Psi$ to the rows 0 through 42 of $Y$. Its top coefficient is
always one and the centered row 43 vanishes identically.

Run `python -B one_direction.py` with python-flint and assertions
enabled. [Script](one_direction.py) and
[replay](one-direction-replay.txt). The printed seed is divided by
$10^{17}$ and eleven point Newton proposals give a dyadic center $z_*$
at 275-bit precision. On the closed box of radius $2^{-100}$ in
maximum norm the script proves, with one fixed real matrix $B$,
$$
 \|I-BD\Psi\|_\infty<1/4,\qquad
 \|B\|_\infty<2^{34},\qquad
 \|B\Psi(z_*)\|_\infty<2^{-180}.
$$
For instance with $A_1=T+u,A_2=T+v$ put $Q=F+bG$.
Differentiating through the prefix gives the multipliers
$$
 \begin{aligned}
 J_T&=G(A_1+A_2+z_{31})+z_{37},\\
 J_H&=G(z_7 A_2+z_{11} A_1+z_{32})+z_{38}
                  +Q(2H(L+c)+C)+L J_T,\\
 J_L&=QH^2+H J_T .
 \end{aligned}
$$
The remaining derivatives follow directly from (1).
The monomial and every centered monic target with coefficient
distance at most $2^{-135}$ from it have regular inverses in this
box by contraction, since
$$
       2^{-180}+2^{34}2^{-135}+2^{-100}/4<2^{-100}.
$$

A separate [forward calculation](one_direction_forward.py)
expands $G$ as $(T+cH+C)H+D$, propagates coefficient derivatives
by integer dyadic arithmetic, and verifies the same contraction
with a $2^{-160}$ correction bound. This also suffices for the
stated target radius. Its [replay](one-direction-forward-replay.txt)
needs only standard-library Python. The two pencil positions and
the exclusion of a second direction use the first calculation.

Now fix an arbitrary centered monic $Y$ and take $s>0$ sufficiently
small. Solve (1) in the box for $s^{44}Y(X/s)$. Undo the dilation
on all ingredients by sending each polynomial of assigned degree $j$
to $s^{-j}P(sX)$. The degrees of $L,H,T,G,A,F$ are respectively
$4,8,12,20,24,24$ and the readout is scaled to preserve (1).
For example $C,D$ have assigned degrees 12 and 20 in the formula
for $G$. The restored $d$ is $-1/(2s^2)$ and the restored $b$ is
$s^{-4}$ times its value in the box. This produces the entire
asserted real tail. The normalized coordinates are analytic even
at $s=0$ because of the regular monomial point.

## 2. The two further positions and their cubic corrections

This section uses the symbols of [PENCIL-44 §3](PENCIL-44.md#3-a-real-quadratic-test-on-the-pencil)
for the six coordinates of a square test. Here the pencil is
$A+\lambda G$ instead of $F+\ell G$, so $\ell=\lambda-b$.
Write
$$
  A+\lambda G=T^2+T L_\lambda + M_\lambda\pmod V,
$$
using $L_\lambda$ in $(H,L,X^2,X)$ and $M_\lambda$ in the span
of $H^2,H X^2,H X,L X^2,L X,X^3$.
The script inverts the full basis matrix at the seventeen pivot
rows of $V^2$ to make this decomposition. For the six coordinates
$(p,a,b_1,c_1,d_1,e_1)$ of $L_\lambda^2-4M_\lambda$ modulo $V$,
put
$$
 \begin{aligned}
   U_0&=H_6-2d,\quad V_1=H_5-2e,\quad
   \Delta=V_1a-U_0b_1,\\
   N&=V_1c_1-U_0d_1,\quad W=b_1c_1-ad_1,\\
   R_1&=pN^2-W\Delta,\qquad
   R_2=(2pe_1-ab_1)\Delta+2hpW .
 \end{aligned}
$$
Both $R_i$ have degree at most five. Their sixth-degree terms
vanish by the square identity for the coefficient of $\lambda$
in $L_\lambda$. They vanish at zero because $A$ is a true product.
Thus $q_i=R_i/\lambda$ are polynomials of degree at most four.

For $\lambda\ne0$ with $q_1(\lambda)=0$, $p>0$, $\Delta\ne0$,
the square reconstruction using the first five coordinates gives
a real $Z\in\langle U\rangle$. Its sixth coordinate in $Z^2$ is
$$
                e'_1=ab_1/(2p)-hpW/\Delta .
$$
Consequently
$$
 A+\lambda G+\rho X^3
    \equiv \left(T+\frac{L_\lambda+Z}2\right)
             \left(T+\frac{L_\lambda-Z}2\right)\pmod V,
 \qquad \rho=\frac{\lambda q_2(\lambda)}{8p\Delta}.              \tag{2}
$$
Indeed the added term changes the sixth square coordinate by
$-4\rho=e'_1-e_1$.

Throughout the box of §1 one has $h\ne0$, $p(0)>0.08$,
$\Delta(0)<-0.009$. There is a simple real root of $q_1$ within
$2^{-19}$ of each of $-0.599313$ and $0.515264$. On both intervals
$p>1/32$ and $|\Delta|>1/128$. At the negative position (2) has
$\rho>2^{-14}$ and at the positive one $\rho<-2^{-14}$.
The checks use endpoint signs and a derivative enclosure on each
interval. In addition the leading coefficients of both quartics
are nonzero, and the Sylvester determinant of $q_1,q_2$ has
absolute value greater than $2^{-150}$. In particular they have
no common root. Any product direction would satisfy both polynomial
identities even without the guards, by substituting its actual
input difference. The missing position at infinity with a zero
coefficient of $T^2$ is addressed below.

Under the inverse dilation the positions scale by $s^{-4}$ and
the corrections by $s^{-21}$. Thus the two signs are retained
but neither error becomes small. Also $\rho/\lambda$ has the same
sign on both positions, so opposite signs of $\rho$ do not amount
to an intermediate value argument on a connected root branch.

## 3. What remains on the one-dimensional fiber

Allow $d$ to vary. The full one-direction source is affine of
dimension 44, and (1) maps dominantly to the 43 target coordinates
by §1. Its geometric generic fiber is one-dimensional. Over the
reals every target has at least the smooth real arc from §1.
At general targets one must consider **all** components of the
fiber, including any not connected to that arc.

For generic seven-product realizations, both degree-24 products
have nonzero $T^2$ coordinate by the sole dominant history.
Choose either one as $A$. Then (1) holds after absorbing free
readouts in $V$, and a second real product on the pencil has
a finite position $\lambda\ne0$. Conversely any such second
product supplies $G$ by subtraction and division by $\lambda$;
the last product and readout give $Y$ exactly. Off the exceptional
sets of PENCIL-44, the test is precisely
$$
         q_1(\lambda)=q_2(\lambda)=0,\qquad
         \lambda\ne0,\quad p(\lambda)>0,\quad \Delta(\lambda)\ne0.
$$
The first and second pencil positions in the coordinate based at
$F$ are $-b,\lambda-b$. Thus in CUBIC-LINE the squared spacing
would be $\kappa=\lambda^2/16$. In (2), as $s$ tends to zero the
formal spacing scales as $s^{-8}$ but these two **corrected**
directions are not solutions of the common-root test. At
$\lambda=0$ a second vanishing after division can correspond to
tangency, and does not give the required second product.

For the certified arc even $G$ itself cannot be a single product
modulo $V$. Such a product would have operand degrees 12 and 8.
In that case for perturbations toward infinity on the pencil the
degree-five coefficients of both $R_i$ must be zero. To see this,
write $G=(T+U')V'\pmod V$ with $U',V'\in\langle U\rangle$ and
$V'$ monic of degree eight. Then $L_\lambda=L_0+\lambda V'$,
$M_\lambda=M_0+\lambda U'V'$ modulo $V$, with products of
$\langle U\rangle$ already in the six-coordinate span modulo $V$.
The coefficients of orders two and one in the square test agree
with the square of $\lambda V'+L_0-2U'$.
Since $R_i$ are homogeneous cubics in the six square coordinates,
the top two coefficients would vanish by the square identities.
This contradicts the certified quartic degrees.

Hence on the constructed arc the only product position is exactly
the prescribed one, even allowing complex inputs. The computation of
a weak solution with one genuine direction never settles the missing
global existence requirement for a second position.
