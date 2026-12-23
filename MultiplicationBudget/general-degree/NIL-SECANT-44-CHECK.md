# Direct check of the seven-product fold and its exclusion region

Use the variables of [NIL-SECANT-44](NIL-SECANT-44.md).
A position means a point of the projective parameter line of that
chart. The two positions are required to be distinct. The two
leading arm coefficients *within* a finite product may coincide.
Those are different conditions.

**Strengthening.** At a general contact in that note, there are
neighborhoods of the limiting target and its pure quintic shape
in which **all** real solutions in this chart satisfy the stated
local description. No regularity hypothesis on a candidate solution
is needed for exclusion. In particular no solution with $k=0$
survives. On the side $\sigma^2-4\pi>0$ the solutions in the
neighborhood are regular. Requiring two finite positions adds
$\pi\ne0$. There is no exclusion of other pure shapes outside
the chosen neighborhood.

## 1. A polynomial map on 39 variables

Retain the eleven actual shared entries
$(k,h,j,n,i,v_{\rm low},g,\ell,a,r,s)$ of
[QUARTIC-DIRECTIONS-44](QUARTIC-DIRECTIONS-44.md).
Here $h,j,i,v_{\rm low}$ are in the actual $U,U^2$ basis.
Use the reciprocal coordinate $v$ as the position. Give each of
the following thirteen entries the affine interpolation $l_i+vr_i$
with independent coefficients:
$$
   x,\ y,\ d,\ K_1,E_1,K_2,E_2,\quad
   \phi_3,\phi_2,\phi_1,\phi_0,\phi_U,\phi_{U^2}.
$$
In this section $d$ is the coefficient of $t$ in $C$ and the
two low pairs are again in the actual $U,U^2$ basis. Form
$$
 \begin{aligned}
   N&=H+yt+K_1U+K_2U^2,\\
   C&=2T+dt+E_1U+E_2U^2,\\
   V(v)&=xN^2+NC/2+v C^2/4+
           \phi_3T+\phi_2H+\phi_1t+\phi_0+\phi_U U+\phi_{U^2}U^2 .
 \end{aligned}
$$
This is a polynomial of degree at most three in v. Let $P_i$
be its coefficients. Add two variables $\sigma,\pi$. Reduction
by $v^2=\sigma v-\pi$ gives
$$
 \mathsf G=P_0-\pi P_2-\sigma\pi P_3,\qquad
 \mathsf F=P_1+\sigma P_2+(\sigma^2-\pi)P_3-a\mathsf G .
$$
Use slots $3,\ldots,42$ except 4 of
$\mathsf F\mathsf G+rT+sH$. This is a square polynomial map.

At two distinct real roots, affine interpolation of the thirteen
entries is invertible and the determinant of the change from the
two positions to $\sigma,\pi$ is nonzero. Thus the derivative of
this map tests the derivative of the ordinary marked construction
at distinct positions. At a repeated root the map is an analytic
extension. The extension itself does not count as a pair of real
products at equal positions.

## 2. An independent rank calculation

[The direct verifier](nil_secant44_direct.py) works at the same
specialization as the main note. Use the actual $k=n=1$ and
$\ell=1$. After the two lower solves it constructs the thirteen
values $l$ at $v=0$ as follows. At a chosen $Y$, put
$x=a-Y,\ y=Y$. For a trial d, the four pure terms in degrees
3 through 0 give the four pure readouts. Use the $U$ rows in
degrees three and two for $K_1,E_1$, then the $U^2$ rows there
for $K_2,E_2$. The pivots are 1 and $1/2$ in each pair. The low
readouts give the remaining constants. The second residual minus
the first in degree one has slope $-M$ in d and determines d.
The first residual gives the three modular roots of the main note.

Let $J_l$ be the derivative in l of the pure rows through degree
four and of the two low layers through degree three of $V(0)$.
The slopes $r_i$ are obtained by solving this 13 by 13 system
against the desired first-order rows of $\mathsf F+a\mathsf G$
minus the explicit partial derivative of V with respect to v.
The resulting point in the 39 variables has $\sigma=\pi=0$.
The verifier checks both factors through their second layers and
the complete product in the prescribed lower rows.

Each separate variable in the 39 outputs has degree at most four.
Indeed the prefix has separate degree at most one, each of
$P_0,\ldots,P_3$ has separate degree at most two, and the two
remainder coefficients have degree at most two in $\sigma$ and at
most one in $\pi$. Thus the four values at offsets $-2,-1,1,2$
with coefficients $(1,-8,8,-1)/12$ give the exact first derivative.
The computation uses no higher jets. It encodes $t^iU^j$ by
exponent $i+32j$, with all t degrees at most eleven, and truncates
at exponent 128. This implements $U^4=0$.

The last column below uses the standard resultant with descending
coefficient convention. Reversing the six columns and reversing
the order of each three-row block changes its sign, giving the
ascending-coefficient Sylvester determinant of the original note.

| root modulo 127 | $\det J_l$ | determinant on the 39 variables | finite resultant |
|---:|---:|---:|---:|
| 31 | 5 | 30 | 14 |
| 51 | 116 | 25 | 10 |
| 99 | 12 | 22 | 44 |

For the last check the verifier expands both finite polynomials
in $u,y-(a-A)$ by polynomial multiplication before extracting
their coefficients. In every case both have degree three after
elimination. See the [direct replay](nil-secant44-direct.txt).

All pivots and determinants are rational functions on the
simple-root cover. The specialization has no zero denominator at
any of the three roots. Since the determinants are nonzero at every
one of them, their norms are nonzero. This proves generic
nonvanishing on every branch. Here one can first work with
$k,n$ as independent shared variables. On $k\ne0$ the projection
$(k,n)\mapsto (k^3,kn)$ is finite, so the image of the algebraic
exceptional set is still contained in a proper algebraic set.

This proves the reduced nine-variable rank as well. The section
with matching lower layers maps the nine variables of the main
note into these 39 coordinates. It has a smooth left inverse given
by extracting the four pure shape entries, $k^3,kn,\ell$ and
$\sigma,\pi$. Its derivative is injective. The 39-row derivative
preserves this rank, while the only varying output rows along
the section are $w_0,\ldots,w_8$.

## 3. Two finite arms with the same leading coefficient

Assume $k\ne0$ and switch to the $z_1,z_2$ basis of NIL-SECANT-44.
Write the arms as
$$
       T+p_iH+b_i t+\gamma_i z_1+\delta_i z_2,\qquad i=1,2.
$$
Let $u=p_1+p_2,\ P=p_1p_2$ and $B=b_1+b_2$. If $p_1=p_2=p$
then $D_u=0$ and the formal expression for $J$ gives $pB$,
which is the correct mixed pure entry. The formal expression for
$K$ gives $B^2/4$ and may differ from $b_1b_2$. In particular
one must not use the formal $\phi_2$ to infer that the actual
low equations have a finite solution in y.

Instead, the two rows in degrees three and two of each lower layer
give directly
$$
 c_0=\gamma_1+\gamma_2,\quad c_1=p c_0,\qquad
 d_0=\delta_1+\delta_2,\quad d_1=p d_0.
$$
These four formulas do not involve $\phi_2$. For example before
setting the two p entries equal the second entry of each pair is
$p_2\gamma_1+p_1\gamma_2$ or $p_2\delta_1+p_1\delta_2$.
The cubic row in degree two is also the same polynomial in $P$,
with coefficient $1+77\lambda/9$ after inserting $B$ from
the pure row. Hence the recovered line for P still applies.

At $D_u=0$ all formal $c_i,d_i$ are independent of y. Both
$uc_0-2c_1$ and $ud_0-2d_1$ vanish. It follows that
$f_1=f_2=q_1=0$, and the cleared residual $R_0+R_1d_y$ in §4
of NIL-SECANT-44 is identically zero. This proves directly that
$p(u)=n(u)=0$ at a coincident pair of leading coefficients, even
if $b_1\ne b_2$.

[The symbolic verifier](nil_secant44_symbols.py) also checks the
general degree bounds before specialization. It takes the nine
prescribed entries in the finite-position test to be independent
affine functions in u. In order $f_0,f_1,f_2,q_0,q_1,R_0,R_1$
the degrees are at most $1,2,2,1,2,3,4$. This justifies the
reversal with degree five used in the exclusion argument.

## 4. Excluding $k=0$ even without a rank hypothesis

Suppose $k=0$. The leading first-layer equation gives $h=0$ in
the actual basis. The unnormalized eleven-row first-layer system
then has zero right side, so the full first layer of each factor
and the linear layer of T vanish. The other leading rows give
$i=-n/3,\ g=1$, and $[U^3]T=t+\ell$.

For a finite product the two pure arms are
$t^3+p_i t^2+b_i t$. Their first-layer parts are constants.
Their second-layer parts have degree at most two, and their cubic
parts are $t+\ell+p_i$. Consequently the first times second
terms in the cubic layer do not affect degrees four and three.
The coefficients in those degrees are exactly
$$
                         2,\qquad 2\ell+2u .
$$
This holds at repeated leading arm coefficients. For the reciprocal
zero they are $0,2$ by direct multiplication. In particular the
two degree-three equations of the upper system remain valid with
$\alpha=\lambda=0$. The final cubic output satisfies
$$
              W=F G_3+F_3G+r(t+\ell)+s .
$$
All twelve upper equations therefore hold with **both**
$\alpha$ and $\lambda$ zero. The auxiliary normalized lower
polynomials can be computed solely from the shape and are
multiplied by zero in these equations. There is no division by
the actual k.

At the contact the upper system is invertible and recovers
$\alpha_*\ne0$. Throughout a small neighborhood of target and
shape it remains invertible with recovered $\alpha\ne0$.
This contradicts the preceding necessary condition and removes
the entire $k=0$ case there.

## 5. Local quantifiers and a real example

At contact the two finite tests have no common finite zero.
On any fixed compact interval of u their sum of squares consequently
has a positive minimum. Continuity through the lower and upper solves
excludes that interval uniformly in a neighborhood of target and
shape. Taking the interval sufficiently large puts both possible
positions in the reciprocal neighborhood. The recovered affine
line gives $x=A+Cv$, hence bounded x, so $D=1-4vx>0$ there.
In particular the finite equal-arm exception in §3 cannot survive.

The second lower compatibility equation is affine in z with
nonzero limiting slope M. It forces z close to its contact value.
The simple lower inverse now places the two positions on the same
analytic branch. Each of their thirteen entries is an analytic
function of v and the common variables. For distinct $v_1,v_2$
the interpolation slope of each is its divided difference. This
tends to its derivative at zero as both positions tend to zero.
The intercept tends to its value there. These estimates also hold
when one position is already the reciprocal zero. Thus the entire
39-coordinate point enters the neighborhood of the direct inverse
in §2, even if the original finite coefficients diverge.

The local inverse fixes the unordered pair by $\sigma,\pi$.
Two distinct real positions exist precisely when
$\sigma^2-4\pi>0$. In the ordered coordinates the transverse
output is $(v_1-v_2)^2$, which is a fold. The product pair is
required to be distinct. The boundary describes only the continuation. The argument yields neighborhoods
of both the target and its pure shape. Dropping the shape restriction
is not justified by this argument.

For an explicit real contact take
$$
 G=t^5-2t^4+2t^3+t-1,\qquad \alpha=\lambda=\ell=1 .
$$
Over the rationals the first-layer determinant is $-7336$. The
cubic of the main note, after removal of a nonzero factor, is
$$
 680721670359Y^3+1359830515616Y^2+
 5253507176144Y+10819851230864 .
$$
It has negative discriminant and its unique real root belongs to
$(-53/26,-55/27)$. The modular norm checks above apply at this
very specialization. Thus the conclusion gives a real contact
without any additional generic choice.


## 6. Every individual cubic coefficient crosses the fold

At contact let $\beta_i=\partial\pi/\partial w_i$ for $0\le i\le8$.
These derivatives are entries of the last row of the inverse
39 by 39 matrix, at columns with slot indices $4i+3$. The direct
verifier checks all nine entries for each of the three modular
roots. All 27 are nonzero. It also checks all nine lower entries
of $W_*$ at all three roots. By the same norm argument, at a
general contact all nine coefficients are nonzero and **each**
coordinate direction is transverse.

Fix all entries except $w_i$ and put $W=W_*+\epsilon t^i$.
The inverse gives
$\pi=\beta_i\epsilon+O(\epsilon^2)$ and $\sigma=O(\epsilon)$.
If $\beta_i\epsilon<0$, both positions are finite, and up to
interchange the two original positions satisfy
$$
                   u_{1,2}=\pm\frac1{\sqrt{-\beta_i\epsilon}}+O(1).
$$
Indeed $\pi<0$ and the two reciprocal roots are
$\pm\sqrt{-\beta_i\epsilon}+O(|\epsilon|)$. There is a regular
real solution for sufficiently small increments with that sign.
If $\beta_i\epsilon>0$, the discriminant is negative and there
is no solution with shape in the specified neighborhood.

At the explicit real contact in §5, the signs in increasing
order of index are

| index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| $w_i$ | + | − | − | − | + | − | − | − | + |
| $\beta_i$ | − | − | − | + | − | − | − | + | + |
| increment giving two real finite positions | + | + | + | − | + | + | + | − | − |

[The real check](nil_secant44_signs.py) first isolates Y by 600
rational bisections, then uses 640-bit real balls. It constructs
the lower layers over the rationals. For the thirteen slopes and
the full derivative it checks each inverse separately. For a matrix
$A$ of balls and a proposed point inverse $B$ it verifies
$$
           \|B\|_\infty<2^{90},\qquad
           \|I-BA\|_\infty<2^{-b-92}
$$
in maximum absolute row sum, with $b=400,140$ respectively.
The geometric series bounds every entry of the exact inverse
within $2^{-b}$ of B. The verifier uses these enlarged intervals
in subsequent operations. For the larger derivative it also
constructs the four polynomial coefficients in v by interpolation
at $0,1,-1,2$ directly from the product, independently of the
explicit expansion in the modular calculation. The signs in
the table are strict interval comparisons.

Run the following with python-flint, SymPy and assertions enabled.

~~~text
python -B nil_secant44_direct.py
python -B nil_secant44_symbols.py
python -B nil_secant44_signs.py
~~~

See the [modular](nil-secant44-direct.txt),
[symbolic](nil-secant44-symbols.txt) and
[real](nil-secant44-signs.txt) replays.

## 7. The boundary in the ordinary polynomial problem

Here the neighborhood restriction is stronger. Use a neighborhood
of the **entire 39-coordinate interpolation point** of §1. The
shape-only exclusion of §5 was proved in the nilpotent algebra
and is not used after perturbing the multiplication table.

Fix the explicit real contact $W_*$ of §5. Put
$$
 t=X^4+aX^2+bX+c,\qquad U=\tau X,\qquad
       U^4=A U^2+B U+C+\mu t ,
$$
where $A=-a\tau^2,\ B=-b\tau^3,\ C=-c\tau^4,\ \mu=\tau^4$.
The four table entries are independent parameters for the local
analytic argument. The map of §1 remains polynomial. Above slot 20
the sole contribution to the individual mark is from $vT^2$.
The top terms of the two remainder coefficients are therefore
$t^5,t^6$, respectively, and the automatic two output slots persist.
The implicit inverse in the 39 variables still exists. On the
distinct real side the extractions in §1, the guard and the
ordinary prefix construction in QUARTIC-DIRECTIONS-44 give actual
seven-product programs. For $\tau\ne0$ the slot basis is invertible
by distinct leading degrees.

Consider
$$
        t^{11}+\tau^3 X^3\big(W_*(t)+h t^i\big),\qquad 0\le i\le8 .
$$
The boundary in these two variables is a real analytic curve
$h=h_i(\tau)=O(\tau^2)$, since the derivative of
$\sigma^2-4\pi$ with respect to h at the origin is $-4\beta_i$.
For $a=b=0$ the bound improves to $O(\tau^4)$.
On the side $\beta_i(h-h_i(\tau))<0$ there are two distinct
real positions, including a possible reciprocal zero. On the
other side there is no representation in this neighborhood.
These assertions hold at sufficiently small nonzero $\tau$.

In fact the sign at $h=0$ can be resolved for every real quartic
in this normalization. Let $\gamma_A,\gamma_B,\gamma_C,\gamma_\mu$
be the derivatives of the inverse coordinate $\pi$ in the four
table parameters at fixed target. Their signs at this example are
$+,-,-,+$. Put
$$
     c_*=\gamma_\mu/\gamma_C,\qquad -2.00803<c_*<-2.00802 .
$$
For all sufficiently small nonzero $\tau$, the following table
gives the exact side in these interpolation coordinates at $h=0$.

| first applicable condition | two distinct finite real positions | no local real pair |
|---|---|---|
| $a\ne0$ | $a>0$ | $a<0$ |
| $a=0,\ b\ne0$ | $b\tau<0$ | $b\tau>0$ |
| $a=b=0$ | $c<c_*$ | $c\ge c_*$ |

To check the signs, let P be the output polynomial of §1 **before**
reduction in U, evaluated at the contact variables. In slot $t^i U^j$
the derivative in a table parameter multiplying $t^l U^r$ is the
coefficient $[t^{i-l}U^{j+4-r}]P$ if $i\ge l,\ j\ge r$, and zero
otherwise. A second substitution carries at least two small factors.
The inverse derivative is minus the inverse 39-row matrix times this
column. The [real check](nil_secant44_signs.py) verifies the signs
by ball arithmetic. For the first two cases the leading terms of
$\pi$ are $-a\gamma_A\tau^2$ and $-b\gamma_B\tau^3$ respectively.
In the third case the first term is
$(\gamma_\mu-c\gamma_C)\tau^4$. When any of these is nonzero,
$\sigma^2$ is smaller in order and the table follows.

For the equality case $c=c_*$ put $q=\tau^4$, so $U^4=q(t-c_*)$.
Let $L_j$ extract the 39 rows after taking the coefficient of
$q^j$ in the reduction of a raw polynomial. Specifically it replaces
each $U^{4j+r}$, $0\le r<4$, by $(t-c_*)^j U^r$ and ignores
all other U powers. Write the inverse vector as
$z_0+qz_1+q^2z_2+O(q^3)$ and denote the derivative matrix by J.
Compute
$$
 z_1=-J^{-1}L_1P,\qquad
 P(z_0+u z_1)=P+uP_1+u^2P_2+\cdots,\qquad
 z_2=-J^{-1}(L_0P_2+L_1P_1+L_2P).
$$
The raw polynomial in u has degree at most 13. Each mark
coefficient has degree at most four, its remainder coefficients
at most six, and the last factors at most seven and six. The
check therefore uses rational interpolation at the fifteen
multiples of $2^{-50}$ from $-7$ through 7, with ball inputs.
The linear coefficient $\pi_1$ vanishes by definition of $c_*$.
The verified second coefficient of the discriminant satisfies
$$
           -3\cdot10^{17}<\sigma_1^2-4\pi_2<-2\cdot10^{17}.
$$
This gives the last entry of the table. The signs and enclosures
are in the [replay](nil-secant44-signs.txt). None of the
nonexistence statements in this section concerns other program
neighborhoods.
