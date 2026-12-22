# A free fourteen over a seven, with three different realizing histories

Use the real degree-56 model of [EIGHT-FLAGS](EIGHT-FLAGS.md).
All limits below use actual subspaces of polynomials of bounded degree.
No coefficient above the target degree is discarded.

Choose any real $t,u,a,b$ and any seven real entries of $T$ as follows.
$$
 \begin{aligned}
 Q&=X^4+tX^3,\qquad L=X^5+uX^3,\qquad H=X^7+aX^6+bX^3,\\
 T&=X^{14}+fX^{12}+gX^{11}+kX^{10}+iX^9+jX^8+lX^6+nX^3,\\
 V_3&=\langle \Pi_2,Q,L\rangle,\qquad V_4=V_3+\mathbb R H,
 \qquad V_5=V_4+\mathbb R T.
 \end{aligned}                                                       \tag{1}
$$
Here $\Pi_2$ includes the constant. The chosen $T$ represents an arbitrary
monic centered fourteen modulo $V_4$.

**The bridge.** Every $V_5$ in (1) is in the real closure of the
first-five spaces of histories **49**, **48** and **56**, separately.
The same holds for the nested first-five flags, with the quartic and
earlier spaces as displayed. For $a\ne0$ the conclusions hold despite
both of the following facts.

* No product of two elements of $V_4$ can adjoin $T$ to this $V_4$.
* Even allowing all changes of earlier spaces, **55** cannot approach
  this $V_5$ by its first five products.

Any fixed later products and readouts on a convergent effective basis
pass to the limit. In particular use two products of monic fourteens
in $V_5$, then a product of two monic 28s in the resulting space, and
an arbitrary final readout from the earlier space. Every resulting
monic centered target belongs to the three eight-product closures.
For generic choices giving pivots 28 and 21 before the last product,
the entire seven-product space is also a simultaneous limit. Such a
space cannot be approached by seven-product spaces of 55 for $a\ne0$.

**Size and low planes.** The common chart in §5 has 49 controls before
its free readouts in degrees $5,4,2,1,0$. Its map to the 49 entries
$h=(N_6,\ldots,N_{54})$ has full generic rank. At general $h$ each
real center in that chart gives an entire plane in $(A,D,B)=(N_4,N_5,N_3)$.
All but at most two points of the plane are interior in the joint
closure of 48 and 49. More precisely, at every other point at least
one of those histories gives regular exact realizations on both sides
of the plane nearby. The two-point upper bound comes from a quadratic.
Both discriminant signs occur on open sets of centers. A negative
discriminant gives a whole band about the plane, uniform over all
$A,D$ in the joint closure of 48, 49 and 56.

No existence of a real center over **every** general high block is
assumed or proved. Positive discriminant concerns first derivatives
only and does not imply an actual gap.

## 1. A two-sided construction by 49 alone, without exceptions

After the quadratic and quartic the three products are $4+2,6+2,8+6$,
where $i+j$ specifies the two degrees. For large real $|s|$ use
$$
 C=sL+X^6,\qquad P_*=-sH+X^8.
$$
The corresponding effective elements are $L_s=L+X^6/s$ and
$H_s=H-X^8/s$. Both signs of $s$ work.

For the third product take $\mu=s-t,\ p=su+\mu t^2$. Then
$$
 C=(Q+pX)(X^2+\mu X)-\mu tQ-p\mu X^2.
$$
For the fourth take
$$
 (C+\alpha Q+\gamma X)(X^2-2sX)+\rho C .
$$
The eighth and seventh coefficients are $1,-s$ as required.
Rows six and five give
$$
 \alpha+\rho=2s^2-as,\qquad (t-2s)\alpha+s\rho=-su .
$$
The determinant is $3s-t$. Reduce row four by $Q$. The cubic
coefficient then has derivative one in $\gamma$, so we obtain the
desired $P_*$ by old corrections. In particular $a,b$ are unrestricted.
The cancellation of row thirteen in the next product will use precisely
the opposite seventh and fifth coefficients of $P_*,C$.

Put $\epsilon=1/s$, use $x=X/s$, and write
$$
 \begin{aligned}
 w&=x^6+x^5+\lambda x^4+(\epsilon t\lambda+\epsilon^2 u)x^3
                         +m x^2+v x+c,\\
 \tau&=s^{-14}T(sx),\quad P=[\tau/w]_{>0},\quad R=\tau-Pw .
 \end{aligned}                                                       \tag{2}
$$
The bracket retains the strictly positive powers in the Laurent
expansion at infinity. In particular $\deg R\le6$ and $P_8=1,P_7=-1$.
Then $s^6w(X/s)$ is $C$ plus an element of $\langle Q,\Pi_2\rangle$.
The two conditions on $P$ and two on $R$ are
$$
 \begin{aligned}
 P_6-P_5&=-\epsilon a,& P_3-\epsilon t P_4-\epsilon^2 u P_5&=-\epsilon^4 b,\\
 R_5-R_6&=0,& R_3-\epsilon t R_4-\epsilon^2 u R_5&=0 .
 \end{aligned}                                                       \tag{3}
$$
Indeed $s^{-8}P_*(sx)=x^8-x^7-\epsilon a x^6-\epsilon^4 b x^3$.
Subtracting it from $P$ leaves a multiple of $x^6+x^5+\epsilon^2 u x^3$
plus a multiple of $x^4+\epsilon t x^3$ and a quadratic exactly under
the first pair of conditions. The second pair says the same for $R$
without subtraction. Thus $s^8P(X/s)$ is available after four products
and one multiplication by $s^6w(X/s)$ adjoins $T$.

All four equations are polynomial at zero. The first left side there
is $2-3\lambda$. At $\lambda=2/3$ the second is $2m+1/3-v$.
After these two solves the lower left and right sides, with zeros
moved to the left, are
$$
 (81m^2+162m+40)/81,\qquad (27c-108m^2-111m-19)/81 .
$$
Consequently $m=-1\pm\sqrt{41}/9$, with each sign giving a simple
real solution of the entire system. The implicit function theorem
applies including variations in **all** data of (1). This proves
the assertion for 49. The two fifth-factor solutions give the same
effective spaces and need not give two different output planes.

## 2. A common quartic division and the approach by 56

For the next two constructions put
$$
 W=Q+\alpha X^2+\beta X+\lambda,\qquad Z=[T/W]_{>0}.
$$
Then
$$
 Z_{10}=1,\quad Z_9=-t,\quad Z_8=f+t^2-\alpha,\quad
 Z_7=2t\alpha-\beta-ft+g-t^3 .
$$
The coefficient of $\lambda$ in $Z_6$ is $-1$.
We may replace $T$ in the quotient by $T-\nu C$ for a third
element $C$ already available. For $C=L$ this changes only rows
one and below. For the monic octic $C$ in §3 it changes only rows
four and below, preserving $Z_3-tZ_4$ since the quotient of $C$
has fourth and third entries $1,t$. In either case the remainder
after retaining the strictly positive quotient has degree at most
four. Its row three after removal of row four by $Q$ can be set
to zero with $\nu$ if
$$
                       [X^3]\,(C\bmod W)\ne0.                        \tag{4}
$$
Indeed the discarded constant multiple of $W$ has zero reduced
cubic. This leaves only old corrections.

For 56 let $C=L$, set $V=Z_8,\ p=Z_7$ and take the fourth element
$$
 P_*=X^{10}-tX^9+VX^8+pH.
$$
By [LOW-PLANE-56 §1](LOW-PLANE-56.md), the two products $4+1,5+5$
supply $L,P_*$ whenever $V<2u-3t^2/4$. Impose $Z_6=ap$ to fix
$\lambda$. The last equation for the quotient is
$$
                   G=Z_3-tZ_4-uZ_5-bp=0.                          \tag{5}
$$
Indeed these equations allow its reduction to $P_*$ by old elements.
Put $\alpha=r,\ \beta=D r^2$ for $r\to+\infty$. Then
$$
           r^{-4}G=2aD^2-D+O(1/r).
$$
For $a\ne0$ the root $D=1/(2a)$ is simple. Along the real analytic
solution in $1/r$, (4) is $u+t^2-\alpha\ne0$, $V\sim-r$, and
$p\sim-r^2/(2a)$. Thus the fifth product by $W$ supplies $T$.
The effective elements $L,P_*/p$ have derivatives $0,2aX^8$
at $1/r=0$. This is a one-sided approach. Closedness gives the
claim also at $a=0$.

## 3. A second two-sided approach by 48

Use $ta\ne0$. Put
$$
 \begin{aligned}
 C&=X^8+2tX^7+mX^6+dL,\qquad V=m+y,\qquad \rho=V+6t^2-m,\\
 p&=d-5tm+2tV+12t^3,\qquad P_*=X^{10}-tX^9+VX^8+pH .
 \end{aligned}
$$
The third product can give any such octic. Take
$(Q+j_1 X^2+k_1 X)(Q+j_2 X^2+k_2 X)$, fix the sum of the $j$'s
by row six and take their difference nonzero. The sum of the $k$'s
is determined by row five and their difference fixes the cubic
after reducing by $Q$. The fourth product uses
$$
 (C+(ap+3td-m\rho)Q+\gamma X)(X^2-3tX)+\rho C .
$$
Rows ten through six match $P_*$ and row five agrees if
$$
               E=d(6t^2-u)+2ta p-(d+2tm)\rho=0.
$$
Again $\gamma$ fixes the reduced cubic. For the fifth product use
the common division of §2. Set
$$
 \begin{aligned}
 \beta&=4t\alpha-3tf+g-15t^3+5tm-d,\\
 Z_6&=ap+m(Z_8-V)
 \end{aligned}
$$
with the latter equation determining $\lambda$. This ensures
$Z_7=p+2t(Z_8-V)$. The two remaining equations for reducing the
quotient to $P_*$ by $(Z_8-V) C$, $Q$ and $\Pi_2$ are
$$
              F=Z_5-d(Z_8-V)=0,\qquad G=0
$$
with $G$ as in (5). As a polynomial in $\alpha$, $F$ is quadratic
with leading coefficient $7t$. Polynomial division gives
$$
                 G\bmod_{\alpha} F=-E\alpha+J
$$
where $J$ is independent of $\alpha$. Use $m=r,\ d=D r^2,\
\alpha=\xi r$. At $1/r=0$ the four scaled expressions below are
analytic, with the indicated limits.
$$
 \begin{array}{c|c}
 r^{-2}E&D(2ta-u-y)\\
 r^{-3}F&D(1-\xi)\\
 r^{-4}J&2aD^2-3D\\
 r^{-3}[X^3]\,(C\bmod W)&D(1-3\xi)
 \end{array}
$$
The first three vanish simply at $D_*=3/(2a),\xi=1,y=2ta-u$.
The fourth is nonzero. We obtain real solutions on both sides
of $1/r=0$, with $p\sim d\sim D_* r^2$. Thus the five-product
basis with effective elements $C/d,P_*/p$ converges as claimed.
Their derivatives in $1/r$ are $X^6/D_*,X^8/D_*$. Closedness
extends the approximation to all $t,a$.

In §§1–3 apply the same subsequent operations to the effective
bases. For two products of monic fourteens, assume first that the
sums of the two operand coefficients on the effective $H$ are
different for the two products. The difference of the products
then has degree 21 at the center and degree 22 in 49, degree 24
in 48 and 56 along the punctured approaches. This proves the
seven-product assertion for these flags. For outputs one can
remove the nonvanishing assumption by continuity. The degree
remains exactly 56 throughout.

## 4. Strict separation from the real five-product closure of 55

In $V_4$ of (1) the only way to attain a monic fourteen is a product
of two monic sevens up to scaling. Its thirteenth entry is $2a$.
Now fix $a\ne0$ and even allow 55 to change all earlier spaces.
Suppose five-product spaces of that history converge to $V_5$.
The four-product spaces converge to $V_4$ since each lies in
$\Pi_7$ and $\dim(V_5\cap\Pi_7)=6$. Equivalently any subsequential
limit must be the unique indicated six-space. Use pivot rows
$7,5,4,2,1,0$ as continuous coordinates near $V_4$. Since the
earlier spaces contain $\Pi_2$ and a quartic, the basis can be
written
$$
  1,X,X^2,Q,\quad L+s^{-1}X^6,\quad H .
$$
Here and below the data in (1) may vary, converging to the fixed
data. The sixth coefficient in the fifth element is nonzero for
55, hence $|s|\to\infty$. At the fifth stage one also uses pivot
row 14, giving the varying representative $T$ of (1). In particular
a vanishing thirteenth entry holds in every approximant by the
centering in 55. If arbitrary uncentered five-product flags are
allowed, one first makes a translation tending to zero to kill
that entry, preserving all the pivots and the limit.

The monic six and centered seven in the usual coordinates are now
$$
 C=X^6+sX^5+suX^3,\qquad H_0=H-aC=X^7+cX^5+dX^3,\qquad
 c=-as,\quad d=b-asu .
$$
As in [FIFTH-55 §1](FIFTH-55.md), after absorbing constants into
the readout we require
$$
 F=(H_0+R Q+U X^2+(v+wy)X)^2
       -(w C+\ell Q+y X^2+z X)^2-T\ \in V_4^{\rm varying}.
$$
The twelfth entry gives $W=w^2=2c-f$, impossible eventually
on $as>0$. On $as<0$ write $p=wy,\ q=wz,\ M=w\ell$. Entries
eleven through eight force
$$
 \begin{aligned}
 R&=g/2+sW,\quad D=d+tR,\qquad M=(2D+c^2-s^2 W-k)/2,\\
 B_0&=Wsu+tM,\quad U=i/2-cR+B_0+sM,\qquad
 v=j/2-cD-R^2/2+s B_0+M^2/(2W).
 \end{aligned}
$$
Thus $R\sim-2as^2,\ M\sim as^3,\ U\sim as^4,\ v\sim-as^5/4$.
The two reduced entries still to vanish are exactly
$$
 \begin{aligned}
 F_5-cF_7-sF_6
   &= O(|s|^7)+(-s^3+O(s^2))p+(3s^2+O(|s|))q,\\
 F_3-tF_4-dF_7-suF_6
   &=-a^2s^9/2+O(|s|^8)+O(s^4)p+O(s^2)q
                         +(tp^2-2pq)/W .
 \end{aligned}
$$
These bounds are coefficientwise and make no size assumption on
$p,q$. The first implies $q=(s/3+O(1))p+O(|s|^5)$. In the second
we obtain
$$
 \left(\frac1{3a}+O(1/|s|)\right)p^2+O(s^4)p
                         -a^2s^9/2+O(|s|^8)=0.
$$
Its discriminant is $2as^9/3+O(|s|^8)<0$, a contradiction.
All estimates are uniform locally where $a$ stays away from zero.
This proves the claimed separation in the Grassmannian. A limit
of seven-product spaces of 55 with the indicated pivots 28 and 21
would force convergence of their five-product spaces by intersecting
with $\Pi_{14}$, again because the limiting intersection has exactly
dimension seven. This is an obstruction for spaces. An individual
output could well be made by another space in the same history.

## 5. The high map and the exact residual quadratic

Use zero-based indices and $[j]_U$ for the linear combination of
an ordered list $U$ starting at coefficient $z_j$. Take $z_0,\ldots,
z_{10}$ in the order $t,u,a,b,f,g,k,i,j,l,n$ of (1). Use the
following ordinary product coordinates.
$$
 \begin{aligned}
 U&=(H,L,Q,X^2,X),\qquad V=(T,U,1),\\
 P_i&=(T+[i]_U)(T+[i+5]_U),\qquad P=P_{11},\qquad J=P_{21}-P,\\
 F&=P+z_{31}J+[32]_V,\qquad G=P+z_{39}J+[40]_V,\\
 Z&=FG+z_{47}T+z_{48}H,\qquad h=(Z_6,\ldots,Z_{54}).
 \end{aligned}                                                       \tag{6}
$$
For a general pair $z_{31}\ne z_{39}$ the two constants in $F,G$
absorb any readout on $P,J$ up to lower corrections. The final
output is $Z+\alpha Q+\beta L+\Pi_2$ at the center, so
$$
 \alpha=A-Z_4,\qquad \beta=D-Z_5,\qquad
                   B=Z_3+t\alpha+u\beta.                            \tag{7}
$$
At a given $h$, the two-sided approaches in §§1,3 have velocities
$(\dot L,\dot H)=(X^6,-X^8),(X^6,X^8)$ respectively, after constant
rescaling. Both keep the lower coefficients of these two effective
elements fixed at fixed controls, so (7) remains valid with $Z$
evaluated on the moving basis. The high map, however, picks up the
additional term $\beta(L_{\epsilon}-L)_{\ge6}$. Here the subscript
means to retain coefficients of degrees 6 through 54.

Write $M$ for the $49$ by $49$ matrix of the high derivatives in $z$,
with **one row per input**. Use as three further output derivatives
$$
                       (dZ_3-t\,dZ_4-u\,dZ_5,\ dt,\ du).
$$
Write $S$ for their matrix. For a new row $(j,v)$ of high and further
derivatives the row after holding the high block fixed is
$v-jM^{-1}S$. Denote by $R_L,R_H,R_6$ the resulting rows for the
three variations
$$
  (\dot L,\dot H)=(X^6,0),\qquad (0,X^8),\qquad
              (j,v)=((1,0,\ldots,0),0).
$$
The last accounts for the high readout correction just noted. Put
$$
    R_H=(p,q,r),\quad R_L=(x,y,w),\quad R_6=(x_0,y_0,w_0).
$$
For fixed $A,D,h$ the velocities of $B$ in 49 and 48 are precisely
$$
       X_*-Y_*,\qquad X_*+Y_*,\qquad
       X_*=(R_L+\beta R_6)(1,\alpha,\beta)^\top,\quad
       Y_*=R_H(1,\alpha,\beta)^\top .                               \tag{8}
$$
Indeed $dB=dZ_3-t\,dZ_4-u\,dZ_5+\alpha\,dt+\beta\,du$. The
central derivative in $z$ of the high correction vanishes. All
implicit solves here are local at the center in ordinary effective
coordinates and work uniformly on small compact sets.

If $q\ne0$ a simultaneous zero has
$\alpha=-(p+r\beta)/q$. Substitution leaves just
$$
 \begin{aligned}
 c_2\beta^2+c_1\beta+c_0&=0,\quad
 c_2=qw_0-r y_0,\quad c_1=q(w+x_0)-ry-py_0,\quad c_0=qx-py .
 \end{aligned}                                                       \tag{9}
$$
The replay below gives
$\det M\ne0,\ q c_2\ne0$ and both signs of $c_1^2-4c_2c_0$.
The samples also have $ta(z_{31}-z_{39})(z_{11}+z_{16}-z_{21}-z_{26})
\ne0$. Excluding all these vanishing conditions on the centers
excludes a high image of dimension at most 48. This proves the
assertions for **every** center at general $h$. Each sign occurs
over a nonempty open set by invertibility of $M$. The two sign
images need not be disjoint.

Away from the simultaneous zeros, at least one two-sided extended
chart has nonzero derivative (8). The high solve, the readouts on
$Q,L_{\epsilon},\Pi_2$ and this last derivative give an invertible
map to the full centered monic output. At nonzero parameter the
construction uses true product coordinates analytic locally, so
nearby outputs off the central sheet have regular exact programs.
At zero use closure. When (9) has no real root this works over
every $A,D$ for the chosen center. For $h'$ in a small bounded
neighborhood of $h$, [LOW-PLANE-56](LOW-PLANE-56.md) covers
all triples with $\max(|A|,|D|)$ sufficiently large, independently
of $B$. Compactness on the remaining bounded set gives a uniform
positive band
$$
        |B-Z_3(h')-t(h')(A-Z_4(h'))-u(h')(D-Z_5(h'))|
                           <\eta(1+|A|+|D|)
$$
in the joint closure, following the same center by the high inverse.
This last exterior step uses 56, while the compact part uses 48
and 49.

## Reproduction

Run [free_seven_56.py](free_seven_56.py) with SymPy, python-flint
and assertions enabled. It checks (3) at zero, (4) and both scaled
quartic systems by ordinary polynomial division, the two equations
of §4 coefficientwise after clearing $W^2$, and (8)–(9) in exact
rational arithmetic. For each seed below take 49 draws using
Python's Random instance with that seed and randint from $-3$ to $3$,
then set $z_0=z_2=z_{31}=1,\ z_{39}=0$.
$$
 \begin{array}{c|rr}
 {\rm seed} & \det M\bmod 1009 & \operatorname{sign}(c_1^2-4c_2c_0)\\\hline
 0&40&+1\\
 5&65&-1
 \end{array}
$$
A derivative in a scalar input is read by adding $X^{64}$ to it
and extracting coefficients at offset 64. The unperturbed degree
is at most 56, so no other order contributes to those entries.

See [the run log](free-seven-56-replay.txt).
