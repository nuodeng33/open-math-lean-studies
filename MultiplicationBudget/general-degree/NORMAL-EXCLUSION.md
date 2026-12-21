# A neighborhood without two split positions

This supplements [FIXED-EXCHANGE](FIXED-EXCHANGE.md). The exclusion applies to every
weak decomposition close to the repeated-input point, including
its compact circle of markings. In particular the proof allows
the normalized differences of the inputs to escape.

Let $P_*$ denote the weak data $(H,L,F,G,[w]_V)$ at
$(z_*,0)$ of FIXED-EXCHANGE §2. There is a fixed neighborhood
$\mathcal O$ of $P_*$ in the weak chart and a constant
$\rho>0$ such that for every target in (5) with
$0<\epsilon<\rho,\ \|\delta\|<\rho$, no weak point in
$\mathcal O$ has two distinct positive positions.
This gives no exclusion outside $\mathcal O$.
The exact algebraic identities for the two finite branches, their
derivatives and the two infinity charts are verified in
[normal_exclusion.py](normal_exclusion.py) using SymPy with assertions enabled.
[Local replay](fixed-exchange-replay.txt).

## 1. The entire limiting cone

Use $q(a,b,c,d)=(a^2,2ac,2ad,2bc-b^2,2bd,2cd-b^2)$
and write $C=(p,r_1,r_2,x,y,z_3)$. Let $X_+$ be the
closure of $q(\mathbb R^4)$. More generally, in taking this
closure for the argument below one may let the three structure
constants tend to $(1,0,1)$. In addition to the finite
lifts the only possible limits lie on the two three-dimensional subspaces
$$
        (0,r_1,0,x,0,z_3),\qquad (0,0,r_2,0,y,z_3).
$$
Indeed this is precisely the escaping-coordinate observation in
FIXED-EXCHANGE §5. Conversely the two planes occur by allowing
$c$ or $d$ to diverge and taking the other entries proportional
to its reciprocal.

For $\sigma\ge0$ consider
$$
        C\in X_+,\qquad {\cal L} C=(0,0,\sigma),\qquad
        J(C)=(r_1-8p/3,\ r_2).
$$
Here ${\cal L}$ is the matrix in FIXED-EXCHANGE. We claim that
$J$ separates all points of this set. Its kernel on
$\ker{\cal L}$ is the line through $K=(-3,-8,0,1,-2,1)$.
At every **nonzero** point the square image has a unique local
smooth sheet, possibly with boundary, whose tangent does not
contain $K$.

For finite lifts, the two zero equations reduce to
$$
 -a e'-2b d'+d'e'=0,\qquad
             2(a+b)d'+(2a-b)e'=0,\qquad d'=c-a,\quad e'=d+b .
$$
If $a=b=0$, these force $cd=0$ and the image is zero.
Otherwise either $c=a,d=-b$, or
$$
          c=(2a^2+b^2)/(a+b),\qquad d=-(2a^2+b^2)/(2a-b).
$$
In the latter case both denominators are nonzero by the equations.
In the first case $a^2/3+b^2=\sigma$ and
$J=(-2a^2/3,-2ab)$. This is injective on the unordered
ellipse and immersive for $\sigma>0$. For $\sigma=0$
there is only the origin.

In the second case $a=0$ would give $\sigma=-b^2<0$.
Put $v=b/a$. We have
$$
  \sigma=\frac{a^2(3v^3+5v+2)}{3(2-v)},\qquad
  J=\left(\frac{2a^2(3v^2-4v+2)}{3(1+v)},
           -\frac{2a^2(2+v^2)}{2-v}\right).
$$
Let $v_0\in(-1,0)$ be the unique zero of $3v^3+5v+2$.
For $\sigma>0$ we have $v_0<v<2$, positive first
coordinate, and strictly increasing second coordinate with
nonzero derivative. Indeed the latter equals
$-6\sigma(2+v^2)/(3v^3+5v+2)$, and the sign of its
derivative is that of $3v^4+13v^2-4v+10>0$.
For $\sigma=0$ we have $v=v_0$, and $J$ runs
injectively and immersively on a ray with positive first and
negative second coordinate as $a^2$ varies.

The finite nonzero lifts are unique up to sign by these
formulas. The first two entries of ${\cal L}q$ have independent
derivatives in $c,d$. Their two-by-two determinant is
$4(a^2-ab+b^2)$ on the first branch and its negative on
the second branch. The level $\sigma$
is regular along these two-dimensional sets by the formulas
above, using the simple root at $v_0$ for the zero level.
Thus $D({\cal L} q)$ has rank three. Its kernel has dimension
one and $D(J q)$ is nonzero on that kernel by the immersion
calculations. This proves rank four for $Dq$ and excludes
$K$ from its image.

On the first plane the only nonzero possibilities have
$\sigma=0$ and $C=(0,r,0,-r,0,-r)$ for $r\ne0$.
They project to $(r,0)$. On the second we must have
$\sigma>0$ and
$$
               C=(0,0,-\sigma,0,-2\sigma,-2\sigma).
$$
This projects to $(0,-\sigma)$, whereas the ellipse meets
the line of first coordinate zero only at $(0,0)$. Neither
plane case overlaps a finite image at this same $C$, as
$p=0$ forces $r_1=r_2=0$ for a finite lift.
This finishes the separation assertion.

For the nonzero point on the first plane use coordinates
$(ac,bc,cd,1/c^2)$, allowing the last coordinate to be zero.
The square map is polynomial in these coordinates even as the
structure constants vary. At the boundary $r_1,x,z_3$
read off twice the first three coordinates, and $p$ detects
the last coordinate since $ac=r/2\ne0$.
In the tangent image $dr_2/dp=2cd/(ac)=-2$ whenever
$dp\ne0$, ruling out $K$. On the second plane use
$(ad,bd,cd,1/d^2)$ instead. Now $dr_1/dp=2cd/(ad)=4$
whenever $dp\ne0$, again excluding $K$.
These are smooth local embeddings with the last variable
extended through zero. The classification of convergent lifts
shows that all sequences approaching each nonzero point must
use its same local sheet, after simultaneous sign choices.

## 2. Applying the cone at a fixed target

Suppose the assertion fails along $\epsilon,\delta\to0$
and weak points converging to $P_*$. Both positive positions
must tend to the repeated-input position. Indeed their finite
limits relative to that position have right side
$tK+t^2q(\hat R)$, so the finite nonzero and infinite cases
are excluded exactly as in FIXED-EXCHANGE §5, without any
assumption on the sizes of the marked differences. In that
calculation one may start the pencil at the fixed absolute
position $-\beta_*$. Its first square vector then tends
to zero. Actual infinite positions are excluded by the same
rank test.

At each of the two finite positions use its own marked chart
coordinates $z_i$ from (2) of FIXED-EXCHANGE, and denote its
square vector by $C_i$, $i=1,2$.
Then $C_i\to0$ and $z_i\to z_*$.
In fact the position gives $\beta_i$, the cross entries give
$P_i,R_i$, then the remaining entries give $K_i$ and the
old readouts continuously. This only needs $C_i$, not bounds
on any lift. With $\tau$ the difference of positions,
$$
                 C_2-C_1=\tau K_1+\tau^2 q_{z_1}(\hat R_1).
                                                                    \tag{11}
$$
In particular the secant direction tends projectively to $K$.

Set $d_*=\max(\epsilon^2,\|C_1\|,\|C_2\|)$. Formula (2)
depends linearly on the square vector. By (5) and the injective
differential $J_*$ in (4) of FIXED-EXCHANGE,
$$
  J_*(z_i-z_*)=
       B(C_i-\epsilon^2 q(n_0))/4+o(d_*)+
       O(\|z_i-z_*\|^2+\|z_i-z_*\|\,d_*) .
$$
A fixed left inverse first gives $z_i-z_*=O(d_*)$.
Pass to limits of $C_i/d_*$ and of $\epsilon^2/d_*$,
writing them as $C_i^0,\sigma$.
By (4) they satisfy
$$
              {\cal L}C_i^0=(0,0,\sigma),\qquad
              C_i^0\in X_+ .
$$
For the latter inclusion divide the corresponding inputs by
$\sqrt{d_*}$ before taking limits. Equation (11) shows that
the two limit vectors differ by a multiple of $K$. Separation
in §1 therefore gives $C_1^0=C_2^0\ne0$. Nonvanishing follows
from the normalization if $\sigma=0$, and from the third
equation otherwise.

The two normalized vectors approach the same nonzero point
on the unique sheet from §1, for the same varying structure
constants. Thus any limiting secant direction lies in the
limiting tangent space. For example, in the local embeddings
from §1, integrate the derivative along the segment between
the two parameter points. The derivative at the limit is
injective, so the limiting tangent assertion follows even if
the parameter distance is arbitrarily small relative to the
motion of the sheet. Equation (11) gives the forbidden direction
$K$, a contradiction.
