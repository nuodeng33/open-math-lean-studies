# Two label walls and the full group in history 39

Use [CRITICAL-39](CRITICAL-39.md) and [FOLD-39](FOLD-39.md).
The target is centered monic of degree 56 modulo
$E=\langle1,X,X^2,X^4\rangle$. We keep the polar chart before
adjoining a square root and its eightfold ordered labelling over
the unlabelled space. The two input signs and the exchange of
the positions generate the order-eight group $D_8$.

**Theorem.** The ordered and polar normal closures coincide.
Their geometric group is the full wreath product
$$
                   D_8\wr S_m,\qquad m\ge53 ,
$$
where $m$ counts the unlabelled geometric sheets. The result
persists geometrically over the general affine line parallel to
**each** fixed nonzero direction of the 51-dimensional target.
Two separate irreducible hypersurfaces each have inertia supported
on just one unlabelled block. One exchanges its positions and the
other exchanges the inputs at one position.

At suitable general real points of either hypersurface, the number
of true unlabelled inverses of history 39 changes by **one** on
a transverse crossing. In particular both parities occur on real
open sets, also arbitrarily close to the monomial by dilation.
This concerns all the inverse orbits in this history. It does not
force the smaller count to be zero, or address compensation by
other histories.

## 1. The two charts

Use $\Phi=YD+\alpha A+\beta B+\gamma H$ and the notation of
CRITICAL-39 (1), with $Y=FG+w$, $w\in V$ and $V=E+\langle H,T\rangle$.
Call the image closure of $\kappa=0$ in that chart $\mathcal D_0$.
For the second chart keep coordinates $0,\ldots,18$ unchanged
but use
$$
 K=z_{19}H+z_{20}X^4+z_{21}X^2,\quad t=z_{22}\ne0,\quad
 \lambda=2t,\quad \tau=z_{23}.
$$
Replace the middle of the chart by
$$
 \begin{gathered}
 A=M^2-2XK-\tau K^2,\qquad A'=(M+tR)^2-N^2,\qquad
 B=(A'-A)/\lambda,\\
 F=A+z_{24}\lambda B+[25]_V,\qquad G=B+[31]_V .
 \end{gathered}                                                     \tag{1}
$$
Call the image closure of $\tau=0$ here $\mathcal D_X$.
For $\tau\ne0$ the first position has half-difference
$X/\sqrt{\tau}+\sqrt{\tau}K$, since the compensating
$X^2/\tau$ is old. This is the boundary chart of
[SIGNATURE §3](SIGNATURE.md) with our normalized prefix.

In both cases the chart with its transverse coordinate included
has invertible derivative at a general point of the indicated
parameter hyperplane, by §5. Thus the two images are irreducible
hypersurfaces. We will distinguish them by the limits of the
positions. Both contain the octic readout line at every ordinary
point, so neither is the finite fold image of CRITICAL-39 §6.

## 2. Recovering data from lines on either wall

Use the same argument separately at each wall. At a general point
$Z$ of the wall, use a local inverse at a distinguished parameter
on the hyperplane in §1. The 51 coefficient entries are indexed
by $3,5,\ldots,54$. Let $\mathcal R$ be the inverse Jacobian,
$k$ its row 23 and $C$ the matrix with rows $k,\mathcal R_0,
\ldots,\mathcal R_7$. Extend all rows by zero on $E$.
The local defining equation of the wall is inverse coordinate 23.
The following are open algebraic conditions verified in §5.

* There is exactly one compatible octic direction of a line on the
  wall through this point. In fact the possible tangent directions
  form the conic of CRITICAL-39 §6 with conormal $k/k_3$.
  On it the second and third Taylor coefficients of the defining
  function are binary forms of degrees four and six. They have
  full degrees in the affine coordinate and linear gcd. The
  true direction $H$ already supplies a common root.
* On the three columns $X^6,X^5,X^3$, the rows
  $k,\mathcal R_2,\mathcal R_3$ are independent. Thus among
  wall lines on which the octic stays fixed, the three low
  entries of the normalized twelve are forced once its four
  upper entries are given. Indeed $T$ itself gives such a
  line and its upper entries are determined by the octic
  and the three heads.
* A line in the wall on which the entire fourth space stays
  fixed has direction in $\ker C$. The equation $C(DV)=0$
  determines the four nonconstant lower entries of $D=T+J$
  by a rank-four system. The constant does not occur, as all
  $V$ directions are free. With $D=D_0+d$, $D_0(0)=0$, the
  entries of
  $$
                           C(\pi_{D_0+d} Z)                         \tag{2}
  $$
  are quadratics at most, as in FOLD-39 §2. The first two
  have full degree and a linear gcd, so their common root is
  unique. Here $\pi$ is ordinary monic quotient at infinity.
* For this $D$ one has
  $$
     \{P\in V^2:C(P)=0,\ C(D P V)=0\}=\langle1,F,G\rangle .         \tag{3}
  $$
  Indeed the rank is fourteen in the 17-dimensional product
  span. The final nine readout columns $DV,A,B,H$ are independent.

To justify the claimed directions for the distinguished inverse,
all $V$ and $W=V+\langle F,G\rangle$ shifts of the output are
allowed while fixing the prefix, since $D$ supplies $T$ modulo
the octic and earlier readouts. The entire $DV$ is also available.
Varying the constant of $D$ gives $Y$, and
$\pi_D Z-Y\in V$ since $\pi_D(V^2)\subset V$ by
[COMMON-FIBER §2](COMMON-FIBER.md). Varying either of the factors
independently by $V$ gives $DFV,DGV$. All these variations stay
in the hyperplane of the chart. This proves that (2) vanishes at
the true constant and supplies the inclusion from right to left
in (3). No agreement of distinct inverse sheets has been used.

## 3. All escaping sequences have the prescribed limiting factors

Use the open ordered chart of two distinct product positions
$\ell_1,\ell_2$ in $F+\ell G$ and their ordered inputs, with
normalized prefix and zero constants in the inputs to those
products. For the last readout use the equivalent representation
$$
                   Z=(FG+w)D+aF+bG+cH\pmod E,\qquad w\in V .       \tag{4}
$$
A shift in $V$ can be implemented by $c$ and by the constant of
$w$. Terms on $A,B$ and on $F,G$ are related by an invertible
triangular change with these readouts. This convention is useful
even if some readout coefficients diverge.

Record the eight prefix coordinates, the polynomials $F,G,D$,
both positions, their inverse spacing, all four ordered input
vectors at the two positions and the two numbers $a,b$ of (4).
If the target and this list stay bounded then $w,c$ also stay
bounded, by the distinct monic pivots of $DV,H$ modulo $E$.
All older shifts in $F,G$ are recovered by monic reductions from
the positions and the input vectors. Thus the list detects even
escape in the last readouts. In particular it is important to
record $a,b$.

Take the closure of the graph of this list in affine target
times the projective completion of the list. The boundary image
is closed of dimension at most 50. It contains $\mathcal D_0$
by inverse spacing and $\mathcal D_X$ by the first input.
Near a general point on either wall every limiting target from
an escaping sequence is therefore on that wall. This reasoning
works even before knowing whether the walls coincide.

Let $Z_i\to Z$ and let the recorded lists tend to infinity in
norm. Take subsequences as needed. Bounded changes in the
recorded quantities preserve the escape. In particular we may
change any unrecorded readout, regardless of its size. Whenever
a bounded sequence of output changes has a limit under such
operations, taking small multiples gives the corresponding
limiting wall line. All arguments apply over the complex numbers.

**Prefix.** Every normalized limit of $H_i$ gives a compatible
octic direction by the head identity and the freedom of the $H$
readout. Thus it is $H$ projectively. Monicity implies convergence
without normalization. The head identity now fixes $d,e$ of the
quartic as well. This reasoning applies on any nearby wall line
from such a sequence, with the same limiting octic if the prefixes
are unchanged. The twelve has bounded upper entries. Were its
remaining three entries unbounded, normalization would give a
nonzero line direction on $X^6,X^5,X^3$ at fixed octic, contrary
to the second test of §2. The same test then forces convergence
to the distinguished $T$. This argument uses the normalized
twelve with zero eighth entry. All eight prefix coordinates are
now recovered, also after any of the following translations
preserving the prefixes.

**Last factor.** For $P_i\in V_i$ tending to $P\in V$, one can
add $P_i(D_i-D_i(0))$ divided by the norm of $D_i-D_i(0)$ to
the output. Indeed the $D_i P_i$ term uses $w$ and the constant
correction uses the old $V_i$ readout. Thus a normalized limit
$D'$ satisfies $C(D'V)=0$. The rank-four test excludes an
unbounded nonconstant part and gives $D_i-D_i(0)\to D_0$.
Changing the constant of $D_i$ and correcting the readout by
$V_i$ allows the output direction $\pi_{D_i} Z_i$. In fact this
quotient differs from $F_iG_i+w_i$ by an element of $V_i$.
This direction is available with any bounded change of the
constant, even when the correction in $V_i$ is unbounded.
If $d_i=D_i(0)$ diverges, remove the cubic term in $d_i$ of
the quotient by a $V_i$ correction. This is exact since the
coefficient is $-[Z_i/(D_i-d_i)^4]_+\in H_i+E$ by the three
heads. Divide by $d_i^2$. The nonzero quadratic coefficient of
the first entry of (2) contradicts the resulting wall direction
being in $\ker C$. Hence $d_i$ is bounded. The common-root test
(2) at its limit gives $D_i\to D$.

**Factors of degrees twenty and twenty-four.** For either of
$P_i=F_i,G_i$, divide its nonconstant part by its norm and call
a limiting direction $P'$. The norm is at least one and
$P'\in V^2$ by the constant rank near the limiting prefix.
One may translate in this direction using a bounded change of
$a$ or $b$. One may also vary the other factor by a bounded
multiple of $v_i\in V_i$ divided by the same norm. Compensate
$P_i(0)$ in the $w_i$ readout and the induced change from the
$a,b$ part by an old $V_i$ shift. For each $v_i\to v$ this
gives the line direction $D P'v$. Thus (3) applies to $P'$.
For $P_i=G_i$ the nonconstant part must be bounded, since an
unbounded sequence gives a nonzero polynomial of degree less
than twenty with zero constant in $\langle1,F,G\rangle$.
Its limit is $G-G(0)$.

Write $G_i=\bar G_i+c_i$ with $\bar G_i(0)=0$, and put
$Y_i'=\pi_{D_i}Z_i$. Since $Y_i'-F_i G_i\in V_i$ one has
$$
              F_i=[Y_i'/\bar G_i]_+ - c_i[Y_i'/\bar G_i^2]_+ .
$$
The second bracket is monic of degree four and both brackets
remain bounded, so an unbounded $c_i$ would give a forbidden
normalized limit of degree four. Now $F_i,G_i$ are bounded.
By (3) their limits are $F+\lambda G+\mu,G+\nu$. Comparing
rows 40, 24, 20 in the product modulo $V$ gives
$\lambda=\mu=\nu=0$.

Finally $DV,F,G,H$ have rank nine just as $DV,A,B,H$ do.
Consequently all readouts in (4) converge by linear reduction.
What remains of the escape must occur in the marking data.

## 4. The marking limits, inertia and real count

The marking calculation now involves only the common limiting
$V,F,G$. It is exactly the calculation of
[COLLISION §§2–3](COLLISION.md) and [SIGNATURE §3](SIGNATURE.md).
For clarity use the two necessary quintics of
[TERMINAL-MONODROMY-44 §2](TERMINAL-MONODROMY-44.md), with the
ordered coordinates for octic inputs on the unreduced octic
and $L,X^2,X$. This is an invertible triangular change at
$h\ne0$. On $\mathcal D_0$, with position measured from the
colliding point, the quintic gcd is $s^2$. At the double root
the first two square-recovery guards are nonzero. On
$\mathcal D_X$, with the first position taken as zero, the gcd
is $s(s-\lambda)$. The same guards hold at $\lambda$ and no
finite square lift exists at zero, where the first entry of the
test vector vanishes and the third does not. Both quintics
retain degree five. The checks are in §5.

Thus both positions stay bounded. At the collision both approach
the common root. The input differences with matching signs are
recovered locally by analytic functions of the position and
the pencil, by the nonzero guards. Their divided difference
at the two positions converges to its derivative at the collision.
In the notation of COLLISION, with
$t=(\ell_1-\ell_2)/4$ and input differences $Z_1,Z_2$, the limits
of $(Z_1+Z_2)/4$ and $(Z_1-Z_2)/(4t)$ are $N,K$. Indeed the
limiting square-test vector through first order is the square of
$2N+sK$. The affine mean in the position similarly recovers
$M,R$. Hence the entire escaping family is in the distinguished
polar chart, after exchanges. A circuit around the transverse
parameter $\kappa=t^2$ exchanges the two positions alone.

At the single-input wall the two positions must approach the two
different simple common roots, since at least one polynomial is
simple at each. The second position has an ordinary lift up to
input exchange. At zero the half-difference is unbounded. In the
four input coordinates write it as $(a_0,b_0,c_0,d_0)$, here
using the unreduced octic and $L$. The only possible projective
limit is $X$. To see this, a divergent vector must approach a
base point of the square map, hence $a_0=b_0=0$ projectively,
with $c_0d_0=0$. Indeed writing $U=u-2d,V_1=v-2e$, a
projective base point with $b_0\ne0$ would have
$2c_0=U b_0,2d_0=V_1 b_0$ and $2c_0d_0=h b_0^2$,
contrary to the general guard $UV_1\ne 2h$. The $X^2$ limit is impossible,
as the third square entry $2a_0 d_0$ has nonzero limit while
$2a_0 c_0$ is bounded. For the $X$ limit the estimates of
SIGNATURE §3 give $a_0,b_0,c_0=O(1/d_0)$, and each product
with $d_0$ has its prescribed limit. Changing back to normalized
coordinates changes the $X$ entry to $d_0'=d_0+O(1/d_0)$.
Now $\tau=(d_0')^{-2}$ and the remaining three coefficients
multiplied by $d_0'$ converge in chart (1). The two affine
means, the readout on $B$ in $F$ and the remaining coordinates
are forced by the positions, the marked products and monic
reduction. The compensating $X^2/\tau$ is old and single-valued.
Thus a circuit in $\tau$ changes only the sign at the first mark.

These recoveries are incompatible for the two walls, which must
therefore be distinct. In both cases they identify every escaping
ordered sequence with the one local orbit, up to exchange.
For instance remove small translated neighborhoods of the
corresponding analytic boundary inverse over a transverse
punctured disk. Any further unbounded sequence would be captured
by one of the removed neighborhoods by the convergence just
proved. A bounded sequence of records has a finite ordered
limit with distinct positions. This limit is regular since the
finite fold is a different wall. A general point also avoids
the image of repeated input vectors, which have codimension
at least four in the ordered chart. Limits at $h=0$ are excluded
as well. Otherwise its image closure, ruled by octic readout
lines, would have to coincide with the wall under consideration.
The unique octic direction there forces the generic nonzero
value of $h$ by the head equations, a contradiction.
The remaining ordered lifts are thus ordinary local analytic
sheets fixed by inertia. This also proves finiteness, since
infinitely many such regular lifts would contradict compactness.

In the group of FOLD-39 §5, the two new inertia elements are
supported respectively as the position exchange and one input
exchange in a single block. Their images generate the two
independent classes in $D_8^{\rm ab}$. Together with the subgroup
(4) of FOLD-39 they give the entire wreath product. Its polar
action is faithful, since the subgroup of order two forgetting
the ordering of positions has trivial core in $D_8$. The equality
of normal closures follows. All three hypersurfaces have every
conormal entry generically nonzero and are stable under dilation.
For (1), scaling the first half-difference in its ordinary input
weights sends $\tau$ to a nonzero scalar multiple of $\tau$,
so this applies also to the boundary there. Distinct weights
show that any nonzero fixed direction is generically transverse
to each wall. In the geometric group over the corresponding
line-parameter field all three inertia elements are therefore
present up to conjugacy, as in FOLD-39 §5. Their normal closures
generate the full group. The same conclusion holds for general
complex translates by spreading out the geometrically integral
normal cover.

Choose a general point on either boundary chart with real
parameters. Such points are Zariski dense. At a collision,
$\kappa>0$ gives a true orbit and $\kappa<0$ does not.
On the other wall take real nonzero $t$ and real second
half-difference $N$. The side $\tau>0$ gives real inputs,
whereas the first difference at $\tau<0$ is imaginary.
All other true orbits have constant count locally by the
regularity and compactness just proved. The two local changes
are therefore unit changes in the total true unlabelled
count of history 39. The crossings can in particular be made
along cubic lines.

## 5. Reproducible exact checks

Use [label_walls39.py](label_walls39.py) at the list $a$ of
CRITICAL-39 with coordinate 23 set to zero in each chart.
Arithmetic is modulo 65537. For (1), multiply the output by
$\lambda$ before interpolation. The first mark has degree at
most five in the parameters, the second at most six, $F$ at
most seven and $\lambda G$ at most six. The scaled output has
total degree at most fifteen. Interpolation on sixteen points
for a line and 31 for a quadratic path suffices. For the inverse
coefficients at orders two and three subtract the line in
the target multiplied by the varying denominator. Once all
lower errors vanish, divide the first error by the denominator
at the center and apply the negative inverse derivative.
The conic parametrization is the one in CRITICAL-39 §6.

| Test | Collision | Single input |
| --- | ---: | ---: |
| Jacobian determinant | 19852 | 17283 |
| Row 23 of inverse at cubic | 2603 | 35272 |
| Three-row low determinant | 26686 | 50534 |
| Conic nondegeneracy | 19554 | 46881 |
| Octic gcd | $t-53838$ | $t-53838$ |
| Nonconstant system for $D$ | rank 4 | rank 4 |
| Gcd for the constant of $D$ | $d-48386$ | $d-48386$ |
| Rank in (3) | 14 | 14 |
| Readout rank | 9 | 9 |
| Quintic gcd | $s^2$ | $s(s+27453)$ |

All entries of inverse row 23 are nonzero. All gcd upper bounds
use full individual degrees at the specialization, so are
nonvanishing minor tests. The lower bounds follow from the true
constructed roots, including the first-order square at the
collision. Thus the tests apply at general points of both
parameter hyperplanes in characteristic zero. See the
[replay](label-walls39-replay.txt).
