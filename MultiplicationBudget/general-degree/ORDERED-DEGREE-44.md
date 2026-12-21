# Ordered real pairs from a degree on the unmarked positive surface

Use a fixed general real target of degree 44, the weak surface of
[MARKED-CURVE](MARKED-CURVE.md), and the two homogeneous polynomials of
[REAL-MARK-WINDING](REAL-MARK-WINDING.md) (1) **before** division by a first mark.
On a domain without the sign restriction see instead
[the cut along the marked curve](MARK-CUTS-44.md).
[The color test](COLOR-GRAPH-44.md) and [a topological
limitation](GLOBAL-CIRCLE-44.md) complement the count below.
Work where $h\ne0,\ \delta>0$. Let $K$ be an oriented compact
surface patch of the weak surface, with piecewise smooth boundary
or with no boundary. Require no true different-position pair
on $\partial K$.

**Result.** A single map from a closed three-dimensional boundary
to $S^3$ has degree equal to a signed count of genuine unlabelled
pairs in $K$. It uses no choice of first mark, interval thresholds,
or separation of projected roots. Each true pair contributes
once. No common-root multiplicity at the virtual position is
included. On a closed $K$ without infinity events the answer
reduces further to
$$
 \boxed{\quad
 \frac12\deg\bigl([f(P,\theta):\partial_\theta f(P,\theta)]:
                  K\times S^1\longrightarrow\mathbb{RP}^3\bigr).
       \quad}                                                       \tag{1}
$$
The notation in (1) means four projective coordinates from an
ordered pair and its derivative. The orientation on
$\mathbb{RP}^3$ is the one induced by its sphere cover.
Section 4 gives the correction at infinity. Section 5 constructs
a sphere of quadratic pencils with value $+1$. It has no
boundary ends and every degree-one cohomology product on
the parameter surface vanishes. The construction uses the
universal pencils. Nonvanishing for the actual weak surface
of an arbitrary prescribed target remains open.

## 1. The unmarked pair, including false events at infinity

Write the six-vector at a finite position $\lambda$ as
$(p,a,b,c,d,e)$ with first entry
$p=(\lambda+a_0)^2+\delta>0$. In the notation of
REAL-MARK-WINDING take
$$
       ((1+\lambda^2)X,\;Y_*+(1+\lambda^2)R_1)
$$
and homogenize both components to degree seven in the order
$(\lambda,1)$. Denote the resulting homogeneous pair by $F_P$.
Use $\theta\in[-\pi,\pi]$ and set
$$
 f(P,\theta)=F_P(\sin(\theta/2),\cos(\theta/2)).
$$
It is antiperiodic with period $2\pi$. Finite positions
increase with $\theta$.

The following properties hold simultaneously on the weak
surface for a general target.

1. The finite zeros are just the true real marks, each with a
   unique normalized lift and $\partial_\theta f\ne0$.
2. At infinity a zero with $\nu\ne0$ is a genuine infinite
   mark. Here $\nu$ is the last pair in the leading difference
   $(1,r,\nu_1,\nu_2)$. At $\nu=0$ there can be a false zero.
   In both cases $\partial_\theta f$ is nonzero. Neither case
   is simultaneous with any finite mark.
3. The incidence $\{f=0\}$ has derivative of rank two, and
   the projected curves at distinct zeros over the same weak
   point meet transversely. There is no triple point.
   At each infinity event $P$ the two derivatives in $P$ of
   $f(P,\pi)$ have rank two.

Here are the details needed in using the unmarked pair. At
a finite trial position the six-vector is free on the
universal unmarked incidence. The two middle entries zero
together with $B_*=0$ have codimension four and are absent
with the position moving over the two-dimensional weak
surface at a general target. Thus the recovery and rank
tests in REAL-MARK-WINDING §§2–3 apply at each finite zero.
The nonvertical and double-point statements are precisely the
immersion and transversality assertions of MARKED-CURVE.
An optional check for the rank of the equations themselves
is to eliminate the two middle coordinates of the difference
and then its quartic coordinate by the dot product at the
regular square. The two remaining rows are the displayed
pair up to an invertible derivative. At an ordinary infinite
mark use the reciprocal formula in REAL-MARK-WINDING §3.
Its restriction to the infinite position has independent
rows by varying the six-vector $N$ there before fixing the
target. Generic smoothness gives rank two in the weak surface
coordinates or emptiness. The same incidence dimensions
exclude a finite mark simultaneous with such a point or
with $\nu=0$.

For completeness the possible false zero at $\nu=0$ must
also be examined. Use $v=1/\lambda$ temporarily and the
six-vector
$$
   S^\infty(v)=q(1,r,\nu_1,\nu_2)
                 +v(2\mu(P_0,(1,r,\nu_1,\nu_2))-4N)
                 +v^2(q(P_0)-4M).
$$
Here $P_0$ is the first cross term and $N,M$ the two
lower vectors of the unmarked pencil. For entries of
$S^\infty(v)$ put
$$
 w=(a,b)/(2p),\quad z=(c,d,e)/p,\quad
 s=(2w_1w_2-z_3)/h,\quad D=(z_{1:2}+k s)/2,\quad k=(U,D_{\rm head}).
$$
Then
$$
 X=4p^3\det(w,D),\qquad
 Y_*=4p^4(\|D\|^2-s\|w\|^2).
$$
At $v=0$ we have $(w,D,s)=(\nu,r\nu,r^2)$.
Write $w_1',D_1'$ for the **two vectors** of derivatives of
$w,D$ with respect to $v$ at zero. At $\nu=0$ these are free
by the two middle and the first two low entries of $N$.
One can assume $r\ne0$ and $\det(w_1',D_1')\ne0$ at every
$\nu=0$ point, since each excluded condition is one more
equation on a locus already of codimension two in the
universal weak data. The entries of $\nu$ are independent
by the free cross coefficients. In particular their
restriction to the weak surface has rank two there for a
general target.

In the reciprocal chart the homogeneous pair is exactly
$$
        ((1+v^2)X,\;Y_*+(1+v^2)R_1)/v .
$$
At $\nu=0$ the derivative in $v$ of its first component is
$4\det(w_1',D_1')\ne0$. To first order in $\nu$ the value
of the pair at $v=0$, with $Z=D_1'-r w_1'$, is
$$
   \bigl(4\det(\nu,Z),\
         8r(\nu\cdot Z+\det(\nu,k)\det(Z,k))\bigr).                 \tag{2}
$$
Indeed with $A=\det(w,k)$ and $B=\det(D,k)$ one has
$$
               R_1=4p^3(B^2+2A\det(w,D)-s A^2).
$$
Its derivative in $v$ at the virtual square therefore adds
the last term in (2). The two displayed linear forms are
independent since $r\ne0$ and the second is nonzero at
$\nu=Z\ne0$. All rank assertions are unchanged in the angular
coordinate, since the chart factor at infinity is nonzero.
This checks the three properties even at the false events.

## 2. Removing the entire diagonal

Give
$$
     T=\{(\theta,\phi):-\pi\le\theta\le\phi\le\pi\}
$$
the order $(\theta,\phi)$. Put
$s=\sin((\phi-\theta)/2)$, $c=\cos((\phi-\theta)/2)$ in this
section. The four-vector for the degree is
$$
 G(P,\theta,\phi)=
 \left(f(P,\theta),\ \frac{f(P,\phi)-c f(P,\theta)}s\right).        \tag{3}
$$
Both copies of the diagonal have been removed by this single
formula. Indeed put $v=(\sin(\theta/2),\cos(\theta/2))$ and
$w=(\cos(\theta/2),-\sin(\theta/2))$. The second numerator is
$F_P(cv+sw)-cF_P(v)$. In its expansion the term without $s$
is $(c^7-c)F_P(v)$, divisible by $s^2$ using $c^2+s^2=1$.
The term linear in $s$ is $c^6s\, DF_P(v)w$. Therefore the
quotient is analytic, with value $2\partial_\theta f(P,\theta)$
when $\phi=\theta$ and also when $(\theta,\phi)=(-\pi,\pi)$.
In particular the corner representing the same infinite
position twice contributes no spurious zero.

By §1 there is no zero on $K\times\partial T$. On either
edge involving infinity an additional finite zero would
be necessary, and the remaining degeneracies have already
been excluded. There is no zero on $\partial K\times T$
by the hypothesis on the boundary. Thus
$$
 D_{\rm ord}(K)=\deg\left(\frac G{\|G\|}:
                    \partial(K\times T)\longrightarrow S^3\right)  \tag{4}
$$
is defined. Use the product orientation of $K,T$ and
outward-normal-first boundaries. The degree is equivalently
a relative degree of $G$ on the four-dimensional domain.

## 3. What the degree counts

Interior zeros of (3) are precisely different finite real
positions at a common weak point. Their order is fixed by
the triangle. The second pair of rows in (3) can be restored
to $f(P,\phi)$ without changing the local sign, since
$s>0$ there. Thus all such zeros are simple by transversality
and their degrees are
$$
 \operatorname{sgn}\det D_{P_1,P_2,\theta,\phi}
                        (f(P,\theta),f(P,\phi)).
$$
Equivalently, with the two marking coorientations given by
$$
 \eta_\alpha(V)=\det(D_P f(P,\alpha)V,\partial_\alpha f(P,\alpha)),
                      \qquad \alpha=\theta,\phi ,
$$
the local sign is $-\operatorname{sgn}\det(\eta_\theta,\eta_\phi)$
in positive coordinates on $K$. This follows by moving the
$\theta$ column before the second surface coordinate. Hence
the number of unlabelled genuine pairs in $K$ is at least
$|D_{\rm ord}(K)|$. In particular a pair whose marks belong to
the same real component contributes once. There may still be
cancellation between different pairs.

For other continuous families one only needs the absence of
boundary zeros, no extraneous different-position zeros of the
pair, and differentiability in position with continuous first
derivative for the extension in §2. For nontransverse interior
zeros a nonzero degree still proves existence. The elementary
lower bound by the absolute value uses simple interior zeros.

Formula (4) evaluates the answer entirely with unmarked data.
Over a boundary point of $K$ it uses two positions on a single
pencil. Over the interior of $K$ it uses one position, its
derivative and the fixed endpoint values. No knowledge of
which pairs occur in that interior is assumed. The construction
relies on testing every point of the position circle. It makes
no claim for an interval where $p<0$.

## 4. The closed case and the two infinity edges

Suppose $\partial K$ is empty. Let
$$
   H(P,\theta)=[f(P,\theta):\partial_\theta f(P,\theta)].
$$
This is a map to oriented projective three-space by
antiperiodicity and §1. For precision use the open-position
curve
$$
             C=\{(P,\theta):-\pi<\theta<\pi,\ f(P,\theta)=0\}
$$
with orientation from the first two rows of $f$, then the
tangent, in $K\times(-\pi,\pi)$. Let $Z_\infty$ be the
finite set $f(P,\pi)=0$ and
$\epsilon_P=\operatorname{sgn}\det D_P f(P,\pi)$ there.
Write $d\arg$ for the ordinary angular form on a nonzero
two-vector. Then
$$
 \begin{split}
 D_{\rm ord}(K)
 ={}&\frac1{2\pi}\int_C
      \bigl(d\arg(\partial_\theta f)-d\arg(f(P,\pi))\bigr)\\
 &-\sum_{P\in Z_\infty}\frac{\epsilon_P}{2\pi}
                 \int_{-\pi}^{\pi}d\arg f(P,\phi).                 \tag{5}
 \end{split}
$$
The first integral uses the limits at the ends of $C$.
Along the curve at an edge the nonzero direction of
$f(P,\pi)$ tends to the direction of $\partial_\theta f$,
by the linear expansion and antiperiodicity. At fixed
$P\in Z_\infty$ in the last line, the endpoint directions
of $f(P,\phi)$ agree. Thus these are ordinary angle
integrals, including at the isolated false zeros at infinity.

To verify (5), count preimages of $(0,0,\cos\alpha,\sin\alpha)$
under (4), using a general angle $\alpha$. On each face
the first two rows of $G$ are transverse to zero.
At the diagonal the face orientation uses increasing $\theta$
and the remaining angular direction is that of
$\partial_\theta f$. At $\phi=\pi$ it uses decreasing $\theta$,
with direction that of $f(P,\pi)$. At $\theta=-\pi$ it uses
decreasing $\phi$ and the first two rows have local sign
$\epsilon_P$ by antiperiodicity. The remaining direction on
this last face is that of $f(P,\phi)$. The outward sphere
orientation at the indicated values is the first two
coordinates followed by increasing angle. The finitely many
corners are avoided by a general angle. Integrating the
preimage count over $\alpha$ proves (5).

The first term involving $\partial_\theta f$ alone is
$\deg H/2$. Indeed use the twofold circle cover of period
$4\pi$ in the domain and the sphere cover in the target.
The resulting normalized map to $S^3$ has degree $\deg H$
since the two covering degrees agree. Its angular count
on the first two zero coordinates doubles the first angle
integral, because the second half is the antipodal map on
the target and the antipodal map of $S^3$ preserves orientation.

If $Z_\infty$ is empty the remaining integral of
$d\arg f(P,\pi)$ along $C$ vanishes. Project the oriented
zero curve to $K$. Its signed intersections with any
transverse loop are, up to a common sign, the sum of the
local two-dimensional zero degrees of $f$ on that loop
times the entire position interval. That sum is zero
because the two endpoint maps differ by a minus sign and
have the same winding. The projected cycle is therefore
null-homologous by the intersection pairing on a closed
oriented surface. This proves (1) without having to find
the curve. It also proves the evenness in (1) directly.

## 5. A sphere on which the ordered degree is one

Here is an example testing the count with exact identities.
Use the universal unmarked pencils with $h=1,k=(0,0)$,
$p=1+\lambda^2$. In the normalized notation of §1 take
$$
 w=(1,1/p),\qquad
 z=(2\lambda/p,\;2(b+(1+c)\lambda)/p,\;(2-a)/p).
$$
The parameters $(a,b,c)$ lie on the outward-oriented sphere
$a^2+b^2+c^2=\epsilon^2$, $0<\epsilon<1/2$. They are
unrelated to the similarly named trial coordinates of §1.
The six-vector $(p,2pw,pz)$ is quadratic with the prescribed
leading square of $(1,0,1,0)$. Its two lower coefficients
are allowed by the free $M,N$ of the universal unmarked
incidence. The examples in this section are independent of
any prescribed degree-44 output.

The normalized square equations force $\xi=w$ and
$B=\lambda/p$. The two remaining equations, with positive
denominators cleared, are
$$
    U=b(1+\lambda^2)+c\lambda+(1+c)\lambda^3=0,\qquad
    V=a+(a-1)\lambda^2=0.                                          \tag{6}
$$
The leading term of $U$ gives a nonzero value of the first
component of the unmarked pair at infinity. Indeed
$X=4p^3\det(w,D)=4pU$ in §1. The signs of the local
derivatives of the pair at zeros are opposite to those of
$(U,V)$, since $R_1=0$ and on $U=0$ the second component
is $-4p^2(1+1/p^2)V$. This sign occurs twice in the
ordered count.

For $a<0$ there is no position. For $a=0$ a zero requires
$b=0,\lambda=0$ and has $U_\lambda=c\ne0$.
For $a>0$ the two possible positions
$\lambda_\pm=\pm\sqrt{a/(1-a)}$ have simple $V$ roots.
At either one $U/p=b+(a+c)\lambda_\pm$. Both are zeros
exactly when $b=0,c=-a$, giving just one point
$a=\epsilon/\sqrt2$ on the sphere. It contributes $+1$.
In fact use $(b,c)$ as positive coordinates near that point.
After solving the two $V$ equations the two $U/p$ derivatives
on the sphere in these coordinates are $(1,2\lambda_-)$
and $(1,2\lambda_+)$, in this order. Their determinant is
positive. The two $V_\lambda$ have opposite signs and
grouping the two $U$ rows together takes one transposition.
This proves the local sign and simplicity of the ordered zero.
All single-position roots have nonzero position derivative
as checked above. The total single-mark incidence is also
regular here. At $a=0$ use $V_a=1$ and $U_\lambda=c$.
At $a>0$ on a zero write $\lambda=\lambda_\pm(a)$.
For $g=b+(a+c)\lambda$ the derivatives in $(b,c)$ are
$(1,\lambda)-(b,c)(\lambda+(a+c)\lambda')/a$.
If both vanished then $c=b\lambda$, hence by $g=0$ one
would have $c=-a^2$ and $b=-a(1-a)\lambda$. This gives
$g_b=1+3(1-a)\lambda^2/2>0$, a contradiction.

Thus (4) equals one, and the degree in (1) before halving
is two. The example persists under small perturbations
preserving the quadratic shape and nonvanishing on the
boundary of the ordered domain. It has no ends to detect,
and any test based only on products of degree-one
cohomology classes is zero on this parameter sphere.
A nonzero degree on the actual weak solutions still needs
a proof for each target under consideration.
