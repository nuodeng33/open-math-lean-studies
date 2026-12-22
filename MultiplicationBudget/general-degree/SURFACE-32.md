# Supporting surfaces and paths in a possible six-product gap at degree 32

Suppose a centered monic real polynomial of degree 32 lies outside the
closed image of six products. For general values of seven coefficients,
one can move through missing points while keeping two specified quantities
strictly above their initial values. The path either goes to infinity in a
15-dimensional projection or reaches an exceptional boundary point.
A single smooth side cannot account for the endpoint. For the three
principal charts, two transverse smooth sides cannot account for it either
when both exposed faces belong to the A closure.

The main step is a second derivative test at a maximum over a projected
gap. The parameters of the two A programs may diverge independently
near the point of contact. We match velocities at nearby exposed points,
cancel one uncontrolled coefficient there, and only then compare
curvatures at the intersection. The result gives necessary conditions for
a gap. It leaves open whether $d(6)=30$ or $32$.

## 1. Coordinates and the support theorem

Start with $1,X$, free real linear combinations and at most six nonscalar
products. Take Euclidean closures among polynomials of **exact degree 32**.
Leading scaling and input translation reduce the question to
$Y=X^{32}+\sum_{i=0}^{30}Y_iX^i$. Put
$$
 E_+=\langle X^4,X^2,X\rangle,\qquad E=\mathbb R+E_+.
$$
The [classification](../degree32/classification.md) gives three families
with open image. All start with the same four degree pairs
$1\times1,2\times2,4\times4,4\times8$. The remaining products are given below.

| Chart | Fifth | Sixth |
|---|---|---|
| A | $4\times12$ | $16\times16$ |
| B | $8\times12$ | $12\times20$ |
| C | $12\times12$ | $8\times24$ |

These families have free final readouts in $E$. Write
$\mathcal A,\mathcal B,\mathcal C$ for their closures in the remaining
27 entries, and $K_3=\mathcal A\cup\mathcal B\cup\mathcal C$. Use either
$K=\mathcal A$ or $K=K_3$. **Take each closure before fixing any
coordinates.** Throughout, reduction modulo $E$ means dropping four
coefficients after all polynomial operations. Section 8 relates $K_3$
to the full circuit closure with $E$ restored.

Let $\mathcal S=[\sqrt Y]_{\ge0}$ be the polynomial part at infinity
with leading term $X^{16}$, and $\mathcal R=Y-\mathcal S^2$. Thus
$\mathcal S_{15}=0$ and $\deg\mathcal R\le15$. Fix
$$
 I=(14,13,12,11,10,9,7),\qquad H=(\mathcal S_i)_{i\in I}
$$
outside a proper real algebraic set. Sections 3, 4 and 8 specify the
genericity requirements. The triangular square-root recursion makes
$H$ equivalent to fixing $Y_{30},\ldots,Y_{25},Y_{23}$.
Set
$$
 \begin{aligned}
 S_*&=X^{16}+\sum_{i\in I} H_iX^i,\qquad
 W_+=\langle X^8,X^6,X^5,X^4,X^3,X^2,X\rangle,\\
 S&=\mathcal S-\mathcal S_0=S_*+u,\qquad u\in W_+,\\
 t&=\mathcal R_{15}=(Y-S^2)_{15},\quad j=\mathcal R_{14}/t,\quad
 Z=(Y-S^2)/t .
 \end{aligned}
$$
Work in one quadrant $\epsilon t>0,\ \sigma j>0$ for fixed signs
$\epsilon,\sigma$. The two omitted hyperplanes in remainder coordinates
are covered by A, by the results for
[the fifteenth row](../degree32/function-field-abc/DIRECT-MF-19/README.md)
and [the fourteenth row](../degree32/function-field-abc/DIRECT-MF-19/FOURTEEN.md).
Any open gap can be tested at general $H$ in these quadrants.

The 20 coordinates $y=(u,t,Z)$ use just the twelve variable entries
$16,14,13,12,11,10,9,8,7,6,5,3$ of $Z$. Here $Z_{15}=1$, and the
inverse is $Y=S^2+tZ\bmod E$. In particular
$$
 \mathcal S_0=t Z_{16}/2,\qquad
 \mathcal R_i=t(Z_i-Z_{16}S_i)\quad (1\le i\le15).
$$
Use the linear projection
$$
 p=\Pi y=(u,t,(Z_i-H_i Z_{16})_{i\in I})
        =(u,t,(\mathcal R_i/t)_{i\in I})\in\mathbb R^{15}.
 \tag{1}
$$
Its vertical space consists of increments of $Z$ in
$\langle S,W_+\rangle\bmod E$ and has dimension five. In particular
$t,j$ are linear coordinates in both spaces.

Let $U$ be any connected component of the open complement of $K$ in
this section and quadrant. Unless specified otherwise, take all further
closures and boundaries relative to the quadrant. Write
$V=\Pi(\overline U)$. A point of $\partial U$ is **ordinary** if the
covered set $K$ locally has either of the following descriptions.

* It is one closed side of a $C^2$ hypersurface.
* It is the union of two closed sides of $C^2$ hypersurfaces meeting
  there with independent normals. The exposed part of each face, where
  the other side is absent, belongs to $\mathcal A$.

For A alone the exposed-face condition is automatic. Write $\mathcal X$
for the relative closure in $\partial U$ of the remaining points, and
$\mathcal P=\Pi\mathcal X$. Ordinary descriptions persist in a boundary
neighborhood, so every point in $\mathcal X$ lacks such a description.

**Support theorem.** If $g$ is $C^2$ near $p\in V$, has at least
fourteen strictly positive Hessian eigenvalues at $p$, and has a local
maximum on $V$ there, then $p\in\mathcal P$. This requires just one
exceptional lift of the maximum. Other lifts may be ordinary.

**Path consequence.** Put $a=\epsilon t,\ b=\sigma j$. From any
$y_0\in U$ there is a semialgebraic path in $U$ with
$a>a(y_0),\ b>b(y_0)$ after departure, either tending to a point of
$\mathcal X$ with both strict inequalities or with $\|\Pi y\|\to\infty$.
For each fixed nonzero $v\in\mathbb R_{\ge0}^2$, outside finitely many
levels of $v_2a-v_1b$ one can instead impose
$(a,b)=(a(y_0),b(y_0))+r v$ with $r>0$ after departure and at any
finite endpoint. This includes paths at fixed $t$ or fixed $j$. The
path need not move monotonically. Section 8 proves the corresponding
path statement for points missing from the full six-product closure.

## 2. From multiplication gates to the A controls

We give the reductions needed from the
[ordered chart formulas](../degree32/function-field-abc/J44P/README.md).
Write the reduced octic and degree-twelve generator as
$$
 \begin{aligned}
 D&=X^8+A X^6+B X^5+\chi X^3,\\
 T&=X^{12}+dX^{10}+fX^9+G X^7+t_6X^6+t_5X^5+t_3X^3,\\
 G&=\chi+Af+Bd-2AB .
 \end{aligned}
$$
Indeed a monic quartic with cubic coefficient $c$ gives successive
subleading coefficients $2c,3c$ in the octic and the twelve, and $8c$
in the final output in all three families. Centering forces $c=0$,
so the first two gates supply $E$. Reduce each new generator by earlier
ones. Multiplying an octic by a quartic with quadratic and linear
coefficients $d-A,f-B$ gives the displayed seventh coefficient.

In A the mean $M$ and half difference $N$ of the last two factors give
$$
 \begin{aligned}
 Y&=M^2-N^2+r_*T+s_*D\bmod E,\\
 M&=(T+\omega D)(X^4+a_0X^2+b_0X)+\alpha T+W,
      \qquad W\in\mathbb R+W_+,\\
 N&\in\langle T,D,E_+\rangle .
 \end{aligned} \tag{2}
$$
Shifting the mean absorbs the linear readout of the fifth product.
Removing the constant from $N$ changes only available readouts.
For B and C write $D'=D+e_D$ with $e_D\in E$, let $M$ now denote
$T$ plus an arbitrary member of $\langle D,E\rangle$, and put
$N=q'D'+n'$. The formulas are
$$
 \begin{array}{ll}
 \mathrm B& Y=D'(M^2-N^2)+F(M+N)+\beta D',\quad F,n'\in E,\\
 \mathrm C& Y=D'(M^2-N^2+\gamma D'+F)+\beta M,\quad F\in E,\ n'\in E_+ ,
 \end{array} \tag{3}
$$
again modulo $E$. In B one can absorb the readout of the fifth product
in the last degree-twelve factor. In the other factor, additions of
$T,D'$ to the fifth product $D'(T+sD'+e)$ with $e\in E$ are absorbed
by constant shifts of its factors and a correction in $E$. The residual
$T$ readout is absorbed by $F,\beta$. In C first absorb the fifth
readout by shifting the octic. Constant shifts of the two twelves
then absorb the $T$ term inside the parentheses and remove the independent
constant of $n'$. The remaining shifts inside belong to $\langle D',E\rangle$
and the final $T$ readout can use $M$.

Conversely the [A gate construction](../degree32/function-field-abc/J14/README.md)
and [B and C gate constructions](../degree32/function-field-abc/J15/README.md)
realize these charts on dense open parameter sets. For example the
third product can use factors
$X^4+(A/2\pm1)X^2+(B/2\pm(AB/4-\chi/2))X$, followed by a correction
in $E$. For $L=X^4+kX^2+lX$, the directions $X^4L,X^2L,XL$ modulo
$\langle D,E\rangle$ span the needed rows $6,5,3$ when
$\chi-Al-Bk+2kl\ne0$, by a three-row determinant. Adding the
corresponding corrections to the factor multiplying $L$ gives the
fourth gate and, in A, the fifth. In B the last product is
$(D'(M-N)+F)(M+N)$, and in C the fifth product is $(M-N)(M+N)$.
Thus the polynomial formulas can be used everywhere in closure.
Each chart has 27 scalar parameters.

At $t\ne0$ in (2) we must have $N_{12}\ne0$. Otherwise $N^2$ has
degree at most 16 with row 15 zero, $M-S$ is constant, and $t=0$.
Choose the sign with $N_{12}>0$. Define
$$
 n=N/\sqrt{|t|}=\nu+\ell,\qquad
 \nu=q(T+\theta D),\quad q>0,\quad
 \ell\in E_+,\quad L=\langle T,D\rangle .
$$
The seven entries of $M$ at $I$ agree with $H$. This follows by comparing
$M^2$ with $Y$ above row 24 and at row 23, since $(N^2)_{23}=0$.
For fixed $H$ there are six shape parameters
$(a_0,b_0,A,B,\omega,\theta)$. Successive comparisons in (2) give
$$
 \begin{aligned}
 d&=H_{14}-a_0,\qquad f=H_{13}-b_0,\qquad
 G=H_{11}-db_0-fa_0,\\
 \chi&=G-Af-Bd+2AB,\qquad \alpha=H_{12}-\omega-da_0,\\
 t_6&=H_{10}-\omega(A+a_0)-fb_0-\alpha d,\\
 t_5&=H_9-\omega(B+b_0)-a_0G-\alpha f,\\
 t_3&=H_7-\omega\chi-b_0(t_6+\omega A)-a_0(t_5+\omega B)-\alpha G .
 \end{aligned}
$$

Let $\operatorname{res}$ take the coefficient of $X^{-1}$ at infinity.
Writing $h=(M-S)/t$ and $J=(r_*T+s_*D)/t$ gives
$$
 \begin{aligned}
 -\epsilon\operatorname{res}(\nu^2/S_*)&=1,\qquad
 h=h_0+\frac{\epsilon}{2}[\nu^2/S_*]_{>0}\in\mathbb R+W_+,\\
 Z&=2Sh+t h^2-\epsilon n^2+J\bmod E .
 \end{aligned} \tag{4}
$$
Indeed $h$ has degree at most eight with row seven zero. The terms
$uh,h^2,\nu\ell,\ell^2,J$ have degree at most 16 with row 15 zero,
so division by the centered $S_*$ gives neither a strictly positive
part nor a residue from them. The positive part and residue of $Z/S_*$
are zero and one, respectively. This proves (4), including the unique
positive choice of $q$ for an allowed shape and sign. Conversely (4)
forces $\deg Z\le16,\ Z_{15}=1$ and recovers (2) with $M=S+t h$.
Thus the fourteen controls
$$
       u\in W_+,\quad t,\quad \ell\in E_+,\quad J\in L,\quad h_0
$$
of dimensions $7,1,3,2,1$ vary freely with $\epsilon t>0$. We restrict
to $\sigma j>0$ on the target whenever needed.

## 3. Compactness and finite A data

We use the following three existing estimates. They concern approaches
in the full coefficient space, with all 27 entries allowed to vary.

**Properness on the missing side.** The
[five-coordinate exterior theorem, §1](../degree32/function-field-abc/FIVE-EXTERIOR-15/README.md)
is uniform on compact sets of
$$
 \Xi=(\mathcal S_{14},\ldots,\mathcal S_1,\mathcal R_{15},\ldots,
             \mathcal R_9,\mathcal R_7)
$$
where $H_{13}(H_{11}-3H_{14}H_{13}/4)A_9t\ne0$, with
$A_9=-2[v^9]\sqrt{v^{16}\mathcal S(1/v)}$. This coefficient only uses
$H$, since the term of order eight cannot combine with an order-one
term to give order nine. On such a compact set the five remaining
entries $\mathcal S_0,\mathcal R_8,\mathcal R_6,\mathcal R_5,\mathcal R_3$
are uniformly bounded outside $\mathcal A$. Since $K$ contains
$\mathcal A$, this applies to $U$. Over a compact set of $p$ inside the
quadrant, thicken that set slightly to obtain the same bound on
$\overline U$. The recovery formulas in §1 then bound $y$. Hence $\Pi$
is proper on $\overline U$, $V=\overline{\Pi U}$, and $V,\mathcal P$
are relatively closed. No bound at $t=0$ is used.

**Finite A data.** For each sign $\epsilon$ take the closure of
$(H,\nu,L)$ from §2, keeping $\nu$ finite and $L$ in the Grassmannian
of two-planes in
$\langle X^{12},X^{10},X^9,X^8,X^7,X^6,X^5,X^3\rangle$.
Call $(\nu,L)$ at a given $H$ a finite mark. This semialgebraic
family has dimension at most $7+6=13$, so its fibers have dimension
at most six for general $H$. Here and below, a semialgebraic exception
of dimension below seven in $H$ lies in a proper algebraic set.

At a finite mark $\nu\in L$, $q=\nu_{12}\ge0$ and (4) persists.
The residue forces $\deg\nu\in\{8,9,10,12\}$, and $\nu_7\ne0$ if
$\deg\nu=8$. The limiting plane contains a unit limit of normalized
octics $D$ supported on $8,6,5,3$. This vector is independent of
$\nu$ even in degree eight. In particular $\deg J\le\deg\nu$ for
$J\in L$. All fourteen controls in (4) remain available in
$\mathcal A$. Along an approximating sequence of marks project $J$
orthogonally to the approaching planes and keep the other controls
fixed. The approximating $H$ may vary.

Conversely, an approach in (2) with bounded $N$ to a point in this
quadrant gives a finite mark and controls. Extract limits of $\nu,\ell,L$.
The positive part of $h$ stays bounded by (4), row 16 determines $h_0$
with coefficient two, and (4) then bounds $J$ as a vector. Its individual
coefficients in an approaching basis need no bound.

By the [boundedness theorem for 22 entries](../degree32/function-field-abc/GLOBAL-MF-15/AUDIT.md),
$N$ stays bounded along every such approach at general $\Xi$.
For $t\ne0$ the change $\Xi\leftrightarrow(H,p)$ is rationally
invertible. After clearing denominators and excluding the $H$ for
which the exceptional polynomial vanishes identically in $p$, a
proper algebraic set $\Sigma\subset\mathbb R^{15}$ contains the
projections of **all** A points without finite marks. This argument
uses generality of the 22 entries only off $\Sigma$.

**Bounds on the leading entries.** The
[uniform estimates for actual sequences, §§2–3](../degree32/function-field-abc/DIRECT-MF-19/WALLS.md)
use general $H$ and $\mathcal R_{15}\mathcal R_{14}\ne0$. For
$B_0=\max(|a_0|^{1/2},|b_0|^{1/3})\to\infty$ they give
$N_{12}^2=O(B_0^{-3})$, including the exceptional small-scale branch.
For bounded $B_0$, §3 item 1 there rules out $N_{12}^2\to\infty$.
We use these statements for converging target sequences independently
of the generic-plane conclusion of that reference. Locally $|t|$ is
bounded above and away from zero. Thus $q$ stays bounded. Whenever
$q$ is bounded below by a positive constant, $a_0,b_0$ are bounded
and so are
$$
 \begin{aligned}
 \nu_{10}&=q(H_{14}-a_0),& \nu_9&=q(H_{13}-b_0),\\
 h_6&=\epsilon(2q\nu_{10}-H_{14}q^2)/2,&
 h_5&=\epsilon(2q\nu_9-H_{13}q^2)/2 .
 \end{aligned} \tag{5}
$$
The last two identities follow by division in (4). The bounds pass
to sequences of finite marked realizations by approximating the $i$th
one in target coordinates and in the indicated entries within $1/i$.
No compactness of the entire sequence of marks is required.

## 4. Curvature on smooth exposed faces

For a normal covector $\lambda$ to a $C^2$ hypersurface, denote by
$\mathrm{II}_\lambda(z)$ the value of $\lambda$ on the acceleration
of a surface curve with velocity $z$. This quadratic form depends
only on the velocity. Let $m$ be the restriction of $\lambda$ to $Z$
increments, extended by zero on $E$ and row 15.

### Affine planes in the closed images

The following planes all use the coordinates $y$ of §1. We take
their portions in the quadrant.

* In A, fix the six shape parameters and $\ell,h_0$ in (4). Varying
  $u,t,J$ gives an affine ten-plane. The two $J$ columns have distinct
  pivots 12 and 8 in the original basis.
* In A, fix the shape and $u,t,\ell$. Varying $h_0,J$ gives an affine
  three-plane since the square of an increment of $h_0$ is discarded
  in $E$. Its directions are $S+t h,T,D$. The first and last are
  vertical, so the projection rank is at most one.
* In B, vary $F,\beta$ in (3). In C, vary $F,\gamma$. This gives the
  respective five-dimensional direction spaces
  $$
      \langle (M+N)E,D'\rangle,\qquad
      \langle D'E,(D')^2\rangle
  $$
  in the original coefficients. Their pivots are $16,14,13,12,8$
  and $12,10,9,8,16$. All directions have degree at most 16 and row
  15 zero, so $S,t$ remain fixed and the change of $Z$ is linear.
  These five free directions suffice for the single-side argument.

Record each plane by the orthogonal projector onto its direction
space and the intercept nearest the origin. Take closure together
with $H$ from the original parameters. Projector rank persists and the
upper bound on projection rank for the A three-plane also persists.
If outputs converge in the quadrant, the intercepts are bounded by
the norms of the outputs. Compactness of the direction projectors
therefore gives a limiting plane through every point of the corresponding
chart closure. Conversely any point on such a plane inside the quadrant
is covered, by projecting it onto approximating planes. The open sign
conditions hold eventually.

For each family the plane and $H$ depend only on the parameters left
after removing the indicated free controls. This gives the following
counts. The last column is the lower bound on the fiber dimension
when selecting data on a 19-dimensional patch of an exposed face.

| Selected data | Dimension including $H$ | At general $H$ | Fiber on the face |
|---|---:|---:|---:|
| A ten-plane | $\le17$ | $\le10$ | $\ge9$ |
| B or C five-plane | $\le22$ | $\le15$ | $\ge4$ |
| A three-plane | $\le24$ | $\le17$ | $\ge2$ |
| Finite A mark $(\nu,L)$ | $\le13$ | $\le6$ | $\ge13$ |

To justify the last column, work in small balls on which the covered
set is a single side. Its boundary there is semialgebraic. Select
available data semialgebraically and partition into smooth pieces of
constant selection rank, fixing the chart on each piece. The
full-dimensional pieces suffice on a dense open subset. The
constant-rank theorem gives the claimed fibers.

For a selected plane the whole direction space is tangent to the wall
since the plane lies locally in the covered side and allows two-sided
motions. A curve in a selection fiber lies on the wall and in this
fixed plane. Its acceleration is killed by the wall normal. Thus
$\mathrm{II}_\lambda$ vanishes on the entire fiber tangent space.
The first two rows give at least **four** such dimensions at a single
smooth side, even if the chart changes. The third row gives a nonzero
**vertical** direction of zero curvature on an exposed A face, by
intersecting a space of dimension at least two with the kernel of a
map of rank at most one. Both conclusions pass to every point of the
respective patches and their limits on the $C^2$ hypersurfaces by
compactness of subspaces and continuity of the forms.

### Finite control velocities on an A face

On a dense open subset of each exposed A patch one of the following
holds.

1. The full five-dimensional vertical space is tangent and the second
   form vanishes on it.
2. A finite marked realization has a 13-dimensional control subspace
   $C'$ mapped injectively into the tangent space by the derivative
   of (4). For a velocity in $C'$ let $w=\dot h_0$ and $b'=\dot\ell$.
   Its image $z$ and the wall curvature are
   $$
    \begin{aligned}
    z&=(\dot u,\dot t,\,
       2h\dot u+\dot t h^2-2\epsilon n b'+\dot J+2w(S+t h)),\\
    \mathrm{II}_\lambda(z)
       &=4w\,m(\dot u-\dot t S/t)-2\epsilon m((b')^2).
    \end{aligned} \tag{6}
   $$

Indeed on the relative interior of the inverse image of $\Sigma$,
the projection has rank 14 on dense constant-rank pieces. Its image
has dimension at most 14 and its kernel has dimension at most five.
The fibers are open in the vertical affine spaces, giving case 1.
On the open complement of the inverse image, select the finite mark
**and its controls** smoothly on dense pieces. Take a fiber of the
mark selection alone. Its dimension is at least 13 by the last row
of the table. Differentiating the selected controls on that fiber
gives a right inverse to the derivative of (4) on the fiber tangent.
Choose a 13-dimensional subspace of this lift for $C'$.

All fourteen control derivatives are tangent by two-sided variation
within the covered set, in particular $m(S+t h)=0$. Differentiating
twice along a fiber curve kills the control acceleration against
$\lambda$. The remaining terms are
$4w\,m(\dot u+\dot t h)-2\epsilon m((b')^2)$ since pure constants
drop out. Substitution of $m(h)=-m(S)/t$ proves (6). This argument
requires injectivity only at the selected points.

## 5. A maximum near a transverse pair

Suppose $p$ is as in the theorem. Subtract a small positive multiple
of $\|\xi-p\|^2$ from $g(\xi)$ to make its maximum strict. On a small
closed ball about $p$ the new Hessian is uniformly positive on a fixed
14-dimensional subspace $P$. By properness, we can maximize
$$
             G_\eta(y)=g(\Pi y)+\eta\|y\|^2,\qquad \eta\downarrow0,
 \tag{7}
$$
on the part of $\overline U$ over that ball. A subsequence of maximizers
$y_\eta$ converges to a point over $p$ by strictness and compactness.
The ball constraint is then inactive.

We show that this limit must be exceptional. The proof is local and
also applies to the component closures in §7 when the extra threshold
inequalities are inactive. We record a second version for use there.
One may impose **one affine level** $\mathcal L(\Pi y)=\mathrm{constant}$
if the Hessian of $g$ is positive definite in all 15 coordinates and
the level is transverse to the wall or common intersection at an
ordinary limit. In this version we impose the level equation on
velocities in place of the condition $\Pi z\in P$.

An interior maximum is impossible because the Hessian in (7) is
strictly positive on a subspace of codimension at most one. At a single
smooth side, the local missing side is connected and its closure is
available to the maximization. The wall has four directions spanning
a subspace of zero second form by §4. Imposing the one linear condition
still leaves a nonzero velocity. A wall curve with that velocity gives
a strictly positive second derivative of (7), a contradiction. In the
level version use a curve in the wall within the level. The extra
normal multiple of $d\mathcal L$ contributes no acceleration since
the level is affine.

Now suppose the limit has the transverse double description. Nearby
maximizers must lie on the intersection, since points off it are
interior or on single sides. The two wall equations are local coordinates
and the missing quadrant is connected, so the common intersection
lies locally in the closure being tested. In the level version include
$\mathcal L$ as a third local coordinate. These connectedness claims
use a sufficiently small coordinate box meeting the selected component.

At $y_\eta$ decompose $dG_\eta=\lambda_1+\lambda_2$ into multiples of
the two unit normals, adding a multiple of $d\mathcal L$ in the level
version. The coefficients stay bounded by independence at the limit.
For every common tangent $z$ (in the level when imposed), differentiating
along the intersection gives
$$
 0\ge D^2g(\Pi z,\Pi z)+2\eta\|z\|^2
          +\mathrm{II}_{\lambda_1}(z)+\mathrm{II}_{\lambda_2}(z).
 \tag{8}
$$
If case 1 of §4 approaches $y_\eta$ on either exposed patch, that
hypersurface has all five vertical directions of zero curvature there
by continuity. The other has a nonzero vertical direction of zero
curvature by the three-plane argument. This common vertical direction
contradicts (8), including in the level version.

For each fixed $\eta$ choose points $y_1,y_2$ of the respective exposed
patches in case 2 of §4 arbitrarily close to $y_\eta$. Transport the
normal multipliers using continuous local unit normals. Require the
positions, normals and scalar second forms to differ from the respective
data at $y_\eta$ by at most $\eta^2$, extending each form by orthogonal
projection onto its tangent space. These choices concern the surfaces
only. The selected control velocities can be arbitrarily large.

Let $z$ be a **unit target velocity** common to (6) at the two chosen
points, with $\Pi z\in P$ or, in the level version, $d\mathcal L(z)=0$.
Here we also denote the pullback of $\mathcal L$ by $\mathcal L$.
Projection to the actual common tangent at $y_\eta$, within the level
if imposed, changes $z$ by $O(\eta^2)$ by transversality. Apply (8)
there and compare bounded forms on unit velocities. For some $c>0$
and $\rho=\|\Pi z\|$ this gives
$$
 0\ge c\rho^2+2\eta
   +\mathrm{II}_{\lambda_1,y_1}(z)+\mathrm{II}_{\lambda_2,y_2}(z)
   -O(\eta^2).
 \tag{9}
$$
Write $S_i,t_i$ for the data at $y_i$ and $m_i$ for the transported
normal covectors restricted to $Z$. With $S_\eta$ taken at $y_\eta$,
$$
 \begin{aligned}
 m_1+m_2&=O(\eta)\quad\text{on }\langle S_\eta,W_+\rangle\bmod E,\\
 m_1(D_1)+m_2(D_2)&=O(\eta\rho),\qquad
 D_i=\dot u-\dot t S_i/t_i .
 \end{aligned} \tag{10}
$$
Indeed the projected part of the gradient in (7) and any affine-level
term vanish vertically, leaving only the norm perturbation. Each
$D_i$ differs from $\dot u-\dot t S_\eta/t_\eta$ by $O(\eta^2\rho)$,
since $\dot u,\dot t$ are part of $\Pi z$. The $m_i$ are bounded
independently of the selected marks.

### Matching velocities in two regimes

On $C'_1\oplus C'_2$ in (6) equality of target velocities uses at
most 20 equations on 26 variables. In either regime below impose four
more linear conditions. There remain at least two dimensions of
**target** velocities, since the two control derivatives on $C'_i$
are injective before any limit is taken. Thus one further linear
condition suffices for the choice of a unit $z$ used in (9), even
if $\rho=0$.

Write $b_i=\dot\ell_i$ and $\alpha_i=h_{i,8}=\epsilon q_i^2/2$.
By §3 pass to a subsequence on which both $q_i\ge0$ have finite limits.

**Both $q_i\to0$.** Set $(b_i)_4=(b_i)_2=0$ on each side. Then
$b_i^2\in E$ and row 16 of (6) gives
$$
 w_i=z_{16}/2-\alpha_i\dot u_8-\alpha_i^2\dot t/2 .
$$
Here $z_r$ denotes the row $r$ of the $Z$ velocity. The $w_i$ are
bounded and
$$
 |w_1-w_2|\le
 \big(|\alpha_1-\alpha_2|+|\alpha_1^2-\alpha_2^2|/2\big)\rho.
$$
By (6) and (10) the sum of the second forms is
$O(\eta\rho)+o(\rho^2)$, with the latter bounded by a vanishing
coefficient times $\rho^2$. Absorb that term in $c\rho^2$ and
complete the square. Inequality (9) would give $0\ge2\eta-O(\eta^2)$.

**One leading coefficient stays positive.** Label it $q_2$ and
assume $q_2\ge c_0>0$. Write $m_{i,r}=m_i(X^r)$. The four conditions
are
$$
 w_1=w_2=w,\quad
 (b_1)_4=-(b_2)_4=x,\quad (b_1)_2=-(b_2)_2=l,\quad
 m_{1,5}x+m_{1,3}l=0 .
 \tag{11}
$$
The last equation may be identically zero. Put $c_i=(b_i)_1$.
Subtracting the two row-16 equations gives
$$
 2\epsilon(q_1+q_2)x=
 2(\alpha_1-\alpha_2)\dot u_8+(\alpha_1^2-\alpha_2^2)\dot t .
$$
Consequently $x=O(\rho)$ and $w=z_{16}/2+O(\rho)$. On the second
side rows 14 and 13 read
$$
 \begin{aligned}
 z_{14}-2wH_{14}
  &=2\alpha_2\dot u_6+2h_{2,6}\dot u_8+2\alpha_2 h_{2,6}\dot t
                        +2\epsilon(q_2l+\nu_{2,10}x),\\
 z_{13}-2wH_{13}
  &=2\alpha_2\dot u_5+2h_{2,5}\dot u_8+2\alpha_2 h_{2,5}\dot t
                        -2\epsilon(q_2c_2-\nu_{2,9}x).
 \end{aligned}
$$
The left sides are $O(\rho)$ by (1). The four bounds (5) and
$q_2\ge c_0$ give $l,c_2=O(\rho)$. There is no estimate on $c_1$.

Set $m=m_1+m_2$ and $m_r=m(X^r)$. Only four rows survive in the
pairing of the squares. Equation (11) gives the exact cancellation
$$
 \begin{aligned}
 m_1(b_1^2)+m_2(b_2^2)
 &=m_8x^2+2m_6xl+2(m_{1,5}x+m_{1,3}l)c_1
                     -2(m_{2,5}x+m_{2,3}l)c_2\\
 &=m_8x^2+2m_6xl-2(m_5x+m_3l)c_2=O(\eta\rho^2).
 \end{aligned}
$$
The uncontrolled term cancels at the nearby data themselves.
By (10) the $w$ terms sum to $O(\eta\rho)$. Once more (9) implies
$0\ge2\eta-O(\eta^2)$. This rules out every ordinary limiting
maximum, proving the support theorem and the stated local level
version.

## 6. Convex hull consequences

Let $L'$ be any affine hyperplane in the 15 coordinates, and let
$Q\subset L'$ be a closed ball compactly inside the quadrant. Then
$$
 V\cap Q\ \subseteq\
 \operatorname{conv}\big((\mathcal P\cap Q)\cup(V\cap\partial_{L'}Q)\big).
 \tag{12}
$$
Indeed for any linear functional $\ell'$ maximize
$\ell'(p)+\delta\|p\|^2-M\operatorname{dist}(p,L')^2$ on $V$ in a
small closed cylinder over $Q$. Its Hessian is positive along $L'$.
If $V\cap Q$ is nonempty, the end caps are excluded for large $M$.
Every maximum is on the lateral boundary or in $\mathcal P$.
Send $M\to\infty$ and then $\delta\downarrow0$. Compactness of the
witness sets and separation give (12). Each compact connected
component of $V\cap L'$ has the same convex hull as its intersection
with $\mathcal P$. Use a compact isolating neighborhood in $L'$
in place of $Q$, possible by relative closedness and finiteness of
semialgebraic components. If this component contains a relatively open
patch of $L'$, its exceptional witnesses must include at least fifteen
affinely independent points, since they span $L'$.

For a closed bounded ball $Q$ in the full 15-space, allow crossing
the axes and take **absolute** closures $\widehat V,\widehat{\mathcal P}$
there. Define $P_*(p)=(p,tj)$. Then
$$
 P_*(\widehat V\cap Q)\subseteq
 \operatorname{conv}P_*\big(
  (\widehat{\mathcal P}\cap Q)\cup(\widehat V\cap\partial Q)
        \cup(\widehat V\cap Q\cap\{tj=0\})\big).
 \tag{13}
$$
Maximize $\ell'(p)+c' tj+\delta\|p\|^2$ on $\widehat V\cap Q$.
For $\delta>0$ the Hessian has at least fourteen positive eigenvalues
since $tj$ has only one positive and one negative Hessian eigenvalue.
Every maximum belongs to the displayed witness set. Let
$\delta\downarrow0$ and separate in dimension 16. By Carathéodory,
at most seventeen witnesses suffice to preserve all fifteen entries
and $\mathcal R_{14}=tj$ simultaneously.

In particular for any $p\in V$, either some point in $\mathcal P$ has
$|\mathcal R_{14}|$ at least that large, or at every positive radius
about $p$ a point of $V$ on that sphere has at least that value.
Apply (13) to the signed last coordinate $\epsilon\sigma tj$.
Positive values exclude the axes. Thus for bounded nonempty $V$ the
largest $|\mathcal R_{14}|$ is attained on $\mathcal P$, even if the
absolute closure meets both axes.

## 7. Paths in the open complement

For any $a_*,b_*>0$ let $D$ be a component of
$U\cap\{a>a_*,\ b>b_*\}$. If $\Pi D$ is bounded, $\overline D$ is
compact by properness since $a,b$ are bounded below away from zero.
Then
$$
                f=(a-a_*)(b-b_*)
$$
attains a positive maximum there, and vanishes on the new threshold
faces. For sufficiently small fixed $\delta>0$ all maxima of
$g=f+\delta\|p\|^2$ on $\overline D$ satisfy both strict inequalities
by comparison with a point of $D$. Maximize (7) there and let
$\eta\downarrow0$. The Hessian of $g$ has at least fourteen positive
eigenvalues. At an ordinary limit the thresholds are inactive and the
local missing side or quadrant belongs to $D$ by connectedness, so
§5 excludes that limit. Thus a maximum of $g$ is attained on
$\mathcal X\cap\overline D$. Letting $\delta\downarrow0$ gives the
same assertion for $f$, still with both inequalities strict.

Now take the thresholds to be the initial values at $y_0\in U$.
A short segment increasing both coordinates enters such a $D$ by
openness. In the bounded case apply semialgebraic curve selection at
the exceptional maximizing point. If $\Pi D$ is unbounded, apply
curve selection to the graph of
$y\mapsto(y/\sqrt{1+\|y\|^2},1/\sqrt{1+\|\Pi y\|^2})$ in its bounded
target, approaching a limit with last coordinate zero. The first
component is invertible on the open unit ball. In either case join
the selected arc to the initial segment inside $D$, using semialgebraic
path connectedness. This proves the simultaneous strict inequalities
along a path of missing points up to its possible boundary endpoint.

### One prescribed affine relation

Fix $v=(v_1,v_2)\ne0$ with both coordinates nonnegative, and put
$$
             \mathcal L=v_2a-v_1b,\qquad s=v_1a+v_2b.
$$
Stratify $\partial U$ into finitely many smooth semialgebraic pieces.
Exclude the critical values of $\mathcal L$ on each piece. There are
only finitely many since the critical locus is semialgebraic with
finitely many connected components, and $\mathcal L$ is constant on
each by piecewise smooth path connectedness. At an ordinary point
of any remaining level, the differential on the wall tangent, or on
the common tangent at a pair, is nonzero. Indeed every two-sided
curve of the stratum through a pair is tangent to both hypersurfaces.
The two inequalities defining the closed missing quadrant hold along
the curve and are equalities at its center.

In $\mathcal L=\mathcal L(y_0)$ enter a component $D$ of
$U\cap\{s>s(y_0)\}$ in that level by a short segment in direction $v$
in the $(a,b)$ coordinates. Along it and throughout $D$,
$$
 (a,b)=(a(y_0),b(y_0))+r v,\qquad
 r=(s-s(y_0))/\|v\|^2>0 .
$$
If $\Pi D$ is bounded the closure is compact as before. Use
$g=s+\delta\|p\|^2$ with $\delta>0$ small so the maxima still have
$s>s(y_0)$. Its Hessian is positive definite, so the affine-level
version of §5 applies to (7). A limiting maximum is exceptional.
Curve selection and connection within $D$ finish both alternatives
as above. The finite set of excluded levels can depend on $H,U,v$.
Taking $v=(0,1)$ fixes $t$, while $v=(1,0)$ fixes $j$. These give
separate paths for a start avoiding both finite exceptional lists.
In particular if $V$ is bounded and nonempty, $\mathcal P$ meets every
level of $\mathcal L$ met by $\Pi U$ except possibly a finite set. Thus
$\mathcal P$ cannot be finite.

## 8. Avoiding every six-product history

Let $\mathcal F$ be the full closed circuit image in the centered
monic space of dimension 31. Let $N_{\rm thin}$ be the union of the
closures of the remaining histories from the
[classification](../degree32/classification.md). We have
$$
 K_3\times E\subseteq\mathcal F
       \subseteq(K_3\times E)\cup N_{\rm thin},\qquad
 \dim N_{\rm thin}\le30,\qquad
 \overline{\operatorname{int}\mathcal F}=K_3\times E .
 \tag{14}
$$
Indeed the other histories have dimension at most 32 in the
33-dimensional coefficient space. Leading scaling and input translation
preserve their degree histories. On the exact-degree locus these two
parameters split off as a product with the centered monic slice.
Finite union and Euclidean closure preserve the dimension bound.
The three principal families have the four free readouts by §2.
Each has a full-rank point by the classification, so its regular
parameters are dense and give open image locally. Normalization
preserves this openness on the slice. This puts $K_3\times E$ in
the closure of the interior. The other inclusion follows from the
nowhere-density of $N_{\rm thin}$.

Thus the two tests for existence of an open gap agree. Equation (14)
still allows individual outputs of thin histories outside $K_3\times E$.
For paths that avoid even those outputs, exclude also the proper
algebraic exception in $H$ for which $(N_{\rm thin})_H$ can have
dimension above 23. It is now nowhere dense in the 24-dimensional
section with the four readouts restored. Keep the full-space closure
convention when taking these sections.

Start outside $\mathcal F_H$ and forget the four readout coefficients
to obtain a point of the complement of $(K_3)_H$. Apply §7 for $K_3$
and restore the **initial four coefficients constantly**. Stop at the
first hit of the closed set $\mathcal F_H$, if any. A hit has strictly
positive time, and until then the path stays in its original full
missing component with the claimed strict inequalities and any
prescribed level. A finite original endpoint necessarily gives a hit
by (14). Without a hit the projection escapes to infinity.

Use the ordinary descriptions of §1 now in 24 dimensions, requiring
$\mathcal A_H\times E$ on the two exposed faces. An early hit over
the open complement of $(K_3)_H$ is exceptional, since locally
$\mathcal F_H$ is contained in the nowhere dense thin set. At a hit
at the original exceptional endpoint suppose an ordinary description
held. Such a covered set is locally the closure of its interior.
By (14) and nowhere-density we would have
$\mathcal F_H=(K_3)_H\times E$ locally. Its smooth boundary normals
annihilate the readout directions by product invariance. At a pair
this holds on each exposed face and then at the intersection by
continuity. Restricting to the constant-readout slice therefore
preserves a nonzero normal or two independent normals, respectively.
Exposed A membership descends as well. This would give an ordinary
description at the original endpoint, a contradiction.

This proves the path consequence for the full closure, allowing an
earlier exceptional hit. The properness and support theorem in §§3–5
concern the 20-dimensional chart section. Restoring unbounded free
readouts does not give properness of the projection on the full
24-dimensional section.

## 9. Exact algebra checks

Run the three scripts from this directory with assertions enabled.
The [recorded output](surface-32-replay.txt) used Python 3.12 and
python-flint 0.9.0.

~~~sh
python -B a_pressure6.py
python -B bc_affine6.py
python -B a_pair6.py
~~~

* [The A calculation](a_pressure6.py) checks (2) and (4) by recovering
  the square root, differentiates by exact second-order series and tests
  the two affine families on 50 rational inputs. It uses $k=\epsilon q^2$
  and a rescaled $\ell=q b'$ to work over the rationals.
* [The B and C calculation](bc_affine6.py) verifies the five directions,
  their rank, and the affine change in physical coordinates in 100
  rational tests for each chart.
* [The matching calculation](a_pair6.py) forms the derivatives in (6)
  with both signs and all four possible degrees of $\nu$. It checks
  (5), the row eliminations and the cancellation in (11). The two
  regimes give 128 and 32 synthetic pairs, with 600 and 96 matched
  velocities, respectively. The synthetic profiles test identities
  without asserting that any of them gives an actual boundary contact.

The argument is classical. These finite checks supplement the proof.
They do not certify the imported asymptotic estimates or constitute
a Lean verification of the support theorem.
