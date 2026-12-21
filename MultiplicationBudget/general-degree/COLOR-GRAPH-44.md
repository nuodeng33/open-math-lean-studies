# Separating the real projected roots on a positive weak surface

Use [REAL-MARK-WINDING](REAL-MARK-WINDING.md) and [MARK-CUTS-44](MARK-CUTS-44.md) on the region
$h\ne0,\ \delta>0$. The weak target is fixed and general
unless expressly discussing arbitrary pencils. The criterion
below retains the global real incidence of **one** projected
root over the weak surface. An interior collision of any
number of projected roots is allowed. It does not require all
roots to be real, simple, continued individually, or finite
in any particular elimination by a sextic.

**Result.** On a compact connected weak surface patch $K$,
choose a finite partition of the compact candidate set (2)
into relatively open and closed pieces, called colors.
Identify all colors incident with the virtual position.
Each ordinary boundary marking has a color and a sign.
Record those events in order as steps along the corresponding
axes of an integer lattice. If there is no genuine pair of
distinct colors in $K$, every contractible loop in $K$ has
a freely reducible word of signed steps, in the sense of §3.
For every ordered pair of colors the algebraic area of the
projected boundary walk counts genuine pairs of those colors
with signs. This gives an unsigned lower bound even when every
sum over individual levels of the usual scalar degree vanishes.

Section 4 gives sufficient conditions for splitting the colors
using two linear equations in two unknowns. Section 5 proves
that the extra test can see a crossing when the ordinary total
at each nonzero level is zero, already on a two-dimensional
family of genuine quadratic pencil data. That example is on
the universal pencil space. This note has no assertion that
a given target must admit a patch with a nonzero count.

[A second degree on a triangle of positions](ORDERED-DEGREE-44.md)
also counts pairs within one piece.

## 1. A compact incidence, including the virtual position

Write $P\in K$ for a weak datum. Use the six-vector
$(p,a,b,c,d,e)$ at trial position $\lambda$ in the notation of
REAL-MARK-WINDING, and
$p=(\lambda+a_0)^2+\delta$. Normalize the five remaining
coordinates by
$$
 w=(a,b)/(2p),\quad z=(c,d,e)/p,\quad
 t=(\lambda+a_0)/\sqrt{\delta},\qquad
 x=\frac{(t^2-1,-2t)}{1+t^2}.
$$
Increasing finite position gives the counterclockwise
orientation of the unit circle. The virtual position
$\lambda=\infty$ is $r=(1,0)$ in the circle coordinates.
Since the six entries are quadratic in position, $w,z$ are
affine in $x$ and extend uniquely to the closed unit disk $D$.
At each $P$, with $k=(U,D_{\rm head})$, put
$$
 \begin{split}
 Q_P(B,\xi)&=(\xi,\,2B\xi-kB^2,\,2\xi_1\xi_2-hB^2),
                       \qquad \xi=(\xi_1,\xi_2),\\
 R_P(x,B,\xi)&=(w(x),z(x))-Q_P(B,\xi).                             \tag{1}
 \end{split}
$$
These are the square equations with the first difference
normalized to one. In particular the value at $r$ is always
a square, irrespective of the actual marking test at infinity.
The candidate set is
$$
 \mathcal Z=\{(P,x,B,\xi):P\in K,\ x\in D,\ R_P(x,B,\xi)=0\}.        \tag{2}
$$
It is compact. Indeed $\xi=w$ is bounded and the last equation
bounds $B^2$ by the lower bound on $|h|$. When $K$ is
semialgebraic, so is (2), with only finitely many connected
components.

This is the definite part, with its rank-one boundary, of the
three projective quadrics obtained from the square image and the three pencil coefficients
at ordinary planes. In projective coordinates the three equations
come from projecting a square modulo the span of these coefficients.
Indeed every positive semidefinite nonzero coefficient matrix
can be scaled so that the positive linear functional $p$ on
matrices has value one. After the stated change to $t$ the
section is the trace-one disk of $2$ by $2$ matrices with
boundary coordinate $x$. This also explains why the disk
equations make sense at singular projections without choosing
a basis of the three-dimensional quotient.

At a finite boundary position the equations are precisely
a real marking. On a general weak surface the case $w=0$
at such a marking is absent, since it imposes two additional
independent equations on the single-mark incidence. Thus the
normalized lift is unique. At $r$ the forced lift has
$\xi=\nu$, the last two entries of the degree-20 cross term.
If $\nu=0$ the other sign of $B$ can give a second lift there.
Neither lift at $r$ by itself is an actual marking test.

Choose disjoint relatively open and closed pieces of (2),
covering it, indexed by $0,1,\ldots,m$. Put **all** pieces
meeting $x=r$ together into the piece numbered zero. A finite
real marking has the color of its normalized lift. For
$c\ne0$ let $\Gamma_c$ denote the projected boundary of piece
$c$, that is, the set of its weak points with a lift at
$|x|=1$. These are compact sets of genuine markings.

For color zero take $\Gamma_0$ to be the projection of the
following closed conditions in $K\times\mathbb{RP}^1$.

* At a finite position use a mark of color zero.
* At infinity use vanishing of the homogenized unmarked
  pair of REAL-MARK-WINDING (1).

The list is closed by continuity of that pair and compactness
of the lifts. One may enlarge $\Gamma_0$ further by all points
with $\nu=0$. The pair at infinity for $\nu\ne0$ vanishes
exactly at an actual infinite mark. On a general target no
infinite mark is simultaneous with a finite mark, and there
is no finite marking with $\nu=0$, by the incidence dimensions
of REAL-MARK-WINDING. This convention isolates all possible
false events at infinity in one piece. In particular every
intersection $\Gamma_i\cap\Gamma_j$, $i\ne j$, gives two
distinct real finite positions. There is no use here of a
properness assumption for a noncompact weak surface.

## 2. Integer degrees for each color

For $c\ne0$ and $P\notin\Gamma_c$, let $I_c(P)$ be the ordinary
Brouwer degree of $R_P$ on the open disk times the three
real lift coordinates, restricted to the zeros of color $c$.
Use the variable order $(x_1,x_2,B,\xi_1,\xi_2)$ and the
row order of (1). More explicitly, isolate the compact set of
these zeros by a bounded open neighborhood with closure in
the open disk times $\mathbb R^3$, excluding the other colors.
Take the degree there. Excision makes this independent of
the choice. Compactness of (2) and separation of the colors
allow the same neighborhood for nearby $P$ with no new zeros
on its boundary. In particular $I_c$ is locally constant off
$\Gamma_c$, including across interior collisions of roots.

Write $W(P)$ for the projective degree on the full position
circle of the unmarked pair of REAL-MARK-WINDING. It is odd
when defined since the homogeneous pair has degree seven.
At points off all $\Gamma_c$ put
$$
 I_0=-\operatorname{sgn}(h)(W-1)/2-\sum_{c\ne0}I_c .               \tag{3}
$$
This extends locally constantly onto $K\setminus\Gamma_0$.
Here are the signs for that assertion.

Use an oriented path parameter $s$ meeting one ordinary finite
mark transversely. For a nonzero color its jump is
$$
 \Delta I_c=\operatorname{sgn}\det
               D_{s,t,B,\xi_1,\xi_2}R_P
            =-\operatorname{sgn}(h)\,\Delta W/2.                   \tag{4}
$$
For the first equality, restrict to a small cylinder near the
boundary event and use degree on the boundary of the slab of
the five-dimensional maps along $s$. The side orientation is
minus the order $(s,t,B,\xi)$, giving exactly the displayed
sign. This is the usual homotopy formula for the degree, so
interior nonregular zeros do not affect (4).

For the second equality set
$$
       q_*=(2w_1w_2-z_3)/h,\qquad D_*=(z_{1:2}+kq_*)/2 .
$$
The first two equations remove $\xi$ with positive determinant.
The last three become $2(D_*-Bw), h(B^2-q_*)$ by subtracting
multiples of the last row. In the two-vector equation take the
dot product and determinant against $w$, with positive
determinant $\|w\|^2$. Eliminate $B$ using the dot product,
with negative pivot after an even permutation. The two
residual signs compare to
$$
          \det(w,D_*),\quad \|D_*\|^2-q_*\|w\|^2
$$
by positive factors, since the second equation is only
needed on the zero set of the first. These are the signs of
$X,Y_*$ from REAL-MARK-WINDING by direct substitution. That
note's extra term in the second component preserves the
comparison by its identity (4). Thus the sign for the real
pair on $(s,t)$ has factor $-\operatorname{sgn}(h)$ in (4).
The projective degree jumps by twice the local oriented sign
of the pair. This proves (4).

The single-mark curves are immersed and their different-position
crossings are transverse over a general target. In a neighborhood
missing $\Gamma_0$, connect any two ordinary points by a path
transverse to the remaining arcs and avoiding their crossings.
Equation (4) proves the claimed extension of (3). Along a single
ordinary crossing of any color exactly one of the $I_c$ changes,
by $+1$ or $-1$. This also holds for an ordinary genuine infinite
mark of color zero by the unmarked degree jump. For the graph
argument below one can leave the entire nonordinary part of
$\Gamma_0$ uninterpreted.

## 3. A free word and the area count

Let $C$ be an oriented loop ordinary for these data, meeting the
finite marking curves transversely away from coincident marks
and avoiding nonordinary infinity events. Write
$I=(I_0,I_1,\ldots,I_m)$ along the complementary intervals.
Each jump of coordinate $i$ gives a letter $g_i$ or $g_i^{-1}$
according to its sign. Adjacent inverse letters are freely
cancelled. Record the word cyclically, or choose a starting
interval.

If $C$ contracts in $K$ and there is no pair of different
colors in $K$, this word freely reduces to the empty word.
Indeed all $\Gamma_i$ are then disjoint closed sets. Extend
each integer coordinate continuously through a small neighborhood
of its own set, leaving it unchanged outside the neighborhood.
This is possible because on the compact complement it is
locally constant and bounded, so one can use continuous
extension of real-valued functions. Take the neighborhoods
pairwise disjoint, small enough that on the loop each passage
occurs in a short separate interval of the prescribed color.
At most one coordinate is nonintegral anywhere. The resulting
map has values in the graph of axis-parallel unit edges of
the integer lattice. Its restriction to $C$ is homotopic to
the recorded walk, since motion along a single coordinate
line has the homotopy class of the straight segment with the
same endpoints. A contractible closed walk in a graph reduces
by deletion of consecutive backtracks. In this lattice graph
the color and sign from the current vertex determine the edge
uniquely. This proves the word test. In particular it also
works on a nonsimply connected patch whenever the loop under
test is contractible there.

Suppose $K$ is a compact oriented surface with ordinary
oriented boundary. For $i\ne j$ put
$$
       A_{ij}=\sum_{\partial K}\ \sum_{\text{jumps of }j}
                              I_i\,\Delta I_j.                       \tag{5}
$$
Then $A_{ij}=-A_{ji}$ and $|A_{ij}|$ bounds from below the
number of different genuine unlabelled inverses in $K$ whose
two marks have these colors. Indeed remove disjoint small
disks at the crossings of these two colors. All such crossings
are ordinary transverse different-position markings, by
generality and the facts at infinity in §1. The two closed
sets are disjoint on the remaining surface. Apply the preceding
graph construction with just these two coordinates, disregarding
all other markings. The sum of (5) along the resulting oriented
boundary vanishes since it is evaluation of an edge cochain
on a null-homologous cycle in a graph. A small positively
oriented circle about a transverse crossing makes a unit square
walk, contributing $+1$ or $-1$. This proves the claim,
including the local signs. The skew symmetry follows by
telescoping $I_i I_j$. Distinct pairs of colors concern
disjoint sets of inverses on a general target, where there
are no triple markings.

The sum of signed jumps across any given level of the scalar
degree on a closed walk always vanishes. Neither free reduction
nor (5) is determined by those sums. Positive and negative
visits to a scalar level can carry different colors and
different values of the other coordinates.

## 4. Closed-form ways to split the colors

Write $z_{1:2}=(z_1,z_2)$. All variables $x$ below are in the
closed disk, so the tests concern interior candidates as well.

* For any continuous real threshold $b(P)$, first solve
  $$
       z_{1:2}(x)-2b(P)w(x)+k b(P)^2=0.                            \tag{6}
  $$
  These are two linear equations with constant terms in the
  two disk coordinates. If nonsingular, only the disk test and
  the scalar test $z_3(x)-2w_1(x)w_2(x)+h b(P)^2=0$ remain.
  Even for a singular system this is at most a quadratic on
  its affine solution set. If there is no simultaneous solution
  anywhere on the patch then $\operatorname{sgn}(B-b(P))$
  splits the colors. Several such tests can be used together.

* Put $a=\det(k,w)$ and $d=\det(k,z_{1:2})$. Necessarily
  $d=2B a$. Thus another splitting is given by the sign of
  $a$ if $a=d=0$ has no disk candidate. For independent
  equations, only their unique common zero has to be checked,
  using $B^2=(2w_1w_2-z_3)/h$. Absence of an intersection of
  the two affine lines in the disk is already sufficient.

* Let $b$ be the $B$ coordinate of the virtual lift itself.
  Suppose (6) has invertible matrix everywhere, and that
  $D_{x,B,\xi}R_P$ is invertible at this lift everywhere.
  The virtual lift is a separate relatively open and closed
  part by local uniqueness. The other candidates have
  $B\ne b$ by (6) and can be split by the sign of $B-b$.

A sufficient condition for testing a boundary word is a
partition valid on the chosen patch. Existence of a split
on the boundary alone says nothing about whether it extends
over the patch.

## 5. A quadratic family with scalar cancellation

Here is a direct comparison on the universal positive pencils.
Take $k=(0,0)$ and $h=1$. In an affine plane with coordinates
$(X,Y)$ use the following two upper and three lower entries
of (1), normalized by $p$ as above.
$$
             w=(1,X),\qquad z=(2Y,2,4X-2Y-1).
$$
A square must satisfy
$$
                B=Y,\qquad BX=1,\qquad B^2=-2X+2Y+1 .
$$
Eliminating $X$ gives precisely three points.
$$
         M_-=(-1,-1),\quad M_+=(1,1),\quad R=(1/2,2).
$$
They are simple because the elimination gives
$(B+1)(B-1)(B-2)$ and $B\ne0$. There is no singular lift.
They are separated by the thresholds $B=0,3/2$.

Let $c_*=(-3/4,3/4)$ be their common circumcenter. Use the
disk of varying center $c=c_*+\tau$ and radius $\|R-c\|$.
The map from the fixed unit disk is
$$
      (X,Y)=c+x_1(R-c)+x_2 J(R-c),\qquad J(a,b)=(-b,a).
$$
It sends $r$ to $R$. Take $p=1+\lambda^2$, $t=\lambda$.
Then $(p,2pw,pz)$ is a polynomial six-vector of degree two
with leading coefficient the virtual square of
$(1,2,1,1/2)$. These are allowed universal pencils. The
remaining two coefficients are free by the unrestricted
$M,N$ of the unmarked incidence of REAL-MARK-WINDING.
The virtual root stays simple, so no actual infinity
mark is present.

On a sufficiently small disk in $\tau$, the two nonvirtual
points are on the boundary of the moving disk precisely on
the lines
$$
     \|R-c\|^2-\|M_\pm-c\|^2=2\tau\cdot(M_\pm-R)=0 .
$$
They are distinct transverse lines, and each point contributes
its fixed nonzero degree to its own color exactly on its inside
half. Thus the boundary of a small disk about $\tau=0$ has
a four-letter commutator with $|A_{-+}|=1$. Every scalar level
has zero net crossings. This is also immediate by following
the four vertices of the unit square walk.

In particular this prescribed loop cannot be filled without
a genuine double while keeping these color separations. This
does not contradict [GLOBAL-CIRCLE-44](GLOBAL-CIRCLE-44.md), where the filling need
not preserve any splitting of the projected candidate set.
Nor is the example a choice of a fixed full target $Y_{44}$.
The unresolved step in that problem is to obtain a suitable
global patch or an equivalent forcing statement on the actual
weak inverse surface.

## 6. A closed-surface test using just the threshold values

A different version of the count dispenses with continuation
of **all** projected roots, including the interior roots.
It can work with no boundary components. Throughout this section
$K$ is compact, oriented and closed. Write $\theta$ for the
positively oriented coordinate on the unit circle. Evaluate the
three-vector below on that circle.
$$
 \mathcal R(P,\theta,B)=
       (z_{1:2}-2Bw+k B^2,\ z_3-2w_1w_2+h B^2).                    \tag{7}
$$
For any continuous real threshold $b(P)$ such that
$\mathcal R(P,\theta,b(P))$ is nowhere zero on $K\times S^1$,
put
$$
 F_b(P,\theta)=
   \frac{\mathcal R(P,\theta,b(P))}{\|\mathcal R(P,\theta,b(P))\|},
 \qquad
 n_b(C)=\deg(F_b|_{C\times S^1})                                   \tag{8}
$$
for each oriented loop $C$ in $K$, using the given
parametrization for the pullback along $C$. Orient the target
sphere as the boundary of the ordinary real three-space.
This is an integer cohomology class in $H^1(K;\mathbb Z)$.
It evaluates the pullback of the fundamental cohomology class
of $S^2$ on the product of the loop cycle with the position
circle. For regular data it can be computed at the north pole
by setting just the two **affine** entries in (7) to zero
on the circle and taking the positive sign of the third entry.
Use the local sign of the two-by-two derivative in oriented
loop and circle coordinates. At either sufficiently large
constant threshold of either sign, $n_b=0$ by the strict
sign of the last entry.

Let $I(P)=[b_-(P),b_+(P)]$ be a continuous interval of positive
length with both thresholds admissible in (8). Require no lift
of the virtual position to have $B\in I(P)$, including the
possible alternative lift at $\nu=0$. Use
$$
                  d_I=n_{b_+}-n_{b_-}.                             \tag{9}
$$
This is the signed crossing class of the markings with $B$ in
that interval, with the conventions of (4). Indeed apply the
degree theorem to $\mathcal R$ over
$C\times S^1\times I$, using the last coordinate in increasing
order. One may use a fixed unit interval and parametrize
$I(P)$ affinely. The two boundary contributions are exactly
the difference (9), and elimination of $\xi$ from (1) preserves
the local orientation. For ordinary crossings the signs are
therefore exactly those of (4).

**Cup product test.** For two such intervals $I,J$ disjoint at
every weak point, the signed number of genuine pairs with one
difference parameter in each interval is
$$
    \langle d_I\smile d_J,[K]\rangle
     =\sum_{\ell=1}^{g}\big(
       d_I(A_\ell)d_J(B_\ell)-d_I(B_\ell)d_J(A_\ell)\big) .         \tag{10}
$$
Here $A_\ell,B_\ell$ are an oriented symplectic homology basis
on a connected surface of genus $g$. Sum over components if
necessary. In particular the absolute value is a lower bound
on the number of unlabelled inverse programs.

For a direct proof valid also for nontransverse data, first
use arbitrary continuous families of positive pencils, with
no simultaneous lifts at a single position in the two intervals.
This last property is automatic for general weak data by §1.
Use the two three-vectors (7) with independent position and
interval variables. The map to $\mathbb R^6$ is nonzero on
the boundary of the compact six-dimensional domain
$$
 K\times(S^1\times[0,1])\times(S^1\times[0,1]).
$$
Its ordinary relative degree is the integer (10). In fact the
class of each three-vector is the pullback of the relative
orientation class of
$(\mathbb R^3,\mathbb R^3\setminus\{0\})$. On
$K\times(S^1\times[0,1])$, relative to the boundary of the
last factor, the component with fiber degree two is $d_I$
times the fiber orientation class, by evaluation on
$C\times S^1\times[0,1]$ above. The remaining component has
base degree two and fiber degree one, by the ordinary product
decomposition in cohomology. On multiplying the two classes
on the six-dimensional domain, only the former components
contribute, since the base has dimension two. The two fiber
dimensions are even, so no extra sign occurs. This proves (10)
and hence existence for nonzero (10) without transversality.
On the general weak surface each different-position pair is
transverse and unique in this ordered domain, by disjointness
of the intervals and uniqueness of the normalized lifts.
There is no extra factor from interchanging the two positions.

There is also a relative version on a compact oriented
surface $K$ with boundary. If $J$ contains no marking above
$\partial K$, form $d_J$ in $H^1(K,\partial K;\mathbb Z)$.
For a path $C$ between boundary points its value is the degree
over $C\times S^1\times J$, equivalently the degree of the
normalized map on the **entire boundary** of this cylinder,
including the two annuli at the ends of $C$. Its values on
closed loops are still given by (9). Use the ordinary $d_I$
and evaluate the cup product on $[K,\partial K]$. The same
proof works because the second relative orientation class
now vanishes on the base boundary as well. In the genus-zero
case the endpoint annuli may be essential. The closed-loop
differences alone need not determine the relative class.

The threshold guards of this section are strictly boundary
tests. They allow $\mathcal R$ to vanish on the **interior**
of the disk at the threshold itself. Thus this approach can
also detect a crossing when the two intervals are joined by
an interior projected-root continuation.

### A polynomial winding for a threshold

There is no need to solve for a trial position in (8).
Write the first two entries of (7) at $B=b$ as $A x+c$.
Put
$$
  D=\det A,\quad u=-\operatorname{adj}(A)c,\quad
  d=D^2-\|u\|^2,\qquad j=D^2\mathcal R_3(P,u/D,b).
$$
In this last notation the third entry is evaluated in the
affine disk coordinates, extending $w,z$ to the plane. Take
the polynomial extension even at $D=0$, using that the third
entry has degree at most two in $x$. On any loop avoiding
$D=u=0$ one has
$$
                    n_b(C)=\operatorname{wind}_C(Dj+i d).           \tag{11}
$$
This also applies where the matrix is singular but the two
affine equations are inconsistent. No condition on $D,u$
is required off the loop. At a point with $d=0$ on the loop,
$D\ne0$ and the affine equations force $x=u/D$ on the circle.
There $j\ne0$ by the threshold hypothesis. Thus the winding
is well-defined.

For simple crossings the north pole test is
$\sum\operatorname{sgn}(D d')$ over $d=0,\ j>0$. Indeed the
two-column derivative of the first pair at that point is
$A[-(u/D)',Jx]$, where $J(x_1,x_2)=(-x_2,x_1)$, so its
determinant is $D d'/(2D^2)$. Positive-real-ray crossings
for the winding in (11) match these terms for $D>0$. For
$D<0$ they instead give $\sum\operatorname{sgn}(d')$ over
$j<0$. The difference is zero since on a segment of $D<0$
bounded by zeros of $D$, both endpoints have $d<0$. The same
cancellation holds if $D$ is everywhere negative on a loop.
This proves (11) for ordinary crossings. For continuous loop
data one can approximate the affine and quadratic coefficients
uniformly by smooth loops and perturb $c$ slightly to make the
crossings simple. Where $d=0$ its derivative in $c$ is nonzero
since $D\ne0,\ u\ne0$. Both degrees are preserved for sufficiently
small perturbation by compactness. Formula (11) follows.

## 7. An exact two-parameter torus on which (10) is one

The following example has no boundary at all and again retains
the quadratic dependence on position. Use a parameter torus
with angles $(s_1,s_2)$ in this order, $k=0$, $h=1$,
$p=1+\lambda^2$. Write
$$
          r=(1,0),\quad e=(-1,0),\quad f=(0,1)
$$
on the disk. Prescribe two affine two-vectors $V_0,V_1$
on the disk by their values
$$
 \begin{array}{c|ccc}
         &r&e&f\\ \hline
 V_0 &(1,0)&(\sin s_1,0)&(0,1)\\
 V_1 &(-1,0)&(0,1)&(\sin s_2,0).
 \end{array}
$$
Set $w=(V_0-V_1)/2$, $z_{1:2}=V_0$, and take $z_3$ affine
with values determined by the following three prescriptions
on $q_*=2w_1w_2-z_3$.
$$
          q_*(r)=1/4,\qquad q_*(e)=\cos s_1,\qquad
          q_*(f)=1+\cos s_2 .
$$
These specify unique affine entries since $r,e,f$ are not
collinear. The function $q_*$ itself need not be affine.
At $r$ this is exactly the virtual square with
$(B,\xi)=(1/2,1,0)$. The unnormalized vector
$(p,2pw,pz)$ thus defines a valid quadratic pencil in the
universal family of §5.

At $B=0,1$ the first two entries of (7) are respectively
$V_0,V_1$. Their second coordinates on the circle are
$x_2$ and $(1-x_1-x_2)/2$. Hence the first two entries can
vanish together only at $e$ for $B=0$, or at $f$ for $B=1$,
since their first coordinates at $r$ are nonzero. At these
points the remaining two tests, namely the first coordinate
and the last equation of (7), become respectively
$(\sin s_i,-\cos s_i)$ for $i=1,2$. Both thresholds are
admissible. The north pole is reached at $s_i=\pi$.
On the corresponding parameter circle the derivative signs
are $+1,-1$ in that order, since the second-coordinate
derivatives in $\theta$ at $e,f$ are $-1,1/2$ and the first
derivatives in $s_i$ equal $-1$. The periods along the
opposite parameter circles vanish by taking the fixed $s_i$
away from $\pi$. Thus
$$
                 n_0=(1,0),\qquad n_1=(0,-1).
$$
Choose a sufficiently large $M>1$ and put $I=[-M,0]$,
$J=[1,M]$. Neither interval contains the virtual value, and
$d_I=(1,0),d_J=(0,1)$. There is no possible simultaneous lift
at a single position, since it would require $w=0$ and
$z_{1:2}=0$, hence $V_0=V_1=0$. The second entries then force
$x=r$, where both first entries are nonzero. Consequently (10)
equals one and forces two distinct actual real positions
somewhere on this torus. The conclusion persists for all
sufficiently small continuous perturbations preserving the
quadratic pencil shape, by the degree calculation on the
compact domain.

This example proves that even a closed surface of quadratic
pencils can force a real pair by periods alone, when every
total based on escape ends is empty. It is not known here
that any component or compact subsurface of the weak solutions
for a given target has such periods. Equations (8)–(10)
specify the outstanding geometric condition.
