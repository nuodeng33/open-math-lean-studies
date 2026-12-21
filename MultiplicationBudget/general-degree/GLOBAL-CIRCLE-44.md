# A limitation of boundary winding on the positive-square region

Use the degree-five and degree-seven binary forms of
[REAL-MARK-WINDING](REAL-MARK-WINDING.md) before imposing a first marking. On the region
where $p$ is positive definite, one can test all real projective
positions. Suppose a boundary argument retains only the continuously
varying polynomial pair, with ordinary real markings, and discards
the six-coordinate pencil constraints. We show an obstruction to
this strategy, including for nonabelian winding arguments.

**Theorem.** Let $X,Y$ be real homogeneous binary forms of degrees
$5,7$ respectively. The space of such pairs with **at most one**
common real projective root, and with any such common root simple
as a common factor, is simply connected. Thus every loop in this
relaxed space extends to a disk with no pair of distinct real
positions. The disk need not be realizable by weak solutions,
or even by unrestricted six-coordinate pencils. Nonreal common
roots are allowed.

Compare the additional [color restrictions](COLOR-GRAPH-44.md)
and the [ordered degree](ORDERED-DEGREE-44.md), which also uses
position derivatives in the interior.

## 1. Reduction of the larger degree

The given space is open. If two common real roots converge
to the same root in the limit, both limiting forms have
derivative zero there in a local chart. A repeated common root
itself also persists as a repeated one under a convergent
sequence of such pairs after passing to a subsequence of its
location. Thus the excluded set is closed.

Any loop can first be perturbed off the linear subspace $X=0$
of codimension six, keeping it in this open set and retaining
its homotopy class. For example use a sufficiently close
piecewise linear approximation and a generic small translation.
Write $Q=t_0^2+t_1^2$. Locally along the loop select a factor
$U$ of $X$ containing every real linear factor with the full
multiplicity, with no common root with $Q$. This is possible
by enclosing the real roots in conjugation-invariant disjoint
neighborhoods avoiding the two roots of $Q$, and retaining
all nearby roots in these neighborhoods. The local factor
can be normalized continuously. Choose a common
affine chart containing those neighborhoods and use monic
polynomials there.

Find a degree-five real form $Z$ solving
$Y-QZ=0\bmod U$ by polynomial division in that chart.
Indeed the inverse of $Q$ modulo $U$ exists and varies
continuously. Take the unique remainder of degree less than
$\deg U$ and homogenize it to degree five. For $\deg U=0$
there are no conditions. Combine local choices of $Z$ by
a partition of unity on the loop. The result still gives
$Y-QZ$ vanishing to full multiplicity at all real roots
of $X$. Thus the segment from $Y$ to $QZ$ preserves the
exact real root set and the simplicity of every common
factor. This proves the required reduction to equal degrees.

## 2. Topology for two equal degrees

We give the proof for any common degree $d\ge1$.
Identify the pair with the nonzero complex form $X+iZ$.
A real projective root of the complex form is exactly a
common real root of the pair, including its multiplicity.
After dividing by the nonzero complex scalar, use the
homeomorphism with the symmetric product of $d$ copies of
$\mathbb{CP}^1$ given by the multiset of roots. This follows
from the fundamental theorem of algebra and continuity of
multiplication on compact projective spaces.

The configurations with no real root form $d+1$ contractible
chambers, indexed by the number of roots in the upper half
plane. Indeed each chamber is a product of symmetric products
of open disks. The configurations with just one simple real
root comprise $d$ disjoint separating hypersurfaces, one between
each pair of successive chambers. Each is the product of a
circle with such a product of symmetric products of disks.
It has an open two-sided collar: the real root can move in
a normal coordinate near the equator, with radius less than
half the smallest distance of another root to the equator.
These collars may be taken disjoint, since in each collar
the varying root is the unique nearest root to the equator.
The intersections of a collar with its two incident chambers
are connected, and either one induces a surjection on the
fundamental group of that collar. Successively attach a collar
and the next chamber, starting from the first chamber.
Van Kampen gives a simply connected space after each step.

Finally the nonzero coefficient forms are the complement of
the zero section in the tautological line bundle over this
projective space of allowed configurations. By homotopy lifting
every loop reduces to one in a single $\mathbb C^\times$ fiber.
To contract a generator fix $d-1$ nonreal roots and move one
arbitrary remaining root over the projective sphere. This
projective line lies entirely in the allowed space and its
restriction of the bundle with zero removed is
$\mathbb C^2\setminus\{0\}$, which is simply connected.
The same contraction applies to every fiber by path transport.
This proves the theorem since equal-degree pairs enter the
original space by $(X,Z)\mapsto(X,QZ)$.

Consequently, a proof using the boundary of a weak disk here
must exploit further structure, for example the square
parameterization, or a restriction on the interior polynomial
pairs. The statement does not apply to a path with a prescribed
mark throughout, where division by the moving linear factor
and the permitted sign tests retain more information.

## 3. The actual square image in the positive chart

There is a stronger test of the limitation in §§1–2. Retain the
square map, and relax only the degree of the curve of trial
six-vectors, on an interval with endpoints fixed away from
the square image. This statement concerns a position interval.
A forced virtual mark at infinity should be kept outside that
interval.

Normalize the six-vector $(p,a,b,c,d,e)$ by $p>0$. Put
$$
 x=(a,b)/(2p),\qquad s=(2x_1x_2-e/p)/h,\qquad
 D=((c,d)/p+k s)/2,\quad k=(U,D_{\rm head}).
$$
This is an invertible polynomial change of the five normalized
coordinates for any fixed $k,h$ with $h\ne0$. For a difference
with first entry one, the last three entries in input space
are $(B,x_1,x_2)$. In the new coordinates the square image and
its complement are
$$
 \mathcal Q=\{(x,Bx,B^2):x\in\mathbb R^2,\ B\in\mathbb R\},
 \qquad \mathcal U=\mathbb R^5\setminus\mathcal Q.
$$
The image is closed. At $x\ne0$ it is a smooth embedded
codimension-two submanifold with the displayed parametrization.
Write $\mathcal Q^\circ$ for this regular part.

The complement has homotopy type $S^1\vee S^2$. Indeed an open
cover is
$$
 \mathcal A=\{s>0\}\cap\mathcal U,\qquad
 \mathcal B=\{s<0\}\cup\{\|D\|^2>s\|x\|^2\}.
$$
The second set retracts onto $s=-1$ by linear motion in $s$.
On the first set use
$u=D-\sqrt s\,x,\ v=D+\sqrt s\,x$, identifying the two real
pairs with complex numbers. It is the product
$(0,\infty)\times(\mathbb C^\times)^2$. The intersection is
specified by $u\cdot v>0$ and retracts onto the diagonal circle
at $s=1$. Thus the homotopy pushout of the open cover attaches
a disk to a torus along its primitive diagonal. Applying a
torus automorphism sending the diagonal to a coordinate circle
and collapsing the attached disk gives the claimed wedge. In
particular the inclusion of the $s=1$ torus with $|u|=|v|=1$
generates $H_2(\mathcal U)$, and a meridian at any regular
square generates $\pi_1(\mathcal U)$. Here a meridian is a
small circle in the normal plane. This last assertion holds
at $u=0,\ v\ne0$ and then everywhere by connectedness.

The extra sphere is genuine. With $t$ denoting a generator of
the deck group, the universal cover has the homotopy type of
a line with one sphere attached at every integer. Consequently
$$
 \pi_2(\mathcal U)=\mathbb Z[t,t^{-1}],\qquad
 \pi_2(\mathcal U)/(t-1)\pi_2(\mathcal U)
          \xrightarrow{\;\sim\;}H_2(\mathcal U)=\mathbb Z.          \tag{1}
$$
The map to ordinary homology sends a sphere to its fundamental
class in the complement. It adds the coefficients in the first
group.

## 4. Why the sphere does not force two hits on the relaxed interval

**Theorem.** Fix both endpoints of a path in $\mathbb R^5$ at
specified elements of $\mathcal U$. In the space of $C^1$ paths
allow no hits of $\mathcal Q$, or just one hit, at a point of
$\mathcal Q^\circ$, with nonzero normal component of the
velocity. This space is connected and simply connected.

In particular a loop of such interval data can be filled with
at most one simple real marking on each interval. The assertion
keeps the full square shape. The resulting family of trial
six-vectors need not arise from a quadratic pencil. It gives no
extension across a prescribed moving virtual mark, and gives no
extension under extra constraints on the pairing of the ends
of a marked curve.

### Walls and paths avoiding the square image

The space in the theorem is open. Away from a small interval
about a hit the image stays uniformly away from $\mathcal Q$.
On that interval one of the two normal coordinates is strictly
monotone. Solving for its zero and evaluating the other there
gives a local defining function for the one-hit wall, with
nonzero derivative by a variation supported near the hit.
The wall is cooriented by the oriented normal plane and the
nonzero normal velocity. The plane is oriented by the ambient
space and the parametrization of $\mathcal Q^\circ$.

Choose a reference path in $\mathcal U$. Paths with no hit
have components indexed by $n\in\mathbb Z$, using
$\pi_1(\mathcal U)$. In each component the fundamental group
is $\pi_2(\mathcal U)$ by path-loop adjunction. One can use
continuous paths for this computation. For compact families
with image in the open set $\mathcal U$, subdivision and linear
interpolation in the path coordinate, with speed zero at the
joints, give $C^1$ approximations uniform in position. The
straight segments to the approximations in function space
stay in $\mathcal U$ for sufficiently close approximations and
preserve $C^1$ regularity on families already $C^1$. This gives
the same component and fundamental group computations.

The two resolutions of a simple hit differ by a meridian.
The two neighboring components are therefore $n,n+1$ for
some $n$. The one-hit wall between a given such pair is
connected. Here are details. By reparametrization and a choice
of coordinates near the hit, straighten a small piece to a
straight normal crossing segment centered at the point of the
hit. One can interpolate to its linearization there, with a
cutoff, retaining the monotone normal coordinate. Tangential
components of the segment can then be removed. The remaining
path consists of two paths in $\mathcal U$ joining the fixed
endpoints to the ends of the segment. Move the hit point
and the unit normal velocity to prescribed values in their
connected circle bundle, extending the two outside paths by
tracking the moving ends of the segment. Radii may first be
reduced. All concatenations may use speed zero at joints away
from the hit itself. With the crossing segment now fixed,
the two outside paths have independently specified integer
classes. The sum of these integers determines the two adjacent
components, up to a fixed additive constant. A full rotation
of the unit normal velocity adds one to one integer and
subtracts one from the other by the meridian assertion.
Thus the pair of neighboring components suffices to connect
any two paths on this wall. Every such wall occurs, by adding
a loop to one of the outside paths.

We may generate the fundamental group of the allowed path space
by loops in the no-hit components, transported to a common
basepoint by chosen wall passages. Indeed a loop can be perturbed
to meet the wall in finitely many ordinary crossings, using its
local coordinates above. For instance subdivide into finitely
many pieces in convex coordinate neighborhoods and replace the
pieces there by segments with endpoints off the wall. Slide each
passage along the wall to a chosen passage between that pair of
components, using the two local sides. On the resulting graph
of components each edge joins consecutive integers, so all
closed edge walks reduce by backtracking. This gives the stated
generators and proves connectedness as well.

### Two relations using a single moving hit

First consider loops of paths obtained by inserting a family
of based loops representing an arbitrary sphere of (1) into
the first outside path of a chosen wall crossing. On resolving
the hit to either side these give the same class in the full
space, by moving the resolution straight across the wall.
Use the identification of classes of spheres by transport to
the starting endpoint along the prefix of the path. Thus the
two copies of $\pi_2(\mathcal U)$ from $n$ and $n+1$ agree in
the full group. One can use insertion at the very start. For
each no-hit component the class of a loop in the path space
is independent of the choice of basepoint path within that
component after identification by this insertion, since the
insertion moves continuously with the path.

Insert instead into the second outside path, for example at
the very end. Transport of the inserted sphere now follows the
prefix including the resolution of the crossing. The two
prefixes differ by a generator of $\pi_1(\mathcal U)$, so the
two classes now differ by the deck action $t$ or $t^{-1}$.
They too agree in the full group. Equivalently these two
relations follow by lifting the paths to the universal cover
with fixed starting lift and comparing the lifts at the two
ends. All generating groups therefore have the same image
and this image factors through the single group
$H_2(\mathcal U)$ of (1).

To kill its generator use $s=1$ and a family of normal crossing
segments
$$
                 u=z e^{i\theta},\qquad v=e^{i\theta},
          \qquad -1\le z\le1,\quad\theta\in\mathbb R/(2\pi\mathbb Z).
$$
At $z=0$ we have $x=v/2\ne0$. Each endpoint loop can be filled
in $\mathcal U$ since it has diagonal winding $(1,1)$.
Use the two fillings as outside paths from the fixed initial
and final points, adding constant-in-$\theta$ paths in
$\mathcal U$ if necessary. These choices can be made $C^1$ in
the path coordinate, as above. Resolve the middle crossing to
the two sides by bypassing zero in the scalar $z$ plane above
or below, with the same endpoints. The two resulting loops in
no-hit components are homotopic in the full space by passing
through this one-hit family. The difference of their classes in
ordinary $H_2(\mathcal U)$ is the torus generator, up to sign.
Indeed in the two path cylinders the outside pieces cancel and
the two bypasses together make a scalar loop around zero once.
Thus their glued torus has the form
$(u,v)=(z e^{i\theta},e^{i\theta})$, with $z$ circling zero
once. This winds with determinant of absolute value one on
the product torus.

For this last comparison a free homotopy of loops suffices,
since the full group is already a quotient of an abelian
group. The ordinary homology class of a loop of paths is the
sphere obtained by collapsing the two end circles of its
cylinder to points. This is exactly the map in (1) on any
component, as is clear from insertion at the start. The torus
relation therefore kills the final generator and proves the
theorem.

The restriction to one simple regular hit is essential to the
argument about walls. The no-hit space alone retains the full
group in (1), which an ordinary angular degree would lose.
