# Seven real directions and a global cut on the whole dual graph

Use [VERTICAL-57](VERTICAL-57.md), [VERTICAL-48](VERTICAL-48.md) and [VERTICAL-FIRST](VERTICAL-FIRST.md). Put
$h=N_{6,\ldots,54}$ and $(D,A,B)=(N_5,N_4,N_3)$.
We give a multiplicity estimate at each common vertical line
and a lower bound on the entire low plane by a cut on a real
projective graph. It permits arbitrary switches, including
at the common vertical line. It uses no chosen angular sector,
no labeling of the two ends of an escape and no count of
complex inverses. The global bound applies on the full real
curves and also on any finite collection of certified subarcs.

## 1. Audit and a stronger multiplicity at the common line

An independent Codex audit replayed [vertical_48.py](vertical_48.py),
[vertical_57.py](vertical_57.py) and [vertical_first.py](vertical_first.py)
with the repository on the import path. The sextic, rational
brackets, rank determinants, two curvature tests, compensated
first-order polynomials and gcd agree. In VERTICAL-48 (2),
the two terms giving $-2m$ at row five come from
$(X^4+tX^3)(X^2-3tX)$, while the scaled cubic of $C$ gives
$re\Delta$. The other three equations have the stated
leading powers and the seven entries of $T$ are untouched.
In (4) subtract $Z_5\widehat C/\Delta$ first. It changes
the third row by $-reZ_5$ and the fourth by zero, giving
the plus sign in $Z_4-Z_3+reZ_5$. The strictly positive
part in the division leaves a remainder of degree at most
four, so $S_4-S_3=0$ is the only additional test. After
eliminating $b,c$ the quadratic and sextic equations have
simple roots together since their triangular pivots are
nonzero and their denominators do not vanish. Thus the
effective bases vary analytically on both sides. The two
roots of the quadratic at a fixed sextic root need not
give two distinct curves. Count only the four indicated
direction pairs from history 48.

In fact **all seven** direction pairs from the three histories
have distinct chord directions, including chords between
different histories. Number them $0,\ldots,6$ in the order
$$
          (0,-1),\ (-1/2,-1),\ (-1/2,-3),
       \qquad\text{then the four rows of VERTICAL-48}.
$$
With the certified rational errors of that note the increasing
order of the finite slopes of chords $ij$ is
$$
 \begin{gathered}
  56,\ 06,\ 15,\ 46,\ 04,\ 14,\ 01,\ 25,\ 24,\ 45,\\
  16,\ 13,\ 36,\ 03,\ 23,\ 02,\ 35,\ 26,\ 34,\ 05 .
 \end{gathered}
$$
The remaining chord $12$ is vertical. This is just interval
division on the seven pairs, with absolute errors $0$ on
the first three and $1/1000$ on the last four. A direct
integer check is in [seven_chords.py](seven_chords.py). See
[the replay](seven-chords-replay.txt).

Here are consequences on the whole strip in VERTICAL-FIRST
after decreasing its constant if necessary.

1. At every $D,B$, at least **five** simultaneous true regular
   programs with pairwise distinct quartic slopes exist at every
   noncentral $A$ in the strip. At least two histories occur.
   All ten pairwise slope differences satisfy the lower bound
   in VERTICAL-FIRST (4).
2. At a fixed general $h$ and a chosen real chart-8 base,
   for general $D$ the common vertical line is a point on
   **at least seven pairwise transverse real branches** of
   the actual closed dual line set, all with two sides.
   Each branch is realized by genuine programs on the
   punctured germ. For each $B$ outside seven threshold
   values there are at least seven different true regular
   programs with distinct slopes at every sufficiently close
   noncentral $A$. The punctured neighborhood may depend on $B$.

For the proof the seven first derivatives in the reciprocal
slope variable $e$ are
$$
              B-Y_3+f_Q(x)+p_j f_L(x)+q_j f_H(x),\qquad
                              x=D-Y_5 .
$$
A nonzero projection of the seven pairs gives at least six
distinct values by the chord test. By compactness of the
direction circle one can choose six with all mutual differences
at least a fixed positive multiple of $\|(f_L,f_H)\|$.
Indeed the maximum, over all six-element choices, of their
minimum separation is a continuous positive function on that
circle. This norm is bounded below by a positive multiple of
$1+D^2$ at a regular base. Drop at most one value close to
zero. If $|B|$ dominates $1+D^2$ all the values also have
modulus comparable with $|B|$. Thus five uniformly separated
choices satisfy the derivative lower bound simultaneously.
Use the common second-derivative estimate and integration of
VERTICAL-FIRST §§3–4 for all five, including the row-six
compensation.

At a general base, $f_L$ has degree two and $f_H$ has degree
one. Each equality of two projected values therefore excludes
only finitely many $D$, since the direction pairs differ.
At other $D$ the seven dual graphs
$A=eB+v_j(e)$ have pairwise distinct $v_j'(0)$.
Their effective germs consequently occupy fourteen distinct
edge ends at the vertical vertex, even if additional unknown
real branches also pass through it. The implicit function
theorem at all seven gives the second assertion.

## 2. A global lower bound using every real switch

Fix general $(h,D)$ and let $G\subset\mathbb{RP}^2$ be the
compact projective dual graph of generating lines of the eleven
tilted histories. Coordinates $[p:q:r]$ mean $pA+qB+r=0$.
Keep closures in the joint line data as in [PLANE-GAPS](PLANE-GAPS.md).
Include the point $[0:0:1]$ at infinity. At general high data
this is a finite semialgebraic graph, with isolated points
allowed, by [QUARTIC-MONODROMY](QUARTIC-MONODROMY.md) §5. One may use any subgraph
instead. Include vertices at all switches to be used and
subdivide to make every open edge an embedded regular arc of
true lines. The omitted exceptional data are finite, and true
real lines on the remaining arcs can be taken with analytic
program representatives locally by the semialgebraic rank
theorem. More explicitly, project the parameter incidence
onto its line image and take semialgebraic sections locally,
subdividing each one-dimensional fiber image into analytic
arcs. To retain rank in the high variables use the same
construction in the total incidence before taking general
high fibers. Lower-dimensional exceptions of that construction
then add only finitely many vertices per general fiber.
All intersections count just once in $G$, including lines
supplied by several competing histories.

Choose an arbitrary unit representative $l_v$ at each vertex.
For each edge $a=vw$, continuously lift along that arc from
$l_v$ to $\epsilon_a l_w$, where $\epsilon_a=\pm1$.
This comparison uses the double cover $S^2\to\mathbb{RP}^2$.
A loop is allowed. Reversing the edge does not change its sign,
and changing the vertex representatives only relabels the signs.
Choose any list of anchors among these vertices. A target
$x=(A,B,1)$ off the anchor lines fixes
$s_v=\operatorname{sgn}(l_v\cdot x)$ there. Define
$$
  m(x)=\min_{\substack{s_v=\pm1\\
                 s_v=\operatorname{sgn}(l_v\cdot x)
                           \text{ on the anchors}}}
          \sum_{a=vw}{\bf1}_{s_v\ne\epsilon_a s_w}.                 \tag{1}
$$

**Theorem.** At a general low target there are at least $m(x)$
distinct generating lines of true regular programs through that
point. The bound holds uniformly in the sense that throughout
an open sign cell where (1) is positive, the **whole cell** is
in the closure, including all its finite boundary points.
If (1) with no anchors has positive value, all low pairs are
covered. More generally minimization over just the sign vectors
of the anchors realized by actual affine points gives a uniform
multiplicity lower bound on the entire low plane at general
points. Computing these sign vectors is only the arrangement of
the anchor lines in the ordinary output plane.

Indeed for a general target no vertex lies on the projective
line of the target, and its intersections with open edges are
transverse. Tangencies form a smaller-dimensional set by the
envelope calculation, or by Sard's theorem on the incidence
of one chosen line and its free readout. Use the actual signs
at **all** the vertices in (1). Every disagreeing edge has
an interior zero of the pairing by continuity of the lift.
Distinct edge interiors are disjoint in $G$ so give distinct
lines and therefore different genuine programs. Transversality
and the ordinary choice of arcs give regular programs. Taking
closure proves the assertions at nongeneral points. This is a
lower bound on multiplicities, with no assertion of distinct
programs at a singular point of a limiting line.

Formula (1) applies unchanged if one first cuts each normalization
into arcs and then identifies coincident image points supplied by
different curves. One must merge any overlapping open edges before
claiming distinct-line counts. Subdividing an edge without a new
anchor or identification does not change the minimum. Identifying
two equal projective vertices present on different circles can
only increase it when their open edges are distinct. This is the
additional constraint from actual switches. At a chart-8 vertex
one can glue all seven pairs of edge ends proved distinct in §1.
An individual-circle parity computation need not see this constraint.

## 3. A bound for whole cubic fibers by one ordinary minimum cut

Retain just vertical anchors and the pole.
$$
          l_\infty=(0,0,1),\qquad l_v=(1,0,-a_v)
$$
up to positive normalization, for the selected vertical lines
$A=a_v$. The first anchor has sign $+1$, the other signs are
those of $A-a_v$. For every interval between consecutive sorted
$a_v$ (including the two tails), (1) is a single number
independent of $B$. If it is positive, the **entire vertical
strip** is covered, including its endpoints. The same number
bounds the count of distinct regular responses at a general
point of the strip.

One can compute (1) by ordinary cuts in the following useful
cases. On each connected component where every signed cycle
has product $+1$, choose signs $\eta_v$ along a spanning tree
so that $\epsilon_a=\eta_v\eta_w$ on every edge. Then the
minimum is exactly the ordinary unit-edge minimum cut between
anchors with adjusted signs $\eta_v s_v=+1$ and $-1$.
Equivalently one can count the maximum number of edge-disjoint
paths from one class of anchors to the other. On an unbalanced
component, every collection of edge-disjoint negative cycles
gives a lower bound of its cardinality on (1), independently
of all the anchors. Even one such cycle proves full low-plane
coverage. All these tests use only transports along the whole
graph. The order of the line data along selected slope sectors
does not enter.

For a direct geometric example of the rule, a path between
vertical vertices $a_i<a_j$ with positive transport covers
every $B$ throughout $[a_i,a_j]$. Negative transport covers
both closed exterior strips instead. Each additional
edge-disjoint path of the corresponding sign adds a genuine
line at a general point there. The path may pass through
horizontal lines, unbounded program parameters, the common
pole and other histories. No sign condition along its interior
is needed. The same order rule with horizontal anchors holds
after interchanging $A,B$.

When all components are balanced, every possibly missing $A$
must give a constant adjusted sign on the anchors in each
component. Thus within each component containing the pole
the allowed quartics lie in **one** interval whose endpoints
are extrema of the signed anchor positions. In a component
without the pole they lie in at most two intervals. If both
signs of $\eta_v$ occur at vertical anchors, they actually
lie in at most one interval. Indeed the two sign classes must be
strictly separated on the line in one of their two possible
orders. Interlacing of these classes precludes any miss.
This calculation includes all anchors of all histories
simultaneously.

At a chart-8 anchor one can sharpen the interval cut.
The excluded strip of VERTICAL-FIRST has radius
$c_v(1+|D|+|B|/(1+|D|))$ on each side of $a_v$. Expand
the covered intervals to include that radius. All common
anchor sign cells already meet the cut criterion exactly as
before. If one is counting genuine programs, the five-line
bound of §1 on each enlarged part is independent of (1).
One should not add the two bounds unless the contributing
open arcs are disjoint.

## 4. A finite completeness theorem for the cut strategy

Here is what an arbitrary refinement and choice of anchors
can achieve at fixed high data. Retain the entire compact
graph $G$ and adjoin the pole. Call a path a strict crossing
at $x=(A,B,1)$ if some continuous unit lift takes strictly
opposite signs against $x$ at its endpoints. Count sets of
such paths with pairwise disjoint edge interiors, allowing
subdivision at their endpoints. The existence of $k$ strict
crossings is an open condition on $x$. It implies at least
$k$ different true regular lines at nearby general points.
The paths may use coincident vertices, but overlapping
subarcs are not counted twice.

On any compact set $K$ of low targets the following are
equivalent for any positive integer $k$.

* every $x\in K$ has $k$ strict crossings;
* some **one finite** subdivision and choice of anchors
  gives the uniform lower bound $k$ by (1), with the
  convention below on zero anchor pairings.

At a zero pairing omit that anchor sign constraint.
Every disagreement cut still gives the lower bound on all
sufficiently nearby general targets by keeping the strictly
prescribed signs. To prove necessity, choose the $k$ paths at
each $x$, make every endpoint an anchor and subdivide there.
Each of the paths forces a different disagreeing edge.
The same paths work on an open neighborhood. A finite
subcover gives the required single subdivision, since extra
constraints cannot lower the bound.

For sufficiency, delete zero-pairing vertices from the anchor
conditions at $x$. In a connected component of the zero
subgraph, form one free vertex per connected group of zero
vertices joined by edges along which the pairing vanishes
identically. For the present dual graph **no nontrivial
such edge exists**, since QUARTIC-MONODROMY excludes linear
components over general high data. Subdivide each edge at
the finitely many zeros of its lifted pairing. On each
remaining open segment the sign is constant. At each
zero vertex the incident segments split according to the
two signs in a common local lift. Choose its free sign by
majority vote. The cost on the refined graph using the
actual signs at all other vertices is the sum of the
smaller counts in these splits. If a segment joins two
zero vertices subdivide it once more at a nonzero point,
so no segment is charged twice. The refinement does not
lower (1). Pairing opposite incident segments at each
zero vertex gives that many edge-disjoint strict crossings,
which proves the converse.

Thus a compact region with the strict crossing property
always admits a finite certificate by transport and
ordinary sign arrangements. One need not know a mesh for
the real curves in advance. At degree 56 the exterior
already has regular programs by [LOW-PLANE-56](LOW-PLANE-56.md), so for
coverage it suffices to use a compact box containing all
remaining pairs. The theorem is about strict crossings.
Coverage at a tangent alone need not persist in that
form on nearby targets.

## 5. What a missing cell would force on the joined graph

Suppose a missing point exists. The entire graph is balanced
and each component admits the lift to the sphere with strictly
positive evaluation on that point. This follows from continuity
or from (1) without anchors. On a balanced component place the
vertical anchors in increasing order. At a possible miss their
adjusted signs have no variation at all. In particular, for
every pair of paths emanating from the **same** common vertical
vertex and ending at another common line, the two transports
must agree, even when the two paths use different histories.
A single disagreement produces a negative cycle.

This is stronger than checking separate normalized circles.
For instance two circles can each admit consistent orientation
but supply opposite transports between two common vertices.
Their union then has nonzero minimum even without anchors.
Similarly, two opposite transport paths sharing only one
endpoint and ending on appropriately ordered vertical lines
can exclude a whole strip even though they do not form a loop.

The construction gives a sector-independent lower bound
and a global switch criterion. We have not proved that
an unbalanced component or incompatible anchor orders
occur for every general high block.


## 6. Exact global minimum on general targets, including non-strict contacts

One can strengthen §4 by keeping the signs of **all** chosen
vertices and minimizing only over sign cells with nonempty
interior. This gives an exact expression for the minimum number
of genuine regular lines on the entire general low plane. It
does not require that every singular target have a strict
crossing. Several simultaneous tangencies are allowed.

Take the **whole** dual graph for the fixed general high block.
Use a finite subdivision $\mathcal S$ with the properties in §2.
For a point avoiding all its vertex lines, let
$$
 n_{\mathcal S}(A,B)=
 \sum_{a=vw}{\bf1}_{(l_v\cdot x)\epsilon_a(l_w\cdot x)<0},
                    \qquad x=(A,B,1).
$$
Write $n(A,B)$ for the number of different generating lines
through a general point. These are all genuine and regular by
the ordinary exclusions of §2. Then
$$
  \min_{\rm general\ (A,B)} n(A,B)
    =\max_{\text{finite }\mathcal S}
                    \min_{\rm open\ sign\ cells} n_{\mathcal S}(A,B).
                                                                    \tag{2}
$$
In particular the maximum on the right is attained by one
finite subdivision for this high block. The lower bound on
all targets in closure follows already when the right side
is positive. The same formula holds on any compact rectangle
with nonempty interior, using cells meeting its interior. For
a proof of full coverage it suffices to use such a rectangle
covering the whole untested region of LOW-PLANE-56.

Here is a proof on the entire plane. Compactify the target
to the projective plane. A sign of an individual evaluation
then uses a chosen local lift, but the edge count is unchanged
by global sign reversal. General affine points still form a
dense open set in this compactification. Put
$k=\min_{\rm general} n$. The bound from §2 shows every
finite subdivision has minimum at most $k$.

At any target point $x$, even on the line at infinity,
the part of $G$ with zero pairing is finite by nonlinearity.
Make each such point a vertex, and on every incident edge
end take a strictly nonzero sample point nearby. Subdivide
at those samples, with the small edge ends disjoint except
at their zero vertices. All vertices of nonzero pairing
retain their strict signs in some neighborhood of $x$.
Claim that every full-dimensional sign cell in this
neighborhood gives at least $k$ edge disagreements already
on these marked short ends.

To verify the claim prescribe such a sign pattern by one
point $x'$ near $x$ and follow a small straight ray
$x+\epsilon(x'-x)$ in a fixed projective chart. At every
zero vertex $v$ the pairing with the ray velocity is
nonzero. On an incident half-edge write $l(s)$ for a
continuous local unit lift, $l(0)=l_v$. The intersection
equation is
$$
          \epsilon=
           -\frac{l(s)\cdot x}{l(s)\cdot (x'-x)} .
$$
The right side is semialgebraic, tends to zero, and is
nonzero on the short open end. It is strictly monotone
sufficiently near zero by one-variable semialgebraic
monotonicity. Thus a sufficiently small positive $\epsilon$
gives exactly one intersection on this end when the two
prescribed vertex signs disagree in its lift, otherwise
none. There are no intersections elsewhere for sufficiently
small $\epsilon$, by compactness away from the finitely
many zero vertices. Choose the velocity in the open sign
range generally, so sufficiently small positive points on
the ray avoid the ordinary algebraic exceptions, including
the affine chart exception. The count is therefore at least
$k$. The same proof in a rectangle takes inward velocities
at its boundary. This proves the claim.

Take the finite subcover supplied by compactness and refine
at the union of all the samples and vertices. Refinement
cannot decrease the signed edge count away from vertex
lines. On every open sign cell the bound $k$ now holds,
proving (2). In this argument the samples for the final
subdivision can be taken on actual real programs, except
that the zero vertices themselves can be limiting data.
No cut in a slope coordinate, or preferred family of
neighborhoods of pole points, is used.

For the 11 histories this gives a finite certificate *whenever*
the true tilted closure covers the plane, with no conditional
assumption on support multiplicities. Conversely, if a proposed
bound fails on a generic point, that same point witnesses
failure of **every** finite subdivision. At the seven-fold
vertical passages §1 identifies at least fourteen different
ends to use in the local count at their vertex. For example
if the selected line of the target through this vertex
is transverse to all seven germs, exactly one end of each
pair contributes on either nearby side. The proof of (2)
continues to apply if additional real branches arrive or
some of the seven have a common tangent.

The proof is qualitative about the size of the subdivision.
It does not supply a uniform mesh or bound on the number
of samples needed as $h,D$ vary. Nor has positivity of (2)
been established at every high block.


## 7. Computing the unrestricted global cut by a shortest path

There is a polynomial-size purely graph-theoretic lower
bound without anchors or target sign enumeration. Lift $G$
to its antipodal graph $\widehat G$ on the sphere and take
the *geometric dual* with one vertex for each complementary
face and one unit edge crossing each graph edge, including
loops if the same face occurs on both sides. Allow the
graph to be disconnected. Denote its antipodal involution
on faces by $\iota$. Then
$$
     m_\varnothing
      =\min_{\text{faces }F}\operatorname{dist}_{\rm dual}(F,\iota F)
                                                                    \tag{3}
$$
for the minimum in (1) with no anchors. In particular, this
bound applies to every target simultaneously. Face distance
counts crossed edges without a choice of slope direction.
It counts each projective line arc once.

To see one inequality, take a shortest dual walk from $F$
to its antipode. Realize it by a continuous path in the
sphere, avoiding graph vertices and crossing only the listed
edges, from a point of $F$ to its antipodal point. This is
possible by path connectivity of open faces. Its projection
is a noncontractible loop in the projective plane.
Deleting the crossed edges of $G$ leaves a balanced graph.
Indeed another noncontractible loop disjoint from this
one is impossible. Their mod-two intersection is one,
as is seen by representing the generator of the first
homology by projective lines. Equivalently the double cover
of the complement splits on the remaining graph. Give the
remaining components compatible signs. At most the deleted
edges can now disagree. This proves $m_\varnothing$ is
at most the right side.

For the reverse inequality assign vertex signs realizing
$m_\varnothing$. Regard these as choices of lifts of the
vertices to the sphere. Assign the value $+1$ to each
chosen lift and $-1$ to its antipode. Triangulate the
sphere equivariantly with the graph as a subcomplex,
subdividing its edges if necessary. Extend the signs along
each lifted edge so they change exactly once if the endpoint
signs differ, and otherwise never. At all other pairs of
vertices choose opposite signs arbitrarily. Piecewise
linear interpolation defines an odd scalar function.
Its zero set modulo the antipodal action consists of
disjoint simple polygonal circles, missing graph vertices
and crossing exactly the $m_\varnothing$ disagreeing edges.
If necessary use the same subdivision and its opposite
on the two lifts of each projective edge.

At least one of these circles is noncontractible. Indeed
a general path in the sphere from a positive vertex to its
antipode crosses the zero set an odd number of times, whereas
a closed projective path crosses any contractible simple
circle evenly. Lift a noncontractible zero circle starting
in a face of $\widehat G$. One circuit ends in the antipodal
face and crosses at most $m_\varnothing$ graph edges. This
proves (3). Empty graphs and isolated vertices may be handled
by adding an arbitrary antipodal pair of triangulation
vertices. Both sides then vanish in the absence of other
edges.

In particular if (3) vanishes there is a **unique** face
invariant under $\iota$. Two such faces would supply disjoint
noncontractible projected loops. Every missing low target
would have its entire dual great circle in that one face.
Even in this case, for any chosen face $F$ all targets whose
dual great circle visits $F$ have multiplicity at least
$\operatorname{dist}_{\rm dual}(F,\iota F)$ at general points.
Take the half of the great circle from a point in $F$ to its
antipode. A connected face with several vertical switch
vertices on its frontier can give many such covered lines.
If this face contains two points on the vertical meridian
with compatible lifts $(1,0,-a_1),(1,0,-a_2)$, then **all**
intermediate vertical lines give that lower bound, since
every corresponding dual great circle separates the two
points and so intersects the face. Opposite lifts give the
complementary exterior strips instead.

The formula also counts compulsory **other** responses
besides the ones seen in a local fan. At a common vertex
$v$ take two points $p_-,p_+$ in faces $F_-,F_+$ of
$\widehat G$ on opposite sides of $v$ along the same target
great circle. Choose the short arc to contain the chosen
lift of $v$ and no antipode of that lift. Suppose $k$ distinct
regular germs through $v$ are transverse to that circle.
Then every sufficiently close general target has at least
$$
             k+\operatorname{dist}_{\rm dual}(F_+,\iota F_-)
                                                                    \tag{4}
$$
genuine lines. Indeed vary the two points continuously along
the nearby target circles inside their respective open faces.
The initial short arc still crosses the $k$ local germs.
The remaining arc to the antipode of the first point must
cross the graph at least the stated distance. No projective
crossing is counted twice on this half-circle. The estimate
takes $k=7$ at a general vertical crossing of §1, even when
more than seven germs meet there. The second summand is
computed on the **entire** joined graph. Endpoints near
the vertex do not require controlling how a branch is
continued around that graph.


## 8. Return paths give other programs on the limiting line itself

The following test can be used on the 57 circle before doing
any continuation in 48 or 54. Suppose no global coverage
has yet been proved by (3), so every component is balanced.
At a common vertex retain $k$ transverse germs, for example
the seven from §1. Suppose $j$ of these can be followed
around edge-disjoint loops which return to the vertex on
the other side of the same germ without meeting the vertex
in between. The loops need only be edge-disjoint away from
their common vertex. They may use different histories.
Then for a general low target on the common line itself
there are **at least $j$ additional genuine lines** through
the target, away from the common vertex. At nearby general
points the number is at least $k+j$. If (3) is positive
instead, the whole low plane is covered.

Indeed fix a target great circle through the vertex,
transverse to all $k$ germs. On the unit lift of each loop
the two ends approaching the vertex have opposite signs,
because the loop has positive transport and the chosen
germ crosses transversely there. The part away from the
vertex therefore supplies another crossing. A general
point on the common line avoids all other finitely many
vertex lines. The crossings occur on different open
edges. There are only finitely many possible tangencies
through a fixed dual vertex on the nonlinear plane
curves. The projection from that vertex is nonconstant
on every irreducible component and has only finitely
many ramification points on the normalization. Avoid
those as well, so that the additional lines are
genuine regular ones. They persist under perturbation
and are independent of the $k$ near-vertex crossings.
One can also apply the same sign argument whenever the
other crossings are known only on compact subarcs of
the returns. If these arcs overlap, only edge-disjoint
returns are counted here.

A practical sufficient test for one return is that a
normalized real circle supplies a simple passage at the
chosen vertex, and that no other point on that circle maps
to this projective line. A path in its image away from
the vertex joins the two sides and can be shortened to
a simple return. If two different continuations between
vertices have opposite transport, no test of further
returns is necessary by §3. Repetition of a flag under
exchange of the two marked products, or under different
fifth-product input choices with the same effective image,
cannot by itself establish this sufficient test.


## 9. The fourteen ends without a choice of returns

There is a sharper form of the return test that uses only
connectivity after deleting a common vertical vertex $v$.
Assume again that the global graph is balanced. In a fixed
continuous unit lift of its component, use at $v$ the
representative proportional to $(1,0,-a_*)$. The seven
local graphs have equations $A=eB+v_j(e)$ and the listed
thresholds $b_j=-v_j'(0)$. At the target $(a_*,B)$ with
$B\ne b_j$ the two incident signs on the ends are
$$
       -\operatorname{sgn}(B-b_j)\quad(e>0),\qquad
       +\operatorname{sgn}(B-b_j)\quad(e<0).
$$
Mark these fourteen ends on the graph cut open at $v$.
Use their local signs in the chosen continuous lift.
Every additional incident end can either be included
with its own sign or omitted. No global arc orientation
is needed on this balanced component.

The ordinary minimum cut separating the two classes of
ends in the cut-open graph gives a lower bound $j(B)$
on **other** genuine lines through a general point of
this vertical line. This follows by using edge-disjoint
paths and truncating each sufficiently close to the
vertex so that both endpoint signs are strict. The same
argument as in §8 gives at least $7+j(B)$ responses at
nearby general points. The fourteen-end bound is constant
between consecutive thresholds. In particular if the
two sides of even one of the seven branches lie in the
same component after removing $v$, then $j(B)\ge1$ for
every $B$ off those thresholds. More generally if any
component contains both signs from any of the fourteen
ends at that $B$, there must be a nonlocal response.
Checking for zero requires only the connectivity partition
of the fourteen ends, with no pairing information.

Consequently, except for the finitely many nongeneral
points on the vertical line, a failure of actual attainment
there requires a separation of all fourteen ends by the
same one of just eight threshold patterns, up to simultaneous
sign reversal. This consequence holds under the balanced
assumption. In particular if even one of the incident
57 germs stays connected around the rest of its own real
curve or by passing through other history switches, a
limiting-only obstruction at general points on that vertical
line is impossible.

## 10. Including all 21 horizontal histories in the same graph

Adjoin to $G$ the points $[0:1:-b]$ for $b$ in the **entire**
closed horizontal section of [QUARTIC-COMPETITION](QUARTIC-COMPETITION.md),
retaining the pole. Keep the high block and $D$ general.
This inserts closed intervals and possibly isolated points
on one projective line. The old tilted graph meets this line
in finitely many points by nonlinearity. Subdivide at them
and at the finitely many ends and exceptional values on
the horizontal arcs. On a general horizontal arc the line
has an ordinary real program, locally varying in the high
entries, $D$ and $b$. Indeed the image of each of the
21 parameter maps to these entries is semialgebraic.
The difference between closure and image and the critical
values have strictly smaller dimension, hence finite fibers
over the general fixed block. A regular section there,
together with its free quartic readout, gives a regular
program at the ordinary intersections used in §2.

The cut bounds (1) and (3) and the exact maximum in (2)
on **compact affine rectangles** hold for this enlarged
graph. For (2) the one extra projective line component
poses no difficulty. Its pairing with any finite target
vanishes at only one of its points, since the coefficient
of $b$ is $-1$. The local finite-zero argument and a finite
subcover on the rectangle therefore still apply. We do
not require that argument at the projective point
$[1:0:0]$ of the target plane, whose pairing vanishes on
the entire added line.

In particular take any compact rectangle containing the
bounded untested region from LOW-PLANE-56 in its interior.
The minimum on that rectangle in (2) for the enlarged graph
is zero **if and only if** the two kinds of open intervals
in QUARTIC-COMPETITION §2 overlap. In one direction use
an ordinary point of the open intersection. In the other
direction a general target avoids all exceptional vertex
lines and tangent values, so a count of zero misses even
the closed line set. This gives a count using horizontal
and tilted readouts simultaneously, including any common
limiting lines exactly once. It does not require that
individual tilted cuts be complete before adding the
horizontal arcs.
