# The collision counts on a transverse sphere

This is a local consequence of [NIL-FIVE-44](NIL-FIVE-44.md), at
its rational target $W_*$ with all five simple positions. Use the
same neighborhoods and the same convention of counting distinct
pure quintics. The example here differs from the repeated-position
example in [NIL-COMPENSATION-44](NIL-COMPENSATION-44.md).

**Claim.** The only counts sufficiently near this five-position
target are $1,5,6,8,10$, and all five occur. Take any three-dimensional
affine slice through $W_*$ transverse to the locus of simultaneous
fivefold coincidence. On every sufficiently small sphere in that
slice the collision curves form a connected graph with 40 vertices,
100 edges and 62 complementary regions. The count is ten on those
regions, eight on the open edges, and five or six at the vertices.
The center has count one.

**Proof.** Work on the weak solution manifold of dimension eleven
with coordinates given by target and two shape coordinates as in
§3 of NIL-FIVE-44. Denote its five independent residuals by
$E_1,\ldots,E_5$. The image $L$ of the differential in the two
shape directions is a two-plane in $\mathbb R^5$, and projection
onto any two coordinates maps it isomorphically to $\mathbb R^2$.
The quotient differential from target space to
$V=\mathbb R^5/L$ is onto. Its kernel is the tangent space to
the locus of simultaneous fivefold coincidence, so restriction
to the given transverse slice is an isomorphism.

Let $p_i$ be the image of the $i$th coordinate vector in $V$.
Any three of them are independent, since a vector of $L$ supported
on three coordinates must vanish by the two complementary rows.
For a specified triple $I$, its coincidence hypersurface has tangent
plane in the slice spanned by the two $p_i$ with $i\notin I$.
Indeed the required three coordinates of the residual differential
must simultaneously vanish after adding a vector of $L$.

In the projective plane these ten tangent lines join five points
in pairs. Any three concurrent lines must share a vertex. Two
of the three pairs share an index by the pigeonhole principle,
and no three of the five points are collinear. Hence there are five
four-line vertices and $5\cdot3=15$ ordinary crossings from the
pairs of disjoint edges on each four-element subset.

The same incidences persist on small spheres. Each triple
hypersurface cuts the slice in a smooth surface through the center
and two such surfaces meet transversely in a smooth curve there.
When two triples have a common pair, uniqueness for that pair
forces both to meet at a single quadruple solution, or at the
fivefold solution. The four triples from this quadruple therefore
give the very same intersection curve. Any three lines without
a common vertex give three independent equations on the slice,
so their common zero is isolated there. These facts exhaust the
possibilities by the preceding projective calculation.

A smooth surface germ through the center meets each sufficiently
small sphere in one simple closed curve. This follows by writing
the surface as a graph over its tangent plane and using the
strict radial derivative of squared norm on each small ray of that
plane. The same argument gives two distinct points for every
intersection curve, and transversality on the sphere follows by
rescaling to the tangent configuration. Thus the graph has ten
vertices of valence eight and thirty of valence four. All ten
circles meet each other, so the graph is connected. Its edge
count is $(10\cdot8+30\cdot4)/2=100$, and Euler's formula gives
$2-40+100=62$ regions.

Finally the ten unordered pairs always have solutions locally.
One triple combines three pairs at one shape, giving count eight.
Two triples with just one common index combine two groups of three,
giving six. A quadruple combines six pairs, giving five.
All five positions together give one. No other pattern is possible
even off the slice. Overlapping triples with two common indices
force a quadruple, a quadruple and any further triple force all
five, and three triples meeting pairwise in at most one index
would need at least six indices. This proves the claim.
