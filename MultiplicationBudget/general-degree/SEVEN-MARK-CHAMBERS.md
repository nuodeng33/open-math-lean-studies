# How 21 real pairs share their first three products

Use the second [seven-position example](SEVEN-MARK-MAX.md).
For an ordinary centered monic polynomial $Y$ near the example
there are 21 local real analytic programs, one per unordered pair
of marks. The count below is of distinct **three-product spaces**
among these 21. It is also the number of distinct weak points here.
All of the programs exist throughout the neighborhood.

**Theorem.** The only counts are
$$
                            1,\ 16,\ 17,\ 19,\ 21 .
$$
They all occur with only $Y_3,Y_5,Y_6$ varying.
On every sufficiently small sphere about the example in these three
coordinates the coincidence graph has **840 vertices, 1,820 edges
and 982 complementary regions**. In every complementary region
there are 21 different three-product spaces. At an interior point of
an edge there are 19. At vertices the counts are 16 and 17. The
sphere center has one.

In the full centered monic target the one-space locus is smooth
of codimension three locally. Prescribing any of the other forty
entries in a sufficiently small open box fixes exactly one nearby
choice of $Y_3,Y_5,Y_6$ on that locus. On the open set of distinct
spaces all 21 remain available when leading and next coefficients
are also permitted to change. This is the ordinary Euclidean
topology with degree fixed at 44. We do not count programs outside
the neighborhoods specified in the example.

## 1. Five equations force all seven

In the local coordinates $(Y,d,e)$ of the weak point let $f_i$
denote the seven real test functions obtained after solving for
the positions. Each pair $f_i=f_j=0$ has a unique local graph over
the target. Any $k$ specified test functions, $1\le k\le5$, have
independent derivatives even on $(d,e,Y_3,Y_5,Y_6)$ by the
verified minors. In particular at each nearby fixed $Y$ the seven
curves in the $(d,e)$ plane meet pairwise transversely where they
intersect.

In fact **any five simultaneous zeros imply all seven** nearby.
For clarity, the leading coefficient relation
$\mathcal N_2=W_L\Delta_2$ follows identically from $q(W)$.
Hence at every weak point the error vector is a matrix times the
five coefficients
$$
       (\mathcal N_0,\mathcal N_1,\Delta_0,\Delta_1,\Delta_2).
$$
Its row at position $\lambda_i$ is
$$
 (1,\lambda_i,-z_i,-z_i\lambda_i,(W_L-z_i)\lambda_i^2).
$$
All five coefficients vanish at the example. Independence of any
five differentials of errors there therefore forces the corresponding
five-row matrix invertible. This persists after shrinking. The claim
follows by multiplication. A related [general rank argument](SEVEN-MARK-BOUND-CHECK.md)
works without our particular choice of example.

Consequently the possible numbers of accepted positions at **one**
nearby varying weak point are $0,1,2,3,4,7$. To get exactly a
prescribed subset of size at most four, take its common zero
manifold and avoid the proper hypersurfaces imposed by each of the
remaining entries. The empty subset uses the complement of the
seven hypersurfaces. The central point realizes seven.
This count differs from the number of distinct spaces over a
prescribed target. In particular a zero in this count coexists
with all 21 programs for that target.

## 2. The 35 coincidence hypersurfaces

For each subset of at least two labels impose their simultaneous
zeros and project to $Y$. Any chosen pair identifies its graph
locally with target space, so the projection is an embedding.
This gives codimensions $1,2,3$ for sets of three, four, and five
or more labels respectively. These codimensions hold on the
three-coordinate slice by the same minor checks. The common locus
for five or more labels is identical by §1. In the slice it consists
locally of the central point.

Every coincidence of two different pairs forces at least one triple.
Indeed at the same three-product space they use the same weak point,
and every root represented by either pair satisfies its test there.
Conversely a subset of $k$ successful positions at the same weak
point identifies all $\binom{k}{2}$ pairs there.

Write $D_i$ for the row of $df_i$ restricted to $(d,e,Y_3,Y_5,Y_6)$.
For a triple take the $3\times5$ matrix of these rows. Its first
two columns have rank two. Their cross product, applied from the
left to the remaining three columns, yields a nonzero normal of
the projected triple hypersurface in the slice. This follows by
eliminating the two weak parameters in the three linearized
equations. The [first verification](seven_mark_max.py) checks
the following facts.

* Every two of the 35 normals are independent.
* A triple of these normals is independent whenever the three
  label sets together use at least five labels. There are 6,405
  such choices. The other 140 consist of three triples on four
  labels. They have rank two since all three hypersurfaces contain
  the projected quadruple locus of codimension two.

The [second verification](seven_mark_direct.py) uses the two
rows for the prefix coefficients $d,e$ in each actual inverse
instead. Subtract these rows between pairs $ij$ and $ik$ at a
triple $ijk$. The differences vanish on the tangent space of the
triple locus. At least one difference is nonzero on the slice by
the modular test, hence gives the same normal up to scale. The
two methods use different primes and different parameters.

If two triples have two labels in common, the uniqueness of the
shared pair makes their intersection precisely the corresponding
quadruple locus. All four triples on those four labels therefore
have the same pairwise intersection. For three triples using at
least five labels, the codimension-three intersection contains
the common seven-label locus and has the same dimension. These
two sets are smooth submanifolds, hence agree as germs. The
conclusions apply simultaneously on a small neighborhood because
there are only finitely many choices.

## 3. Counting the regions

On the three-dimensional slice every triple surface is smooth.
Its intersection with a sufficiently small sphere is one smooth
simple closed curve. Each pairwise intersection curve in the slice
meets the sphere twice. One proof writes each germ as a graph over
its tangent subspace. On this graph the derivative of squared norm
in a radial direction at distance $r$ in the subspace is
$2r+O(r^2)>0$ uniformly in direction. Rescaling to the tangent
configuration also preserves all the transverse crossings.
The incidence result in §2 excludes any other coincident vertices.

* There are $\binom74=35$ quadruple loci. Each supplies two
  vertices of valence eight.
* Of the $\binom{35}{2}=595$ pairs of curves, $35\binom42=210$
  belong to these quadruple loci. Each of the other 385 pairs
  supplies two vertices of valence four.

The graph is connected since every pair of circles meets. Thus
$$
 V=70+770=840,\quad
 E=(70\cdot8+770\cdot4)/2=1820,\quad
 F=2-V+E=982 .
$$
At a single triple, three pairs use one space, losing two from 21.
At two ordinary triples sharing at most one label, the two groups
of three pairs are disjoint, losing four in total. A quadruple
combines six pairs into one, losing five. All pairs agree at the
common seven-label locus. Section 2 exhausts the possibilities,
also off the slice. This proves the claimed counts.

In particular these 982 regions are separated by equalities of
spaces used by continuing programs. They all have regular real
solutions. The calculation provides no component count for the
complement of the real image.
