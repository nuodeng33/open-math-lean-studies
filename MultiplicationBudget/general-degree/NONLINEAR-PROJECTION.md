# Nonlinear projections and the entire inverse problem on the general fiber

Use one of the five polynomial charts and its finite fold
hypersurface $D$ in [TANGENT-FIELDS](TANGENT-FIELDS.md).
Let $X=\mathbb A^N$ be its active target in degree $n$, so
$N=n-5$, and the weights are $2,3,\ldots,n-5,n-3$.
Let $K=\mathbb C(X)$ and $L$ the function field of a **single**
generic inverse. At six this is the ordered chart. At seven
and eight history 39 it is the polar chart. The full seven-gate
ordered statement follows below as well.

Let $P:X\dashrightarrow\mathbb A^s$ be a dominant rational map
with $s<N$, and set
$$
    k=\mathbb C(P_1,\ldots,P_s),\qquad K_* = K\,\overline{k}
$$
inside a fixed algebraic closure of $K$. Thus even after taking
all algebraic choices on the projected data, the original target
coordinates are still available. The degree of a function of an
inverse refers to its algebraic degree over these fields.

## 1. Projection theorem

Assume at least one of the following.

1. $P$ is regular and of rank $s$ at the monomial.
2. Write $P_i=p_i/q_i$ with polynomials in the active coordinates.
   Denote by $b_i$ the sum of their two maximal weighted degrees.
   There is an $s$-column nonsingular minor of the rational Jacobian
   on an index set $I$, and a column $j$ outside $I$, such that
   $$
                    \sum_i b_i\le w_j+\sum_{a\in I} w_a .              \tag{1}
   $$
   The denominator can be one. Under this hypothesis the map need
   only be defined generically.

**Theorem.** The rational map restricts dominantly to $D$,
and the fields $L,K_*$ are linearly disjoint over $K$. In
particular
$$
                  [LK_*:K_*]=[L:K].
$$
The same holds for every intermediate field of $L/K$. For
example a nonconstant algebraic choice of a normalized inverse
quantity outside $K$ cannot become single-valued rationally
by adjoining all the inverse data at $P(X)$.
Here and below a quantity is assumed to be a rational function
of one of the original inverse sheets. The result imposes no
equality of registers and no transport of readout directions.

For a sufficient numerical version of (1), take the sum of the
$s$ smallest weights and add the largest weight of the source
target. Any independent $s$ columns can be extended by one
column to attain at least this sum. Indeed if the largest
column already occurs, the remaining $s$ columns after extension
have at least the sum of the $s$ smallest weights. Otherwise
extend by that largest column. We get the following bounds.

| Projection of active targets | $s$ | Sufficient upper bound on $\sum b_i$ | Sum of ordinary output weights |
|---|---:|---:|---:|
| $44\to32$ | 27 | 446 | 406 |
| $56\to44$ | 39 | 872 | 820 |
| $56\to32$ | 27 | 458 | 406 |

This includes every dominant polynomial comparison in which each
resulting coordinate has weighted degree at most its own output
weight, even if the derivative drops rank at the monomial.
It also includes rational maps of arbitrarily large degree by the
first hypothesis when the indicated differential is onto.
We use the 56 assertion here only for history 39.

**Proof of dominance.** In the first case, if the restriction
were not dominant, the differential on the tangent space of $D$
would have rank below $s$ at a general smooth point.
The ambient differential has full rank there because it does so
at the origin on $D$. Its kernel would be contained in the tangent
space. Choose a nonzero kernel vector field regular at zero and
nonzero there by solving with an invertible minor and taking one
other coordinate constant. Clear denominators by a polynomial
nonzero at zero. We have obtained a polynomial vector field tangent
to $D$ and nonzero at zero, contradicting TANGENT-FIELDS.

In the second case use the one-forms $\omega_i=q_i\,dp_i-p_i\,dq_i$.
On $I\cup\{j\}$ take the alternating vector of maximal minors of
these $s$ rows and set the other entries to zero. It is nonzero
and annihilated by every $\omega_i$. If the rows lose rank on
$D$, the field vanishes on $D$ and is tangent. If they have full
rank there but a denominator vanishes identically on $D$, the
corresponding $\omega_i$ at general points is a nonzero multiple
of $dq_i$ and its kernel is tangent to $D$. In the remaining
case the map is defined with full rank generally on $D$.
Nondominance of its restriction again makes the field tangent.

The component at column $a$ has maximal weight at most
$\sum b_i-\sum_{l\in I\cup\{j\}} w_l+w_a$.
Hence under (1) every nonzero homogeneous part of the field
has nonpositive weight. Tangency splits into homogeneous parts,
so this field would have to be a nonzero constant multiple of
the Euler field. If $s<N-1$ this contradicts the omitted columns.
If $s=N-1$, every $P_i$ must be invariant under dilation.
Reduce each fraction to coprime polynomials. Invariance makes
the numerator and denominator homogeneous of the same weight
$d_i$. Indeed they must each change by the same constant factor
under every nonzero dilation by coprimality. In a nonzero
Jacobian term for $I$, row $i$ uses a derivative with respect
to a distinct column $a_i$ in $I$. Hence $d_i\ge w_{a_i}$.
The sum of the original $b_i$ is at least $2\sum_{a\in I}w_a$,
strictly greater than the right side of (1) since even the
largest weight is less than half the total in all three degrees.
This again contradicts the hypothesis. This proves at once that the
restriction is defined generically and dominant.

**Proof on inverse fields.** Let $\Omega$ be the normal closure
of $L/K$. Each extension of the valuation of $D$ to the common
algebraic closure has inertia acting trivially on $\overline{k}$.
Indeed dominance means that the valuation is trivial on $k$.
It stays trivial on its algebraic closure. Two different elements
of this closure therefore have different reductions.
Inertia fixes $K_*$, so the group over $K_*$ acting on
$\Omega$ contains the normal subgroup generated by the inertia
of $D$. One can equivalently work in finite normal extensions
and use the surjection on inertia under restriction in
characteristic zero.

This subgroup is transitive on the sheets of the chart by
[the ordered proof at six](../degree32/function-field-abc/JOINT-MONODROMY-15/README.md),
[the polar proof at seven](SEVEN-GENERIC-FIBER.md#5-the-finite-fold-subgroup)
or [history 39](CRITICAL-39.md#4-projections-and-the-normal-subgroup-of-the-fold).
For clarity, transitivity follows by taking a polynomial element
in the fixed field intersected with $L$. Near a general point of
the unique critical divisor it is even in the local fold coordinate.
All target derivatives of the element are therefore regular there.
They have no other possible pole, and belong to the same polynomial
intersection. Each derivative lowers maximal weight, including when
there is a zero-weight parameter. Induction followed by integration
of a closed polynomial one-form puts the element in the target
polynomial ring. Multiplication by a denominator on the target
puts any element of that intersection into this polynomial case.
This argument permits simultaneous ramification of other sheets.
Transitivity gives the asserted equality of degrees. Restricting
linearly independent sets to any intermediate field gives the last
claim. $\square$

One may add independent passive coordinates to the domain and
to the coefficient field $K$, including the four free readouts.
For the first hypothesis retain regularity and full differential
rank at a base point over the monomial, and require the kernel
to contain a vector with a nonzero active
component. The fold is then a cylinder. Construct the same tangent
field and specialize the passive coordinates at that base point,
retaining the active components. This contradicts the original
tangent theorem. For the second hypothesis one can work over
the field of passive coordinates when the required independent
columns are active. If passive parameters are themselves known
to the projected solver, include them among the projected
coordinates when checking the first hypothesis.

## 2. How much of the splitting fields can be shared

At 44 use the [full action on ordered inverses](TERMINAL-MONODROMY-44.md)
$$
                G=D_8^M\rtimes S_M,\qquad M\ge41 .
$$
Here $M$ counts unlabelled solutions and $D_8$ has order eight.
In this full group the projected-data extension $K_*$ leaves at
least the subgroup
$$
  G_0=\ker\left(G\longrightarrow D_8^{\rm ab}\right),
  \qquad (g_1,\ldots,g_M;\pi)\longmapsto\prod_i [g_i] .             \tag{2}
$$
In particular even the **ordered** inverse degree at 44 is
unchanged. When $n=32$, for the joint three-chart extension with group
$W_a\times S_b\times W_c$, at least
$W_a^+\times S_b\times W_c^+$ remains. In both cases the full
splitting field can share with $K_*$ at most an elementary
abelian quotient of order four. The claim concerns the
possible common field. It does not assume the two residual
characters are independent over $K_*$.

For (2), the ordinary finite fold exchanges two blocks and
only those, without other simultaneous label changes, by the
cited fold theorem. Its order is two and the labels within
the two blocks are paired inversely. Conjugating identifies
one such element with a pure transposition. Its normal
closure contains every pure permutation and each product of
$g$ at one coordinate with $g^{-1}$ at another. Commuting two
of these latter elements with just one index shared gives
every commutator on that index. These generators give exactly
(2), as is seen first on the abelianized coordinates and then
on their kernel. At 32 use the three distinct finite fold
inertias, as in the joint proof. The same projection theorem
applies separately to all three hypersurfaces.

There is a useful stronger form. For $G=A^r\rtimes S_r$ with
$A$ equal to $D_8,C_2$ or the trivial group, put
$$
     P_r=\{(g_i)\in A^r:\prod_i[g_i]=1\text{ in }A^{\rm ab}\}
                \rtimes\mathfrak A_r .
$$
If $r\ge5$, this is perfect, acts transitively on the ordered
sheets, and has no proper subgroup of index $<r$.
Indeed the normal closure of $\mathfrak A_r$ **in** $P_r$ is
$P_r$. To get a two-coordinate difference, conjugate an even
permutation sending one index to the other by a tuple supported
on the first index and a third index which the permutation fixes,
putting $g,g^{-1}$ there. Compare with the original permutation.
The two-coordinate differences generate the displayed kernel as
above. The alternating group is perfect, so the normal closure
is perfect. Any action on fewer than $r$ points kills the
alternating group by simplicity and the group orders, hence
kills the normal closure. Transitivity uses the freedom to
alter a chosen block and compensate on another.

Consequently at 44 even after adjoining $K_*$ one may interleave
arbitrary radical towers and arbitrary steps of degree at most
40 and still retain the full individual ordered and unlabelled
degrees. Indeed a step of index below $M$ preserves $P_M$ by
the subgroup bound, and a solvable normal extension preserves
it by perfectness. Apply this successively. At six the corresponding
uniform bound is 28, since the [axis orbits](READOUT-RIGIDITY.md#2-the-only-common-quadratic-of-the-directions)
give $a\ge32,\ b,c\ge29$. For A each of two different ratios
contributes sixteen different octic directions. At B and C
the cubic orbit contributes 29. These are bounds on distinct
unlabelled blocks.

## 3. Two-way application at 44 and 32

In addition to §1 assume $P:44\to32$ has geometrically integral
generic fibers on the active **target** space, or equivalently
that $k$ is relatively algebraically closed in $K$.
This holds, for example, for coordinate projection after
invertible triangular polynomial changes, including truncated
formal powers and logarithms with invertible linear part.
Then base change from $k$ to $K$ preserves the full joint
lower group. By (2), adjoining the **whole** upper splitting
field can cut the lower group only by an abelian quotient.
Thus the product of the three lower perfect subgroups still
acts. This leaves each lower ordered inverse degree intact,
even under the subsequent steps of degree at most 28 above.
Conversely all lower solutions taken together are already
algebraic over the projected data, so §2 applies to the upper
solutions without this additional relative-closure assumption.

For example, no recipe taking finitely many algebraic choices
over the projected degree-32 coefficients, all degree-44 input
coefficients and those additional small-degree operations can
supply the full seven-gate inverse generally. This excludes a
finite menu of such formulas working on a real open set.
Indeed an open real instance of a generically finite algebraic
matching gives a dominant component of the complex incidence,
hence a solution over one of the indicated field towers.
No matching of intermediate spaces is required.

## 4. Real consequences and scope

If a smooth separating patch of an actual open gap belongs to
one of the finite fold hypersurfaces in §1, every projection
covered by that section has full differential on a dense
open subpatch of the wall. A smooth real open piece of an
irreducible hypersurface is Zariski dense. At each such point
a curve **within the projection fiber** crosses from the
cheaper chamber to the expensive one. In fact the ambient
and restricted differentials are both onto, leaving a kernel
direction transverse to the wall. Thus even full knowledge
of the projected input and all its inverse solutions cannot
tell which of these two real costs occurs along that fiber.
This statement requires an exposed finite wall. It does not
supply one or rule out gaps bounded only by escaping solutions.

In particular (1) here and the [readout-direction obstruction](READOUT-TRANSFER.md)
are different tests. This theorem allows changes that move
every readout direction, but it excludes recovery of individual
algebraic inverse data. It does not exclude an existential
argument using inequalities or topology that propagates
nonemptiness of [the open gaps](TYPICAL-COST.md) without
recovering any branch.
