# A real failure at one prefix can be repaired at another

At **each** algebraic endpoint from six through twelve products there
is a nonempty open set of targets admitting both a real realizable
terminal space and a different real terminal space that is realizable
over the complex numbers but impossible over the reals in every order.
There is also an open set with two distinct realizable spaces.
The prefixes differ already among the first four gates.

The [six-product criterion](REFLECTION-COMPENSATION.md) gives this
by three C reflections, with only a degree-nine readout change.
[A second direction](LOW-READOUT-FOLDS.md) changes just degrees
3, 5, 6 modulo free readout on real open families. Here is one test
for the repeated layers of the [other extremal words](CANONICAL-LAYERS.md).
For each row of the table below, a **general** choice of the boundary
data other than a single readout gives at least one real fold on the
readout line, and each fold gives an interval of genuine compensation.
At eight through eleven this needs only the quartic readout.

These are statements about neighborhoods and about the geometry of
the real fibers. A finite collection of such neighborhoods is not
claimed to reach every target.

## 1. The common chart and the intrinsic obstruction

Use the successive registers of [canonical_layers.py](canonical_layers.py)
with monic normalizations, replacing the second gate by
$Q=X^2(X^2+aX)$. This does not change any spaces, since removing
the $X^2$ coefficient of a previous quartic is free. Use
$e=X$ or $e=X^2+aX/2$, so $e^2$ is old. At the marked gate
replace the first of a parallel block of products of two monic
degree-h factors by
$$
                       M^2-2eD-tD^2 .                               \tag{1}
$$
Here M is an arbitrary monic degree-h input with zero constant,
and D an arbitrary lower positive input with the coefficient on the
degree-one or degree-two register of e omitted, respectively. For
the other gates use the original degree pairs and parameter order.
In a block every further product is stored minus its first member.
Take arbitrary readout weights on 1 and all registers.

| Chart | Degree | Gate | h | Next lower k | e | Readout register index | Its degree | $\deg\Delta$ |
| --- | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| 7 | 44 | 5 | 12 | 8 | $X$ | 4 | 12 | 5 |
| 8 | 56 | 6 | 14 | 12 | $X$ | 2 | 4 | 1 |
| 9 | 72 | 7 | 18 | 17 | $X^2+aX/2$ | 2 | 4 | 1 |
| 10 | 88 | 8 | 22 | 20 | $X$ | 2 | 4 | 1 |
| 11 I | 108 | 9 | 36 | 35 | $X^2+aX/2$ | 2 | 4 | 1 |
| 11 II | 108 | 9 | 36 | 34 | $X$ | 2 | 4 | 1 |
| 12 | 128 | 6 | 16 | 12 | $X$ | 3 | 8 | 3 |

For $t\ne0$ the product is realized modulo the old space with
half-difference $e/\sqrt t+\sqrt t\,D$. Its square contributes the
additional old term $e^2/t$. Thus the realization is real at positive t.
At negative t the two factors are conjugate and all registers in (1)
are real. Over the complex numbers this parametrization is dominant
on the original space family. A general half-difference has a nonzero
coordinate on e, determining $t$ as its inverse square and D by
subtraction and division. Any old vector added in (1) and subtracted
in later differences is absorbed by triangular coordinate changes
in the available linear combinations. The adjustment is in degrees
at most four, below every later head. In particular the generic
conditions from [the layer theorem](CANONICAL-LAYERS.md) continue
to apply off $t=0$.

The marked direction is necessary in every order on this open.
Indeed for the full product variety at the start of each marked
block inequality (4) of the layer theorem holds with the width
of that block, including three at twelve. Thus these directions are
the only product classes in the plane or three-space. Within the
marked direction the sign from [SPACE-DESCENT](SPACE-DESCENT.md)
is $\eta=t D_k^2$. This follows there from the unchanged multiplication
kernel, except where a new relation has arisen. In those cases the
following simpler test suffices.

If $2k>h$ and $2k-h$ is **not** an old pivot, two candidate means
$M,M'$ for the same monic class must have $\deg(M-M')<2k-h$.
In fact $(M-M')(M+M')$ has degree at most $2k$, and $M+M'$
has degree h. A difference of exactly the threshold degree is
impossible. Hence their squares have the same coefficient at $2k$.
At eight and ten the missing degrees are respectively 10 and 18.
At the remaining rows the old kernel is unchanged over the preceding
layer, so (1) of SPACE-DESCENT suffices directly. In all cases
$t<0$ and $D_k\ne0$ forbid any real generation of the same space.

## 2. Why an odd-degree pencil is forced at the indicated readout

Let $\rho$ be the indicated readout coefficient and choose a square
Jacobian of the coefficient map including t and **all** readouts.
The remaining unused parameters are held fixed. On $t=0$ write
$J=J_0+\rho A$ and $\Delta=\det J$. We give the degree bounds
before any specialization. The varying part is the differential of
the one selected register. For Q it has rank at most one, so
$\deg\Delta\le1$.

The following elementary refinement is useful. If some output
rows are constant in the pencil, restrict the variation A to the
kernel of those rows. Indeed choose source coordinates for those
rows first and expand the determinant along them. If they are
dependent, the determinant vanishes. One can further project the
varying columns modulo any independent constant readout columns
in the remaining rows, by the same determinant expansion.

At twelve all pivot heads determining the two highest coefficient
rows have next-to-leading ratio $ja$ at degree $4j$. Every change
below the head in these leading products has degree drop at least
two. Thus $Y_{127}/Y_{128}=32a$ on the leading open, also on
the boundary (1). Fixing these rows freezes a. Translate now to
make the quartic centered. The differential of the octic modulo
the old readouts through degree four ranges in the three slots
$6,5,3$, so $\deg\Delta\le3$.

At seven the monic output has next coefficient $11a$. This follows
from the degree-20 difference direction with leading term a scalar
times the product of the old registers of degrees 12 and 8.
Fix the top two rows and translate to center. Write the octic
with entries $A_6,B_5,C_3$ at degrees $6,5,3$, and the quartic
factor of the degree-12 register as $L=X^4+bX^2+cX$ modulo
constants. In the monic target the coefficients at drops $2,3,5$
are those of the fourth power of the octic times $L^3$.
Indeed the degree-24 factor agrees with the square of the degree-12
register up to a drop of four, with no correction at drop five.
Similarly the degree-20 factor agrees through these drops with
the degree-12 register times the octic. These assertions follow
by expanding the two products, as in [PENCIL-44 §2](PENCIL-44.md#2-eleven-choices-and-division).
The added terms in (1) preserve the same drop restrictions at
$t=0$. The quartic contributions in the degree-12 register have
the same property. Hold the three further target rows fixed.
The first two determine b and c given $A_6,B_5$ by coefficients
3, and the last determines $C_3$ with coefficient 4. Thus the
variation of the degree-12 register in rows $10,9,7$ has rank
at most two. Modulo the old readouts through the octic only
$6,5,3$ remain. Therefore $\deg\Delta\le5$.
All these bounds hold as identities by polynomial continuation.

## 3. From an ordinary fold to two terminal spaces

Use the notation $u,\nu,U,T$ of
[the fold criterion](REFLECTION-COMPENSATION.md#1-a-general-criterion)
with target direction $Y_3$. In each case the leading coefficient
in §2 is nonzero and
$$
                       \gcd(\Delta,\Delta' U T)=1 .
$$
The exact checks are specified below. Thus on a Zariski open of
the boundary data every real root of the determinant has the simple
fold and transversality properties. Its odd degree ensures at least
one such root. The criterion produces a second positive-t branch
on an open half-interval, regular also on a full target neighborhood.

Here these branches separate already at the indicated readout cut.
At a simple root the derivative of the determinant is the trace
of $\operatorname{adj}(J) A$, so $\nu A u\ne0$ since
$\operatorname{adj}(J)=u\nu/U$ there. All the constant readout
columns lie in the image of J. Thus $Au$, the derivative of the
selected register, is not even in the final register space at the
fold. The two source points in the local comparison differ to
first order by $t' u/U$ by implicit inversion. It follows that
their selected prefix spaces differ for small nonzero $t'$. For
example project the difference of the two selected registers
modulo the first moving prefix and divide by $t'$ to get a
nonzero limit. Prefix ranks on the boundary are open conditions
independent of the readout. They hold at general boundary data
since these prefixes precede (1).

Choose a point inside this half-interval close to the fold. The
first branch there has $t=0$ and is regular, the second is regular
with $t'>0$. Vary the same target on the two sides of the first
branch. Keep both prefix spaces distinct. All generic layer
conditions hold on a dense open in each local inverse neighborhood
after avoiding the exceptional data: the full family is dominant
off the boundary by §1, so a defining nonvanishing polynomial
cannot be identically zero on the freely varying coordinates for
general fixed unused parameters. The two terminal spaces recover
the indicated prefixes, so differ as well. The first branch is
therefore impossible in every real order on the negative side and
realizable on the positive side, whereas the second is realizable
on both. This proves the two open-set statements. For the line at
$t=0$ itself only the positive regular compensation branch is used.

## 4. Reproduction

Run [block_compensation.py](block_compensation.py) with python-flint
and assertions enabled. The [exact replay](block-compensation-replay.txt)
uses modulus 257. The trial seed is 3 with the BELLMAN recurrence.
Use creation order within each lower list. To describe the quartic
draw convention exactly, draw one coefficient for each input of the
second product, use the first as a and discard the second. At (1)
draw the lower coefficients of M, then of D excluding e's coordinate.
Readout coefficients on the positive list follow, then a free constant
and t, reset to zero. Derivative columns in source order start at
index zero. Prioritize t, then the constant and positive readouts,
then the original lower-input order. Select the first independent
columns at $\rho=0$. Hold the remaining indicated indices fixed for
the square map. Only the choice of indices is used in the proof,
not an assumption that all specializations select the same indices.

The script forms the exact pencil by reverse polynomial derivatives
at $\rho=0,1$. At nonsingular values of $\rho$ use
$\operatorname{adj}(J)=\Delta J^{-1}$. Forward propagation of
univariate jets along u checks the first derivative
$Ju=\Delta e_3$ independently and supplies the second Taylor
coefficient for T. If n is 1 at the quartic or the readout degree
otherwise, all minors have degree at most n in $\rho$ from the
varying rows, so $U,T$ have degrees at most n and $3n+1$,
respectively. Interpolation at $3n+2$ nonsingular values therefore
suffices. Nonzero leading coefficients and the coprimality test lift
as in the six-product criterion. These are classical arguments with
exact rank and polynomial certificates.
