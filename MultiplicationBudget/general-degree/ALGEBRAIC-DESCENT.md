# Independence of all six-gate inverse sheets from seven-gate algebraic data

We use the three full complex inverse systems of degree 32 in
[JOINT-MONODROMY-15](../degree32/function-field-abc/JOINT-MONODROMY-15/README.md),
abbreviated JM, and the polar seven-gate chart of
[CUBIC-LINE](CUBIC-LINE.md). Work over the complex numbers.
The statements are obstructions to algebraic descent. They impose
no finiteness restriction on the real parameters of a true program.

## 1. Two forms of the result

Let $P$ be a general degree-32 target. Denote the three exact ordered
inverse degrees by $2a,b,2c$. The joint splitting group over the
target field is
$$
               \mathfrak G=W_a\times S_b\times W_c
$$
by JM. Here $W_d$ is the group of all signed permutations on $d$
pairs. JM §6 gives $a\ge260,b\ge890,c\ge6$. The following changes
do not lower this joint group.

* **Any upper sheets, arbitrary proper linear projections.**
  Start with a centered monic general degree-44 target. Take any
  surjective affine-linear projection of its coordinates to the
  27 essential centered monic degree-32 coordinates (or to all
  31 centered monic coordinates). Adjoin the full splitting field of the polar seven-gate
  inverses of the original target. More generally one may project
  first to any smaller affine-output family killing a nonzero core
  direction and then apply any dominant rational map to the lower
  target with relatively algebraically closed target field in that
  intermediate field. This includes division by any fixed monic
  degree-12 polynomial followed by centering, since the quotient
  has fixed next coefficient and the remaining map is affine
  triangular and surjective.
* **All upper inverses, arbitrary fixed division in uncentered
  coordinates.** Choose any fixed monic degree-12 divisor $D$.
  Let $Y$ be a general monic degree-44 polynomial, **allowing**
  its next coefficient to vary, and take $P=\pi_D(Y)$ by ordinary
  polynomial division. Even adjoining the entire splitting field
  of the upper polar inverses leaves the joint lower group unchanged.
  The same holds for any finite family $Y_i=D_i P+R_i$ built on
  the same general uncentered monic $P$, with each $D_i$ fixed
  arbitrarily and $R_i$ a general constant in $\Pi_{11}$. One may
  instead take independent varying remainders. Nonzero leading
  coefficients are restored by scaling.

In both statements one can then take any tower of radicals,
interleaved even with arbitrary algebraic choices of degree at most
five at each step. The three ordered inverse degrees and the two
unordered pair degrees stay unchanged. Thus no selection from a
finite menu of such constructions can yield a six-gate inverse on
a real open set, even with different formulas for different upper
sheets or lower charts. In the second statement the upper sheets may
all be known at once. No common registers, prefix, or handedness of
the lower chart are assumed.

## 2. The centered case

For a single upper inverse use [SEVEN-GENERIC-FIBER §4](SEVEN-GENERIC-FIBER.md). If the four free readout rows are
included, we may replace their source coordinates by their output
coordinates via a triangular polynomial change. A linear projection
to at most 31 coordinates kills some nonzero direction in the
39-dimensional core. Quotient first by that direction. Over the
field of those 38 projected outputs and the four independent free
ones, the polar source function field is regular. The remaining
affine projection is purely transcendental on function fields.
An arbitrary regular field extension in place of that projection
works as well, by transitivity of relative algebraic closure in
characteristic zero. Hence the lower target field remains relatively
algebraically closed in the upper parameter field. Every finite
Galois extension of the lower target field is linearly disjoint
from this extension. For the whole upper splitting field one needs the additional result
of [TERMINAL-MONODROMY-44 §6](TERMINAL-MONODROMY-44.md). It gives
the same regularity after taking the normal closure, by the three
inertia classes. This proves the full first assertion. See also
[the many-query version](TRANSLATED-QUERIES-44.md).

## 3. The upper branch locus is translation invariant

Restore the free next coefficient at degree 44. Writing
$Y(X)=Y^\circ(X+b)$ expresses the target as an independent centered
monic target and one scalar. Center the upper circuit problem before
using polar coordinates. Its splitting field is the splitting field
over the centered problem with the purely transcendental variable
$b$ adjoined. Thus one may take an open set where every upper
algebraic sheet is unramified, with excluded closed set a cylinder
in $b$. Every irreducible divisorial component of this exclusion
is invariant under arbitrary input translation. This includes all
possible finite ramification from unbounded inverse parameters.
The assertion needs neither a list of upper critical divisors nor
a proper polynomial parameterization. The same observation applies
to any finite algebraic data intrinsically attached to the centered
upper target and then transported by translation.

The coordinate change $Y=DP+R$ is an affine isomorphism between
the full monic target space and the product of the monic degree-32
space with $\Pi_{11}$. Consider the following five irreducible
divisors in the lower target, restored from JM by free readouts and
translation.
$$
              \Delta_A,\Delta_B,\Delta_C,\Sigma_{C,1},\Sigma_A.
$$
The first four are independent of the centered quartic and
transverse to the centered cubic at a general point. The fifth
is independent of $P_{12}$ and all rows through 10, and is
transverse to $P_{11}$ at a general point. These are precisely
the normal tests and independence of JM §4. Each divisor pulls
back to an irreducible cylinder in $(P,R)$.

None of these five cylinders in $Y$ is invariant under input
translation. To prove this take a centered monic $P$ on the
indicated divisor. For $Y(X+t)$ its quotient varies initially by
$$
             \delta P=P'+[D'P/D]_+.
$$
Indeed the derivative of the remainder has degree below 12.
The next coefficient changes at rate 44. Recenter the quotient,
which changes the displayed velocity to
$$
              \delta P^\circ=-\frac{12}{32}P'+[D'P/D]_+.        \tag{1}
$$
Since $D'/D=12/X+O(X^{-2})$, variation of $P_j$ changes
$(\delta P^\circ)_{j-1}$ at rate $12-12j/32$ and does not
change any higher velocity. On the first four divisors vary
the free $P_4$, giving slope $21/2$ at row 3. On the fifth
vary $P_{12}$, giving slope $15/2$ at row 11. In either case
the normal and the higher velocities remain fixed in this variation,
and all lower velocity entries have normal weight zero. Therefore
the translation direction fails tangency at some smooth point of
each cylinder, proving noninvariance for every fixed $D$.

Consequently the general point of each cylinder lies outside the
upper exclusion set. For a fixed general $R$ the same holds at
the general point of each lower divisor. The exceptional set of
remainders for which the whole divisor would be excluded is
proper algebraic, by expanding the defining equations in the
coordinate ring of the divisor. For a finite list of such $D_i$
apply this argument to each upper problem. All conditions are
open dense and are fulfilled for a general choice even of a
single shared remainder when desired.

## 4. Full disjointness including the sign characters

Let $M$ be the lower joint splitting field and $U$ the compositum
of the indicated upper splitting fields over the common base.
Extra independent remainders give only pure transcendental base
changes of the lower group. In the subgroup of the lower group
fixing $M\cap U$, take the inertia elements of the five lower
divisors. They belong to this subgroup because $U$ is unramified
there, as just proved. Equivalently a sufficiently small complex
meridian acts trivially on all upper sheets. This subgroup is
normal since both splitting fields are Galois. By JM §3 the
normal closures at the three finite folds contain
$$
               W_a^+\times S_b\times W_c^+ .
$$
The only characters left are the two total sign changes. At
$\Sigma_{C,1}$ the C sign is odd and the A sign even. At
$\Sigma_A$ the A sign is odd. Their images thus generate both
characters by JM §4. This gives the whole joint group and
$M\cap U$ is the base field, as claimed. This second proof does
not use the computer calculation in SEVEN-GENERIC-FIBER.

## 5. Consequences and limitations

The product of the two even-sign groups semidirect their
alternating groups and the middle alternating group is perfect,
as in JM §6. It acts transitively on every ordered and unordered
list under consideration. It remains in the group after solvable
extensions. It also remains after any single extension of degree
at most five. Indeed the action on the at most five conjugates
would give a map to $S_5$. An alternating factor of degree at
least six has no nontrivial such map, by simplicity and order.
The even-sign factors are generated by their commutators with
the respective alternating groups, so they also act trivially.
Repeat this argument through any finite tower, treating a radical
step as a solvable extension since the constants contain every
root of unity.

For finite formulas on a nonempty real open set one can remove
denominator and branch exceptions and use the identity theorem
on finitely many algebraic germs, as in JM §6. A successful branch
would supply a lower inverse in a field just excluded. The
normalization of raw generic circuit data, when given, uses
ordinary changes of basis and factor exchanges. A raw input
may of course carry extraneous choices not determined by a polar
inverse. No claim is made for auxiliary data chosen *using* the
desired lower solution. Independent transcendental parameters
do not affect the assertions.

Most importantly the obstruction is to **algebraic selection**
of lower sheets using those operations. It is compatible both
with existence and with nonexistence of a genuine lower open
gap. It does not justify replacing a real quantifier by an
algebraic generic point. A full test of real orderings, or a
topological existence argument not extracting a branch by such
a formula, lies outside this obstruction.
