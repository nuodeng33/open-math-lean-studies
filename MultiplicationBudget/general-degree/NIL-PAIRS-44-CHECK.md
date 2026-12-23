# Direct checks of the five-mark and compensation examples

Use the nilpotent table $U^4=0$ and the marked seven-product chart.
We count pure quintics in a sufficiently small fixed shape
neighborhood, up to exchange of the two positions. A shape here
means the four free coefficients of the pure part of $\mathsf G$.
The pure constant is fixed by division.

The conclusions of [NIL-FIVE-44](NIL-FIVE-44.md) and
[NIL-COMPENSATION-44](NIL-COMPENSATION-44.md) are compatible.
The two examples have the same base shape and different interpolation
lines. The calculation below gives three refinements.

* Near the five-simple-mark example the complete list of possible
  shape counts is $1,5,6,8,10$. All occur even with only $w_0,w_1,w_2$
  varying. Counts below ten are on collision sets.
* Near the example with four folds every count $3,\ldots,10$
  occurs on an open set even with $w_4,\ldots,w_8$ held fixed.
  In each of the sixteen complementary chambers of this slice the
  generic count is exactly the formula in NIL-COMPENSATION-44.
* On the family of contacts with both positions at infinity,
  the finite Sylvester determinant is a unit times the product of
  the three finite interpolation errors. Its nonvanishing locus
  is relatively open and dense in that seven-dimensional family.
  On the eight complementary chambers there, the generic numbers
  of distinct regular shapes are $3,5,7,9$, according to the
  three mixed signs. For this last statement even the slice
  varying only $w_0,\ldots,w_4$ suffices.

All claims are about these local chart neighborhoods. Nothing in
the argument bounds shapes outside them.

## 1. The direct computation

[The independent script](nil_pairs44_direct.py) uses the 39-variable
polynomial extension of [the secant check](NIL-SECANT-44-CHECK.md).
Write $f$ for its 39 outputs, and $S$ for the four shape outputs.
The inputs are the eleven shared variables, the intercept l and
slope r of the thirteen mark coordinates, and $\sigma,\pi$.
Use the two exact real isolations and their reductions in the
original notes.

For each listed position recover its thirteen coordinates directly
from the product. In this paragraph $v=1/u$, $x=A+Cv$ and the
coefficient of t in the second arm polynomial is d.
The pure degree-four condition gives $y=a+v-x-vd$ since
$2a^2-b=1$ at this shape. Once the four pure readouts are set,
the two pairs in the actual $U,U^2$ basis have pivots with
determinant $(1-4vx)/2$. The constants fix the other two readouts.
Solve for d using the combination of the two errors in degree one
with coefficients $(-n,k)$ in the actual basis. This removes the
first-layer contribution and is affine in d. Check both errors
and the full three lower layers. At zero use the thirteen-row
derivative to obtain the slope along the analytic branch.

For the five finite marks the script uses the prime 1583. The five
rows of the linear interpolation in reciprocal coordinates have
determinant 438. For the four-fold example use the prime 101.
The three finite rows after eliminating the two rows at zero
have determinant 93. In each case the three columns for
$\alpha,\lambda,\ell$ are reconstructed by evaluating the actual
product at
$$
         (k,n,\ell)=(1,0,0),(2,0,0),(1,1,0),(1,0,1).
$$
These give independent increments $7,1,1$ in the three variables.
The script recovers the common parameters, verifies the same nine
target entries for all the indicated pairs, and then differentiates
the full polynomial map. The Jacobians in this note have a different
normalization from the position formulas and the cleared Jacobians
of the two original notes.

The same reduction arguments as in those notes apply to the extra
rank checks. More explicitly, use the indicated reduction of the
base field and extend it to the real cube root $k$ and all the
position roots. The primes are both $2\bmod3$. If the cubic for k
is irreducible one can choose the prime giving the stated residue of k.
If it has a root in the real base field, that real root is unique
and its residue is forced. The coefficients for k are integral at
the chosen place, with unit constant. The finite position polynomial
has unit leading coefficient and separate reductions. An extension
to the field of its roots therefore realizes all the listed residues
in some order. All recovered denominators are units. The tests for
all unordered pairs or triples are invariant under relabeling.
Nonzero minors give rank lower bounds in characteristic zero.

For exhaustion one can use the stronger exclusion of $k=0$ in
NIL-SECANT-44-CHECK §4. Both upper solves at the examples recover
nonzero $\alpha$. For clarity, a reciprocal zero must really be a
root of the reversed degree-five test. Substitute
$y-(a-A)=v(z-C)$ in the two lower errors and multiply each by v.
The shifted coefficients become $v f_0,v^2 f_1,v^3 f_2$ and
$v q_0,v^2 q_1$, evaluated at $1/v$. They are polynomials at
zero. Eliminating $z-C$ gives precisely $v^5p(1/v)$. Hence a
nonzero leading coefficient of p rules out the reciprocal zero.

## 2. The collision arrangement at five simple marks

The ten secant determinants in lexicographic order of the five
residues are
$$
               366,664,85,343,534,127,464,1206,1161,1429
                         \pmod {1583}.
$$
Write $S_{ij}(W)$ for the resulting analytic shape functions.
Their derivatives are the four rows $DS\,(Df)^{-1}$ restricted
to the nine cubic output columns. The triple $i,j,k$ gives the
coincidence $S_{ij}=S_{ik}$. Each nonzero component differential
of this difference is a normal to the corresponding hypersurface.
Indeed the full triple locus is smooth of codimension one by the
independent five interpolation rows. It lies in the zero set of
that component, so the two hypersurfaces agree as germs.

Already on the first three target columns all 45 pairs of these
ten normal covectors are independent. Among 120 triples, the
100 using all five labels have rank three. Each of the other
20 uses four labels and has rank two. The upper bound of two
for these follows in characteristic zero from the common
four-mark locus of codimension two. Thus prescribed triples,
four-mark sets and the full five-mark collision have codimension
one, two and three even in this three-dimensional slice.

At a nearby W each shape accepting a set of marks contributes
all pairs from that set. This follows from uniqueness of the
shape-and-target upper solve, which fixes the line and all required
cubic coefficients. Each pair occurs once by its local inverse.
Consequently the ten edges on five labels are partitioned into
complete subgraphs, one for each shape. Two different groups
of size at least three share at most one vertex.

The possible partitions are now exhaustive. A group of five
gives one shape. A group of four leaves four isolated edges,
giving five shapes. With largest group three there can be one
or two triangles, giving eight or six shapes. There cannot
be three edge-disjoint triangles, since their complement would
be a single edge and all five degrees in the complement would
have to be even. With no triangle the count is ten.

All of these counts occur. A four-mark collision away from
the five-mark one gives five. Intersecting the two triple
hypersurfaces for $123$ and $145$ away from the full collision
gives six. Their intersection has codimension two, so it cannot
be exhausted by the five-mark locus. An individual triple away
from all other triples gives eight, and the complement of all
ten hypersurfaces gives ten. The central target gives one.

## 3. Fold and shape derivatives in the second example

The common line in the field of 101 elements has
$(A,C)=(48,84)$. Use the residue order $15,75,97$ of the finite
positions. The double-infinite secant determinant is 9. The
three regular finite-pair determinants are $80,2,97$.
For the three mixed points the ordinary derivative has rank 38.
Here is a simultaneous calculation of the fold normal and of the
first shape variation on the two sheets.

Let $w$ be one of the three nonzero reciprocal positions.
Write $r_*$ for the derivative of the thirteen mark entries along
the branch at zero and $r$ for the interpolation slope between
zero and w. Put $D=r_*-r$. In the ordering of §1 set
$$
                      z=(0^{11},D,-D/w,1,w).
$$
Moving the first position while fixing the finite one gives
this derivative. At the example the tangent interpolation agrees
to first order with the actual first mark. The two interpolated
factors therefore both have zero first variation. In particular
$Df\,z=0$ and $DS\,z=0$ in characteristic zero.

In the two matrices $Df,DS$ replace the $\sigma$ column by
the coefficient of $v^2$ in $f(x+vz),S(x+vz)$ respectively.
Call the results $J_*,D_*$. This replacement uses $z_\sigma=1$.
The coefficient calculation uses fifteen exact evaluations at
integers 0 through 14, since the separate path has degree at most
13. The three augmented determinants are $83,37,27$.
In particular the other 38 columns are independent, and the
transverse second derivative is nonzero. This is the simple fold
test. The $\sigma$ row of $J_*^{-1}$ gives the mixed normal.

Use $d\pi$ from the double-infinite inverse as the first normal,
followed by these three mixed normals. Their minor on the first
four target columns is 20. Appending $d\sigma$ from the same
double-infinite inverse, the first-five-column determinant is 5.
The signs of normal coordinates can always be chosen so that
the two-solution side of each mixed fold is positive.

To interpret the corresponding shape rows, write a nearby input
as $x+vz+y$ with $y_\sigma=0$. In a target displacement of size
$\epsilon$ at a fold, $v=O(\sqrt\epsilon)$ and $y=O(\epsilon)$.
This follows either from the local fold normal form or by first
solving the 38 independent rows, which gives
$y=O(\epsilon+v^2)$, then using the nonzero quadratic term.
The expansions are
$$
 \begin{aligned}
 \Delta f&=J_*(y+v^2 e_\sigma)+O(\epsilon^{3/2}),\\
 \Delta S&=D_*(y+v^2 e_\sigma)+O(\epsilon^{3/2}).
 \end{aligned}
$$
Thus $D_* J_*^{-1}$ is the same first-order shape map on both
sheets. This assertion concerns displacement from the central
value, without assuming differentiability of the individual
inverse sheets on the wall.

## 4. Exact counts in four target coordinates

There are seven maps to compare. Use the ordinary shape derivative
on the three finite pairs and on the symmetric continuation of
the double-infinite pair. Use the matrices of §3 for the three
mixed classes. Every one of the 21 pairwise differences is nonzero
on the first four target columns. In addition, stacking each
difference below $d\sigma,d\pi$ gives rank at least three on
these same four columns. These are the tests in the [replay](nil-pairs44-direct.txt).

Since the four normal minor is nonzero, all sixteen strict sign
combinations occur in the four-dimensional target slice. Choose
a direction in the desired open cone avoiding the kernels of the
21 differences. Along a sufficiently short positive half-line
all occurring classes have different shapes by their linear
terms. Both roots of the symmetric pair on its real side are
nonzero by transversality to $\pi=0$. The two roots of the
moving mark in a mixed fold are nonzero by their nonzero
square-root terms. Thus every position used here is finite.

There is one remaining possible collision, between the two
sheets of a single mixed fold. If they had the same shape, the
upper solve at that shape would give the same line and the same
constant cubic interpolant. The finite mark would be the same
by isolation of its simple root. The two distinct marks near
zero could then be used together, giving the double-infinite
class with this same shape. Its absence or the established
separation of its shape excludes this possibility.

This gives the exact local count
$$
                3+\epsilon_0+2(\epsilon_1+\epsilon_2+\epsilon_3)
$$
and all values three through ten, with the signs as in
NIL-COMPENSATION-44. For genericity within the slice, take a
small coordinate box in the four defining functions. Each
chamber is connected and the two sheets of each present mixed
fold can be labeled analytically by the two square-root choices
in the local normal form. Each potential coincidence is an
analytic equality and fails at the half-line just constructed.
The same applies to an exact position at infinity. Removing
these finitely many proper analytic sets leaves an open dense
set in each chamber. Full-space dimension counting alone would
not imply this statement on a prescribed slice.

## 5. The exceptional Sylvester locus and the nearby true folds

Let $\mathcal D$ denote the family $\sigma=\pi=0$ in the
double-infinite inverse. It has dimension seven. It lies in the
eight-dimensional discriminant wall. Openness within $\mathcal D$
is relative to that smaller family.

Write $p,n$ for the two finite tests of NIL-SECANT-44 and $p_3$
for the leading coefficient of p. On $\mathcal D$ both polynomials
have degree at most three by the double zero of their reversed
tests, and p has three separate simple finite roots $u_i$.
Put $w_i'=1/u_i$ and use the three constant cubic errors
$$
             E_i=[1]\big(L^{(i)}(w_i',t)-L_0-w_i'L_1\big).
$$
At a finite root substitute $d_y=-q_0/q_1$ in the cleared
residual $R_0+R_1 d_y$. The term containing f vanishes,
and the unscaled constant error equals $u_i E_i$. Hence
$$
                n(u_i)=q_1(u_i)D_{u_i}u_i E_i .
$$
The six-row Sylvester determinant, with ascending coefficients as
in NIL-SECANT-44, is consequently
$$
             -p_3^3\prod_{i=1}^3\big(q_1(u_i)D_{u_i}u_i\big)
                                      \ E_1E_2E_3 .               \tag{1}
$$
This is the degree-three resultant formula, with the sign from
reversing the coefficient convention. It remains valid when n
drops degree by continuity. The prefactor is a unit near the
example. The three errors have independent derivatives already
in $\alpha,\lambda,\ell$ by the determinant 93 above.

The zero Sylvester locus inside $\mathcal D$ is therefore exactly
three transverse hypersurfaces. Each agrees locally with the
corresponding mixed fold restricted to $\mathcal D$. Indeed, if
$E_i=0$, the mixed pair at zero and $w_i'$ has zero derivative
in the first position by the same tangent argument as in §3.
The rank and second derivative tests persist. Thus this is on the
mixed wall. The restricted wall is a smooth hypersurface by the
five-normal minor, proving equality of the germs.

In particular the nonzero Sylvester condition holds on the
complement of these three walls. The exclusion neighborhood
of the contact shape may be made small there. The three regular
finite branches still persist in the larger fixed shape neighborhood
of the compensation example. There is no common positive radius
of exclusion as the central target is approached.

Finally the five-normal minor gives all eight choices of the
mixed signs on $\mathcal D$, even within the slice varying just
the first five entries. Directions in its tangent space avoiding
the finitely many linear kernels in §4 exist in every chamber,
by the stacked rank checks. Use analytic curves in $\mathcal D$
with those initial directions. The two marks at zero of the
symmetric continuation are coincident and do not count. The
same separation proof on the other six classes gives, generically,
$$
                     3+2(\epsilon_1+\epsilon_2+\epsilon_3)
$$
distinct regular finite shapes. Thus three, five, seven and nine
are all realized on relatively open sets of genuine contacts.

## Verification

Run `python -B nil_pairs44_direct.py` with python-flint and assertions
enabled. It uses [the direct polynomial system](nil_secant44_direct.py)
and does not import the two original calculation scripts. The
real isolations in the original notes select the positions. The
new calculations only use exact reduction for nonvanishing.
