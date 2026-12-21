# How much information must a real continuation state keep?

Fix the exact output degree r. Let V be a prefix space containing
$1,X$ with $\max\deg V<r$. A **continuation** is a legal computation
from V by a specified remaining family of gates with free readout.
We distinguish retaining the answer to every real continuation
query from retaining just an upper bound on the maximum degree.

**At six products and degree 32, a general space after the first four
products with pivots $0,1,2,4,8,12$ can never be replaced by a
different such space for all continuation queries.** This is still
true if the two remaining gates can be chosen arbitrarily and one
asks only about closure of exact-degree outputs. Even the full
response of a single A, B or C ending from a general space cannot
be covered by any finite list of different four-product spaces of
this pivot type. The proof gives an effective test for this obstruction
at any cut and a different dimension rule after conditioning on a
target.

## 1. Detecting the entire prefix by translations

Over the complex numbers let Z be the Zariski closure of one
irreducible family of degree-r outputs from V. Define
$$
                 S(Z)=\{v: Z+\mathbb C v=Z\}.
$$
All of V belongs to it. If a parametrization has rank d on a
dense open and has d variables, Z has dimension d. For any finite
collection of general parameter points let $J_i$ be the differential
images. Then
$$
                   V\subseteq S(Z)\subseteq\bigcap_i J_i .          \tag{1}
$$
Indeed at general points the image is smooth in its closure and
the differential image equals the tangent space. Translating a
point gives the asserted tangent vectors.

Consequently it suffices to exhibit full-rank specializations with
intersection of dimension $\dim V$. The corresponding rank conditions
are open. For example the kernel of the system $J_i c_i=v$ for
all i has dimension equal to the intersection when the columns of
each $J_i$ are independent, here using $J_i$ also for a matrix of
the differential. This is a single block rank test. A rank witness
modulo a prime proves the needed nonzero minor over the rationals.
One takes *general* points after that step. No smoothness of the
particular finite-field examples is assumed.

Suppose all families being compared at another prefix $V'$ have
image dimension at most d and permit free readout of $V'$.
If $Z$ is contained in their finite union of Zariski closures,
it equals one of their dimension-d irreducible components. Each
such component is invariant under translations by $V'$. Indeed
the closure of its translates by the vector space is irreducible
and contains the component. Thus $V'\subseteq S(Z)$.
If (1) was sharp and the two prefix dimensions agree, $V'=V$.
The same proof works for a finite union over different prefixes,
and if a relatively open part of the real regular image is covered
by their Euclidean closures. Such a part is Zariski dense in Z
by pullback to the open real parametrization. This also explains
why allowing weights to diverge at a *fixed* substitute prefix
does not repair the failed inclusion.

## 2. Six products

Let $E=\langle1,X,X^2,Q\rangle$ with $Q=X^4+tX^3$ and let
$B=E+\langle H\rangle$ through the third product. Each legal
fourth gate reaching 12 has a product in $B^2$, so
$V=B+\langle T\rangle$ with $T\in B^2$.
The [two-product elimination](TWO-PRODUCT-ELIMINATION.md)
leaves exactly these possibilities for a degree-32 output.

* A first product of degree 16 followed by doubling. Its operand
  degrees are $12,4$ or $8,8$.
* A three-factor leading product. Its degrees must be $12,12,8$.
  Thus the first product has degree 20 or 24 and the second
  uses it once.

Indeed a parallel pair has degree at most 24, and the leading term
of a necessary product above 12 cannot cancel at the last gate.
The first choice $12,4$ and the two three-factor orders give A, B
and C respectively. Their normalized suffix parameter counts are
$$
             6+10+8=7+9+8=8+8+8=24.
$$
These include all eight readout weights. In the other doubling
case $B^2=E^2+HE+\langle H^2\rangle$ has dimension at most 12:
$E^2$ has dimension at most eight and contains H, hence meets HE
in at least one dimension. Here H can be chosen as the actual
third product. Since $V\subset B^2$, choosing the first new line
modulo V costs at most $12-6-1=5$, so the output family has
dimension at most 23. These upper bounds hold at special prefixes
too.

At fixed general V, the intersections in (1) for A, B and C have
successive dimensions
$$
       (24,16,9,6),\qquad (24,19,14,9,6),\qquad (24,19,14,9,6)
$$
at the specializations of §4, with final dimension six in each
case. This proves the claim, for each ending separately and for
their union. If a different prefix covers an individual target
nothing here forces the prefixes to agree.

### Minimal continuous dimension before seeing the target

A general four-product prefix has nine independent real coordinates,
eight after centering. Indeed each of the first four products costs
at most $0,1,3,5$ respectively by the [pivot bounds](BELLMAN.md).
An output image of dimension 33 with only 24 suffix parameters forces
equality. Equivalently after centering the free parameters are the
six coefficients of H and the two of L in [the common
normalization](SHARED-PREFIX.md), with $h\ne0$. Translation restores t.

A semialgebraic encoding of the prefix by a fixed finite label and
s real coordinates that preserves the full continuation response
must be injective on this general locus. Hence $s\ge9$ before
centering and $s\ge8$ after centering, since a semialgebraic map
with finite fibers preserves dimension. In the centered setting
all suffix outputs have their next-to-leading coefficient zero, so
the same tangent argument applies inside that hyperplane. Discrete
pivot data, kernel dimensions and finitely many signs are insufficient.
This bound concerns encodings of the exact response of each prefix.
It does not rule out more economical formulas for a union of prefixes
or for a particular target.

## 3. What changes after some target coefficients are fixed

Here is a conditional dimension law for a saturated family.
Let the family of prefixes have dimension a and the closure Z of
a general prefix response dimension d, with $a+d=r+1$. Assume
the joint incidence is irreducible and dominant with generically
finite projection to the output. Fix a linear output projection
$\pi$ onto b slots. Let $d_\pi$ be the generic rank of the
projected differential at *fixed prefix*. The dimension of possible
prefixes over general values of those b slots is exactly
$$
              a-b+d_\pi=(r+1-b)-(d-d_\pi).                        \tag{2}
$$
Indeed the image of the incidence in pairs
$(V,\pi Y)$ has dimension $a+d_\pi$ by the characteristic-zero
differential rank theorem in the fibers. Its projection to the
b slots is dominant. Subtraction gives (2). Over the reals this is
an upper bound away from a proper algebraic exceptional subset,
with equality locally at general real regular points of the
incidence. It supplies no real point where the incidence is empty.
In particular ranks computed at a single modular point only give
lower bounds on $d_\pi$ without a separate upper argument.

When b increases by one, the dimension in (2) either stays fixed
or falls by one. An exact recursion may substitute a newly forced
coordinate or retain a real equation on the remaining space. A
choice between real roots must be retained until its influence on
later rows has been tested. At saturation of the whole history the
same conclusion holds at every cut where the two dimension bounds
sum to $r+1$, by [telescoping](SATURATED-HISTORIES.md).

## 4. Cross-budget verification

Run [suffix_translations.py](suffix_translations.py) with
python-flint and assertions enabled. Use the words of
[the layer table](CANONICAL-LAYERS.md#4-recovering-the-layers-at-the-algebraic-boundary).
Draw factors by the same recurrence, seed 1 in the prefix and
$1+13i$ in the suffix for $i=1,2,\ldots$, modulus 257. Draw nonconstant
readout coefficients in creation order. The readout constant is
independent. Differentiate only suffix factors and all readouts,
retaining the negative derivative of each product subtracted on
repetition. Stack bases of the annihilators of the column spaces
to compute the intersection in (1).

| Chart | Cut | Suffix dimension | Samples | Final intersection |
| --- | ---: | ---: | ---: | ---: |
| 6 A | 4 | 24 | 4 | 6 |
| 6 B, C | 4 | 24 | 5 each | 6 |
| 7 | 4 | 36 | 8 | 6 |
| 8 | 5 | 44 | 5 | 7 |
| 9 | 4 | 67 | 12 | 6 |
| 10 | 5 | 76 | 8 | 7 |
| 11 I | 4 | 103 | 18 | 6 |
| 11 II | 4 | 101 | 17 | 6 |
| 12 | 4 | 120 | 24 | 6 |
| 12 | 5 | 114 | 19 | 7 |

The [exact run](translations-replay.txt) checks full column rank at
every sample. Each row therefore certifies recovery of the entire
prefix as the translation space of that chart's response. Only
at six in §2 is an unrestricted comparison with **all** remaining
gate choices asserted. The translation test computes an obstruction
to premature state merging. It does not test joint density.
