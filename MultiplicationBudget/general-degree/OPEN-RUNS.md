# Equal increments and their failures in real open images through 32 products

The table records **witnesses**, not a fitted sequence. For each row
there is a real open set of polynomials of the specified exact degree
evaluable within the given number of products. Thus $r_m\le D(m)$
in the [original model](TYPICAL-COST.md). No upper bound on $d(m)$
or lower bound on $d(m)$ follows just from these witnesses. Differences
are between successive entries here starting at the
[proved maximum 200 at fifteen products](FIFTEEN.md).
Subtraction refers to a scalar
multiple of a previous product, which is a free linear operation.

| $m$ | $r_m$ | change | final operand ceilings | subtraction |
|---:|---:|---:|---:|---|
| 16 | 228 | 28 | 152 + 76 | fixed |
| 17 | 256 | 28 | 128 + 128 | fixed |
| 18 | 288 | 32 | 192 + 96 | fixed |
| 19 | 320 | 32 | 256 + 64 | fixed |
| 20 | 355 | 35 | 284 + 71 | variable |
| 21 | 390 | 35 | 312 + 78 | fixed |
| 22 | 432 | 42 | 384 + 48 | fixed |
| 23 | 470 | 38 | 376 + 94 | variable |
| 24 | 512 | 42 | 256 + 256 | fixed |
| 25 | 560 | 48 | 448 + 112 | fixed |
| 26 | 600 | 40 | 480 + 120 | fixed |
| 27 | 648 | 48 | 576 + 72 | fixed |
| 28 | 700 | 52 | 560 + 140 | fixed |
| 29 | 750 | 50 | 600 + 150 | variable |
| 30 | 804 | 54 | 536 + 268 | variable |
| 31 | 864 | 60 | 768 + 96 | fixed |
| 32 | 916 | 52 | 736 + 180 | fixed |

The constructed triples at 15–17, 17–19 and 19–21 have slopes
28, 32 and 35. They use different prefix spaces and different
last operands. The slope drops centered at 22, 25, 28 and 31
are **not** counterexamples to convexity of either maximum.
A drop at center $m$ does lead to a test. If $D$ is convex there
then the improvements on the two neighboring witnesses must sum
to at least $2r_m-r_{m-1}-r_{m+1}$. This minimum is respectively
4, 8, 2 and 8 at those centers. It increases by two per additional
degree achieved at the center.

## 1. Changes under a larger family

The first search restricted the intermediate steps as in
[DELAYED-FRONT](DELAYED-FRONT.md). On the resulting proposals,
16–20 appeared to be a single run starting at 224 with slope 32.
The [new end constructions](MOVING-BLOCKS.md) already rule out
that line at both endpoints, and here the 20 entry rises again.
Similarly the proposals $600,648,696$ at 26–28 and $696,748,800$
at 28–30 would have given two more runs. The larger families have
strictly surpassed 696, 748 and 800. The intermediate witness
699 at 28 would give a run of slope 51 from 27 to 29. The 700 here
breaks that line too. At no point is failure of a proposal to reach
full rank used as an upper bound.

The fixed-subtraction rows are proved in
[MOVING-BLOCKS](MOVING-BLOCKS.md) or by the same two tests on
[ten additional words](moving_high.py). At 23, 29 and 30 the
latter file also retains simpler witnesses of degrees 468, 748 and
800. The variable-subtraction rows are proved below. All four
use the same rule.

## 2. Allow more than one register of the same degree

Use the register arrays in [movable_leads.py](movable_leads.py)
with register 0 equal to $X$. The triples are the two previous
register indices and the number of products. In each factor take
the indicated leading register plus a fresh linear combination
of **all other old registers with ceiling at most that of the head**.
The word uses a final arbitrary linear readout with a constant.
As before, the initial product in each block is stored unchanged.
If no other old register has the same ceiling as either input head,
subtract the first product from every further one. The resulting
degree bound is the larger cross sum with one strictly lower input,
as in MOVING-BLOCKS.

Each of these four words has exactly one repeated block with an
alternative register of equal ceiling. Write $H$ for the sum of
the prescribed ceilings, $P_1$ for the first product of that block,
and $P_j$ for the others. Add independent real scalar variables
$\lambda_j$ and form
$$
          Z_j=P_j-\lambda_j P_1,\qquad C_j=[X^H]Z_j=0
                           \quad (j>1).
$$
On this constraint set the ceiling of each $Z_j$ is $H-1$.
Both the factors in the block and $P_1$ are independent of all
$\lambda_j$. The earlier degree bounds hold identically.
Thus $C_j=0$ is the **only** row one has to impose for each of
these differences. Once it holds, all later ceiling bounds apply
by induction. The four blocks have the following data.

| $m$ | input ceilings | $H$ | number of constraints | rank with constraints |
|---:|---:|---:|---:|---:|
| 20 | 36, 35 | 71 | 2 | 358 |
| 23 | 48, 46 | 94 | 2 | 473 |
| 29 | 38, 37 | 75 | 3 | 754 |
| 30 | 34, 33 | 67 | 3 | 808 |

At the test point, draw all ordinary coefficients as in
MOVING-BLOCKS. Denote $[X^H]P_j$ by $b_j$.
Check $b_1\ne0$ modulo the prime, and take $\lambda_j=b_j/b_1$.
Over the rationals use the integer draws and the **actual rational
ratios**, not arbitrary integer lifts of their residues. Their
denominators are units at the tested prime. All constraints are
exactly zero. The output leading coefficient remains nonzero.

Compute the differential on the independent variables of the
map to all $C_j$ and coefficients $0,\ldots,r_m$ of the final
polynomial. Its rank in the table is exactly the number of rows.
Consequently the real restricted output map on $C=0$ is submersive
there. Indeed the full differential surjects onto vectors $(0,v)$
and the constraint differential on the extra scalars is invertible.
By the real implicit function theorem this proves the open image,
with no clipping of any intermediate or output polynomial.

## 3. Independent calculations and replay

The coefficient calculation propagates full polynomials, including
all derivatives off the constraint manifold. The reverse calculation
evaluates at $0,\ldots,r_m$. To compute a constraint derivative
independently it uses the exact identity
$$
  [X^H]Z_j=\sum_{x=0}^H\frac{(-1)^{H-x}}{x!(H-x)!}Z_j(x)
$$
from finite differences, valid before imposing the constraints.
Both ranks and all derivative entries agree after evaluation. The
evaluation rows may be used even if a derivative off the constraint
manifold were to have higher degree: on the tangent space to $C=0$
the degree cap is valid. The two methods use the same word and
scalar draws. They check arithmetic by different differentiation
and coefficient-extraction operations.

[Local replay](moving-high-replay.txt) with Python and python-flint:

```sh
python -B moving_high.py
python -B movable_leads.py
```

Each calculation uses both 1009 and 65537. The word list suffices
to reproduce the proofs without running the search that suggested it.
The earlier fixed rows through 22 have their own
[replay](moving-blocks-replay.txt). No Lean verification is claimed.
