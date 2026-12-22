# Integer certificates for the quartic weight groups

This is the computational part of [the density theorem](QUARTIC-DENSITY-67.md).
It provides separate real programs at two budgets. All assertions
below concern the full slot systems with $U^4=0$, prior to the
implicit-function lift back to real polynomials.

## Exactly which targets are covered

Use the charts and end gates of [QUARTIC-POWERS-67](QUARTIC-POWERS-67.md).
Set $D_2=D_3=0,D_5=s$ with $s=3$ or 4. In both maps this adds one
to the coefficient of $U^3$ in the octic and to the coefficient
of $ZU^3$ in the twelve, leaving the derivative formulas in those
entries unchanged. The target is
$$
                 Z^k+sU^3 Z^{k-2}+
                 \sum_{a\in I} z_a Z^{\lfloor a/4\rfloor}U^{a\bmod 4}.
$$
For each listed set $I$, every real vector with
$\max_{a\in I}|z_a|=1$ has a regular real solution with all guards
strict. The sets are listed in ordinary slot indices, before any
exchange of the physical roles of $X$ and $X^2$.

| degree | slots varied together | closed parameter cells |
| --- | --- | ---: |
| 32 | one of $3,5,6,7,9,13,14,15,17,19,22$ | 22 |
| 32 | $26,23$ | 32 |
| 32 | $21,10$ | 23 |
| 32 | $26,23,19$ | 1959 |
| 32 | $25,18,11$ | 2373 |
| 44 | one of $3,5,7,9,10,13,15,17,18,19,21,26,27,31,34$ | 30 |
| 44 | $30,23$ | 155 |
| 44 | $22,11$ | 41 |
| 44 | $29,14$ | 58 |
| 44 | $25,6$ | 78 |

The 32 intervals for $(26,23)$ give a short independent way to
obtain closure of the entire six-product hypersurface in B. They
are redundant in the presence of the larger calculation on
$(26,23,19)$. At 44 the earlier [mixed-edge test](QUARTIC-WALL-44.md)
supplies slots $(38,35)$, with a second check in
[the independent audit](QUARTIC-WALL-44-AUDIT.md). These earlier
57 intervals are not included in the counts here. The full
three-coordinate groups $(37,30,23)$ and $(33,22,11)$ at 44 are
not claimed to pass a two-dimensional test. The [exchange](SWAP-REVIEW-44.md)
avoids the need for these two tests in the density proof.

## Data and strict inequalities

Each line in [nil-grades32.txt](nil-grades32.txt) and
[nil-grades44.txt](nil-grades44.txt) has exactly $n$ integers.
The first three list $I$ in decreasing order with trailing zeros.
The fourth integer gives a signed slot index. Its magnitude tells
which coordinate of $z$ is fixed, and its sign fixes the value at
$+1$ or $-1$. The next two are lower endpoints of the other
coordinates, in list order, padded with zeros. The seventh is
the common side length. Endpoints and side lengths are in units
of $2^{-18}$. The last $n-7$ integers give proposed centers in
units of $2^{-48}$. Entry $x_5$ (zero based) is an unused zero,
leaving 24 or 36 unknowns.

The [arbitrary-precision proof](nil_grades.py) checks the index
groups against their rational weights and proves that the aligned
dyadic cells partition each closed face. It checks all ancestors
for overlap and compares exact volumes. The [fixed-point proof](nil_grades_check.py)
has its own index lists and checks all pairs for overlap of their
interiors without alignment assumptions. The closed union cannot
miss even an edge point, since it would then miss a relatively
open neighborhood of positive measure. A single-slot group uses
one point for each sign.

Both proofs check the strict inclusion of
[QFACE-CERTIFICATE](QFACE-CERTIFICATE.md) on each entire cell.
Here the affine parameters vary target entries. The slot table is
fixed. Subtract these targets from the residual including all
degrees of the predictor. This subtraction does not change the
Jacobian or the nonlinear remainder in the error variables. On
the same error box require
$$
 \begin{array}{ll}
       1+10 x_0x_4\ne0 & (32),\\
       9+77 x_0x_4\ne0,\quad x_{21}>0 & (44).
 \end{array}
$$
For $g=c+d x_0x_4$ use the signed Taylor approximation to $g(P)$,
subtract its variation and its rounding error from the absolute
constant, and then subtract
$|d|(\|P_0\|r_4+\|P_4\|r_0+r_0r_4)$, with the two predictor norms
bounded by absolute coefficient sums. Each remaining margin must
be strictly positive. Apply the real fixed point and complex
polydisk argument in the cited certificate to obtain a nonsingular
Jacobian at a real zero.

The first implementation uses $2^{-128}$ units and two center
updates before forming its predictor. A 200-bit ball inverse
only supplies an integer matrix. The [slot implementation](quartic_power_check.py)
collects products by powers of $Z$ and reduces the powers of $U$
at the end. The second uses the independently written
[six](quartic_power32.cpp) and [seven](quartic_power44.cpp)
systems with `NIL_TARGET` defined, dropping every slot product
with combined $U$ exponent four or more. The latter uses the
original dyadic centers directly and the C++ integer inclusion
test with $2^{-96}$ units.

In the wider C++ mode a checked scalar or absolute series norm
is at most $2^{121}$ in integer units. The proposal matrix row
sum is below $2^{123}$. The bound on the corrected inverse has
row sum below $2^{124}$. All use 128-bit signed integers for
stored entries. Products are accumulated in signed 256-bit
integers. The product of two series before division is bounded
in absolute sum by $2^{242}$, and a triple product rule uses
at most six terms of this size. Matrix rows times coefficient
columns use at most $2^{244}+2^{192}$ including an identity
term. The intermediate absolute inverse entries are checked
against $2^{217}$ after each addition of size at most $2^{242}$.
Radii in integer units stay below $2^{96}$. The final inequality
uses at most $2^{245}+36\cdot2^{217}+2^{217}$, leaving room
for rounding. The product guard is computed with the same wide
accumulators. Both runs also trap undefined behavior and signed
integer overflow.

## Physical checks and reproduction

[The physical test](nil_grades_physical.py) performs 128 ordinary
rational program tests per budget, with both orders of the first
two horizontal layers and with both fixed and varying upper entries.
It reconstructs the fourth gate by solving the three correction
columns over the rationals. At each degree five more tests check
the limit by specialization in $Z$ and verify all partial derivatives
by exact four-sample differences. The [second exchange check](swap_review44.py)
uses 160 cases with both seven-product charts. These checks test
the formulas separately from the proof of existence.

Use Python 3.10 or newer with assertions enabled and python-flint.
Only the second proof requires Clang with signed 128-bit integers and
`_BitInt(256)` support. The number of workers is optional.

~~~text
python -B nil_grades.py 32 --core --jobs 3
python -B nil_grades.py 44 --jobs 4
python -B nil_grades.py 32 --jobs 5
python -B nil_grades_check.py 44 --trap
python -B nil_grades_check.py 32 --trap
python -B nil_grades_physical.py
python -B swap_review44.py
python -B quartic_weight_groups.py
~~~

See the [integer replay](nil-grades-replay.txt),
[second replay](nil-grades-check-replay.txt),
[physical checks](nil-grades-physical-replay.txt) and
[exchange and exponent checks](quartic-weight-groups-replay.txt).
These are classical computer-assisted proofs. No Lean formalization
is claimed.
