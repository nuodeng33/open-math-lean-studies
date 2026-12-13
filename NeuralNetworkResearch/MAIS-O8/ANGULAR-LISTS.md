# O8 — building the two finite lists by angular sweeps

The [finite-exception theorem](FINITE-EXCEPTION-SELECTION.md)
uses all directed normals to pairs of training inputs.
Its isolated-parameter lists can be computed with
$O(L^4\log L)$ operations on integers of $O(\log L)$
bits and comparisons of rationals of that same size.
This bound is for the two lists, not for the subsequent
probability integrals or for finding a step threshold.

## 1. Sweep

Fix the first tied input $x=(1,p,c)$. Parameterize the
oriented rays on its tie plane by
$u=(-ps-ct,s,t)$. Another input $z=(1,a,b)$ has
evaluation $(a-p)s+(b-c)t$. In increasing angular order
of $(s,t)$, it enters at the primitive direction of
$(b-c,p-a)$ and exits at its opposite: the derivative
on counterclockwise rotation at entry is positive.
Group all equal directions and sort by the half plane
and determinant, without angles in floating point.

Start in the gap before the first direction, using the sum
of the last and first representatives. The gap is strictly
below a half turn by antipodal symmetry and the noncollinear
grid. Maintain the two sums of the label-corrected inputs
over the strict active set, $H$ for all and $T$ restricted
to the top. At an event remove the exiting inputs, evaluate
the candidate **before** including any entering inputs,
and then include these for the following sector. The fixed
input never enters the sums. This gives the exact strict
set and full tied list even at simultaneous entries and
exits. Process a candidate only if the fixed input has the
smallest index among its ties. Every oriented ray is then
tested precisely once. Each full revolution restores both
initial sums.

The strict set is empty exactly when $H=0$, by pairing with
$(0,-1,1)$. Otherwise let $a_0=u\cdot H$ and $b_0=u\cdot T$.
When $b_0>0$ and $a_0\le0$ the isolated root is
\[
               \varepsilon=Lb_0/(Lb_0-a_0).
\]
Use $b_0 H-a_0 T$ as the integer gradient with relative
weights $b_0$ off the top and $b_0-a_0$ on the top.
The determinant and extreme-mask tests are homogeneous
under this positive rescaling. The case $a_0=b_0=0$
goes to the separate persistent list.

## 2. Cost and reproduction

Write $N=L^2$. Each of $N$ sweeps uses $O(N\log N)$
comparisons and arithmetic operations, including primitive
direction normalization by Euclid's algorithm. With $j$
simultaneous ties, minimizing each determinant or projection
over all masks costs $O(j^2)$ operations in total. Indeed
each comparison is linear in selected contributions. Over
all oriented candidates
$\sum j(j-1)=2N(N-1)$ by counting ordered pairs and
orientations. Thus the total additional cost is $O(N^2)$,
plus sorting the lists. All coordinates, sums, numerator
and denominator sizes are polynomial in $L$. The bound
uses ordinary sorting and permits ordered dictionaries.
The replay uses Python dictionaries.

Run `python -B verify_o8_angular_lists.py`. It compares
all actual directions on the two residual lists, the
persistent rays and the isolated parameter sets with
the direct scan at lengths 4 through 10. It then checks
that $1/50$ and $1/5$ are outside $E_{\rm all}$ at
**every length 7 through 17**. The table gives numbers
of distinct diversities, counting a diversity only once
when several directions leave it on the same list.

| Length | Isolated | Size of $E_+$ | Size of $E_{\rm all}$ |
|---:|---:|---:|---:|
| 7 | 222 | 12 | 50 |
| 8 | 402 | 20 | 81 |
| 9 | 654 | 38 | 136 |
| 10 | 1048 | 56 | 198 |
| 11 | 1525 | 100 | 285 |
| 12 | 2244 | 133 | 425 |
| 13 | 3110 | 200 | 555 |
| 14 | 4264 | 248 | 759 |
| 15 | 5609 | 369 | 986 |
| 16 | 7336 | 460 | 1278 |
| 17 | 9367 | 633 | 1642 |

To test a rational parameter add, for instance,
`--length 16 --diversity 1/5`. Add `--detail` to see
the directions as well. Inclusion only means further
analysis is needed under this particular sieve. The
step promise and the all-length treatment of persistent
directions come from the theorem, not from this scan.
