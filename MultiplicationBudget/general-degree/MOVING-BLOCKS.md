# Open images past the apparent run of slope 32

A [later construction](OPEN-RUNS.md) raises the degree at 20 from
354 to 355 and continues through 32 products.

All coefficients and operations are real in the
[MF-25 model](TYPICAL-COST.md). Write $D$ for the largest degree
with nonempty real open image and $d$ for the same-degree real
Euclidean density boundary. Here are lower bounds on **$D$ only**,
using the delayed products of [DELAYED-FRONT](DELAYED-FRONT.md)
with more general intermediate sums.

| Products $m$ | Certified degree $r$ | Parameter columns | Coefficient rank | Last operand degrees |
|---:|---:|---:|---:|---:|
| 16 | 228 | 232 | 229 | 152, 76 |
| 17 | 256 | 262 | 257 | 128, 128 |
| 18 | 288 | 295 | 289 | 192, 96 |
| 19 | 320 | 328 | 321 | 256, 64 |
| 20 | 354 | 359 | 355 | 236, 118 |
| 21 | 390 | 398 | 391 | 312, 78 |
| 22 | 432 | 437 | 433 | 384, 48 |

The earlier generator first suggested $224,256,288,320,352$ at
16 through 20. Both ends of that proposed affine block are
**strictly below** the algebraic maximum. The new witnesses,
together with the earlier degree 200 at 15, still have
$200,228,256$ and $256,288,320$ in arithmetic progression.
Larger witnesses could break either triple. In particular the
claim that $D(16)\le225$, which together with $D(14)=174$ and
$D(15)\ge200$ would contradict convexity at 15, is false.

## 1. The construction

Number the initial positive register $X$ by zero, and assign ceiling
one. In a block with two previously stored head registers of ceilings
$a,b$ and width $w$, take $w$ products of the form
$$
       (Y_i+\textstyle\sum_{h\in I} s_hY_h)
       (Y_j+\textstyle\sum_{h\in J} t_hY_h).
$$
Use only registers from before the block, and fresh parameters for
each occurrence of a sum. For $I$ take every old register of
ceiling strictly below $a$. At width **one** include also all the
other old registers of ceiling equal to $a$. Use the same convention
for $J,b$. Store the first product unchanged. From every other
product subtract the first for free. Give the first register ceiling
$a+b$. The differences have ceiling
$$
       \max\left(\{b+d_h:h\in I\}\cup\{a+d_h:h\in J\}\right)
$$
where $d_h$ is the assigned old ceiling. Indeed the common head
product cancels identically and every remaining term is bounded by
the displayed degree. This argument is independent of the weight
values. An arbitrary real linear combination of all registers and
one finishes the program.

The following lists omit the initial $1+1,2+2$ gates and give
the two **ceiling values** with width in parentheses when greater
than one. Use the first register with that ceiling. The
[certificate](moving_blocks.py) specifies the indices directly.

| $m$ | Remaining blocks |
|---:|---|
| 16 | 4+1, 5+5, 10+4, 14+5 (2), 19+19 (3), 38+38 (3), 76+76 (2), 152+76 |
| 17 | 4+2, 6+2, 8+8 (2), 16+16 (3), 32+32 (3), 64+64 (4), 128+128 |
| 18 | 4+4, 8+4 (2), 12+12 (3), 24+24 (3), 48+48 (3), 96+96 (3), 192+96 |
| 19 | 4+2, 6+2, 8+8 (2), 16+16 (3), 32+32 (3), 64+64 (3), 128+128 (3), 256+64 |
| 20 | 4+4, 8+2 (2), 10+10 (3), 20+19, 39+20 (3), 59+59 (4), 118+118 (3), 236+118 |
| 21 | 4+1, 5+5 (2), 10+10 (2), 20+19 (3), 39+39 (4), 78+78 (3), 156+156 (3), 312+78 |
| 22 | 4+4, 8+4 (2), 12+12 (3), 24+24 (4), 48+48 (3), 96+96 (3), 192+192 (3), 384+48 |

Two details explain the improvements. At 16 the intermediate heads
14 and 5 give 19 before the repeated doublings. At 20 the single
product $20+19$ has **two** available old registers with ceiling 19.
Its second factor can vary in both, even though the preceding three
products used one common leading pair. This is distinct from insisting
on a single predetermined difference. The later $39+20$ block
reuses an earlier head. Neither improvement relies on cutting off
coefficients after evaluation.

## 2. Two derivative computations

For each of $p=1009,65537$, start the draw state at one. Update it
to $48271$ times the old state modulo $2147483647$, and use its
residue modulo $p$ as each integer weight. Process the left then
right factors, each sum in register order, then the readout
coefficients in register order. Set the independent additive constant
to zero. The coefficient-forward calculation propagates the
polynomials and all partial derivatives by full convolution and
subtraction. Independently the reverse calculation reconstructs the
allowed sums, evaluates at $0,\ldots,r$, and propagates adjoints.
It checks **every value and every partial** against evaluation
of the coefficient lists. Evaluation is nonsingular since $p>r$.

The [replay](moving-blocks-replay.txt) gives the top coefficients
and ranks. A nonzero minor modulo either prime implies a nonzero
integer minor at its integer point. The leading coefficient is
nonzero, so the real inverse function theorem applied to those
columns gives an open set of outputs of exact degree $r$. This
does not imply that the full real closure contains the monomial's
neighborhood. For real lower bounds see [STRIDE-15](STRIDE-15.md).
Run `python -B moving_blocks.py` with python-flint and assertions.
The choice of words used a restricted search. Only the displayed
words enter the proof. The calculations have no upper-bound or
Lean interpretation.
