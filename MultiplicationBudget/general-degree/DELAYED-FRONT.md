# Three real open images from delayed terminal operands

These are constructive lower bounds. No rank failure or omitted candidate
here proves an upper bound. The matching upper proofs are in
[WINDOW-CUT](WINDOW-CUT.md) and [FIFTEEN](FIFTEEN.md).
The code runs on standard Python 3.9 or later.

## Square Jacobian certificates

Use $Y_0=X$. At each gate form the product of the listed linear factors,
then optionally subtract one earlier register. Each factor $(h,I)$ is
$Y_h+\sum_{i\in I}c_iY_i$, with brand-new independent coefficients at
each occurrence, including two occurrences of the same factor list.
The final output is $c+\sum_{i=0}^m b_i Y_i$. All parameters are real.

[The square charts](delayed_forward.py) list the gates in order. Equal heads in one
parallel block use exactly the same lists of allowed indices. Subtraction
cancels their head product identically, so differences are bounded by one
degree below that head. The indices in two different registers having the
same bound stay distinct. The degree ceilings, left to right, are

| $m$ | Degree ceilings, starting at $X$ | Gate parameter counts by stage | Readout |
| ---: | --- | --- | ---: |
| 13 | 1,2,4,5,10,15,14,30,29,60,59,120,119,150 | 6+14+24+32+40+20 | 15 |
| 14 | 1,2,4,5,10,15,14,29,28,58,57,57,116,115,174 | 7+14+22+48+44+24 | 16 |
| 15 | 1,2,4,5,10,9,20,19,40,39,39,80,79,160,159,200 | 2+8+20+42+40+48+24 | 17 |

Use 0 for $X$ and number all products by creation order. The
thirteen-gate chart sorts the free indices in each generated factor by
increasing degree. The other two specify the indices directly. In all
three, draw first the left and then the right coefficients in their listed
order, then the positive-register readout in creation order. The constant
is set to zero and retained as the last derivative column. Start at $s=1$.
For each draw update $s\gets 48271s\bmod2147483647$ and use $s\bmod257$.

| Products | Size | Leading output mod 257 | Determinant mod 257 |
| --- | ---: | ---: | ---: |
| 13 | 151 | 37 | 256 |
| 14 | 175 | 73 | 96 |
| 15 | 201 | 79 | 242 |

Rows are coefficients in ascending order, columns are derivatives in draw
order followed by the one constant column. Every polynomial and all its
partials are propagated by coefficient convolutions, the product rule and
linear subtraction. Elimination uses leading degrees, and counts pivot
inversions to restore the sign. The two differences at the 58 block have
a $2\times2$ minor at degrees 57 and 56 equal to 114. For the 40 block
the analogous minor at degrees 39 and 38 is 116. These are pivot checks,
not needed for the polynomial degree bounds.

Each determinant is that of a square integer-polynomial map evaluated at
an integer point and then reduced. The nonzero residue proves a nonzero
real determinant there. The output leading coefficient also survives.
The inverse function theorem yields a real open set of exact degree in
each case, hence algebraic lower bounds 150, 174, 200 at 13, 14, 15.

Run `python -B delayed_forward.py` and `python -B delayed_crosscheck.py`.
The [second script](delayed_crosscheck.py) differentiates in reverse
at $0,1,\ldots,r$ modulo 257. For each input it compares the value
and every derivative with the forward coefficient lists. Dividing
its determinant by $\prod_{j=1}^r j!$ accounts for the evaluation
matrix. Both routes give the stated determinants.
[Square certificate replay](delayed-square-replay.txt).

## How to generate these families

Run `python -B delayed_front.py 11 12 13 14 15` and `python -B width_check.py`.
[Generator](delayed_front.py) and [replay](delayed-front-replay.txt).
Only the budgets are
inputs. The proposals have a prefix of powers of two followed by up to
two increments by smaller powers of two. Call its final degree $p$.
One option appends a singleton of degree $2p$ and opens with the parallel
block S below. Otherwise open with D. Freeze the old space for each block.

| Letter | Heads | New maximum |
| --- | --- | --- |
| S | $2p,p$ | $3p$ |
| D | $h,h$ | $2h$ |
| N | $h,h-1$ | $2h-1$ |

Use N only if the incoming prefix gap was one and the immediately
preceding block has width two. Then the unique difference register below
its top has bound $h-1$. The consecutive gap propagates generically.
In D the new difference can contain the head times the next register.
In N it can contain the square of the next register, and in S it can
contain the degree-$2p$ head times the degree-$(p-1)$ register. The
construction needs only the bounds, which hold at every point. All lower
registers are allowed by the raw trial chart in each factor. For the last
product take the last maximum and the maximum from $\ell$ blocks earlier.
Within each head's own cut, allow all lower registers in that factor.

Let $m$ be the number of products. Normalize each factor by fixing its
leading register coefficient to one and removing constants. At a step
with $k$ previous gates the full count is $2k$. Including readout this
would total $m^2+2$ parameters. For target degree $r$ the loss allowance
is $m^2+1-r$. The generator uses the direct, low-coordinate and symmetric
pair estimates in the increasing prefix. All further scoring is for the
specified restricted family.

At block $i$, let $b_i$ be its width, $u_i=0$ on D and $1$ on S or N,
and $v_i=1$ precisely when the terminal operand reaches back across
that block. The loss relative to unrestricted sequential recording is

$$
  \sum_i b_i(b_i-1+u_i+v_i).
$$

Freezing accounts for $b_i(b_i-1)$, the second factor below the head
costs $u_i b_i$, and the terminal factor omits $v_i b_i$ slots. The
integer increments of this sum at current width $b_i$ are
$2b_i+u_i+v_i$. The lower convex hull of total loss versus available
gates is obtained by merging these increasing lists of increments.
Indeed an exchange of a selected higher increment for a lower available
one improves the allocation. Conversely choosing least increments in
order respects the precedence inside each list. Widths start at two in
this proposal family, and any block immediately before N stays at two.

This optimization is convex in **the total width at fixed heads**
before the following correction. It does not make the highest feasible
output degree convex as a function of the entire product budget.
In particular two different maxima can be realized on unrelated
prefixes with different delay costs.

There is a useful correction. With $n$ old positive pivots and new
maximum $H$, write $q$ for the dimension of the allowed product
space modulo the old space. Then
$$
 q\le\min\{n(n-1)/2+1,H-n\}.
$$
The ambient polynomial space has dimension at most $H+1$. Alternatively
there are $n(n+1)/2$ positive pairs, of which at least $n-1$ independent
directions belong to the old space through previous gate products.
For an independent block, its $b$-plane costs at most $b(q-b)$.
Relative to $b(2n-2-u)$ recording coefficients this adds
$b\max(0,2n-2-u-q+b)$ to the score. A width above $q$ is skipped.

Here one records the successive spaces, including the frozen space
from which the delayed operand is taken. Later D products have full
access to the current space. The restriction on the smaller factor in
S or N is intrinsic to that space on the generic locus of the trial
chart, as it omits the unique top degree. For N the preceding width
is two and the stated gap is one. Likewise, within the delayed cut
the head and arbitrary lower terms can be specified using a basis
of that space. If a trial has a dependent gate, dropping it gives a
shorter program. At the three displayed degrees the elementary
$(m-1)^2+1$ upper bound already excludes dominance of such programs.

A second correction uses earlier cuts. Let the current old space have
maximum $A$ and $n$ positive pivots. At an earlier recorded cut the
corresponding values were $H_j,n_j$, so the present complement has
dimension $s=n-n_j$. Every pair involving an earlier vector has degree
at most $A+H_j$. The remaining pairs span at most $s(s+1)/2$ directions.
Together with the old space itself this gives

$$
 q\le A+H_j+\tbinom{s+1}2-n.
$$

This argument works without knowing any pivots inside a parallel
block. The code takes the minimum of the previous two bounds and
all such cuts at the input, every increasing-prefix gate and every
completed block. Below, numerical values of $q$ denote this upper
estimate. The simultaneous cut bound has the form

$$
 A-n+\tfrac{n(n+1)}2+
 \min_j\{H_j+\tfrac{n_j(n_j-1)}2-n_j n\}.
$$

The last minimum is the lower envelope of affine functions of $n$.
A completed block contributes one more line. If the greedy allocation
incurs no correction it is still optimal. Otherwise the code propagates
the least corrected score at each stage, indexed by consumed width and
the vector of envelope values at all remaining integer sizes. A transition
discards the entries for skipped sizes and takes the pointwise minimum
with the new line. Histories with the same key have identical future
scores because all remaining head degrees and the delay are fixed.
This gives the minimum corrected score over the specified widths. It
does not assert that this score is attained by the coefficient map.
A single optimizing profile is tried at a tie.

| $m$ | Prefix degrees | Letters | Widths | Delay | Loss | Rank over $\mathbf F_{65537}$ |
| ---: | --- | --- | --- | ---: | ---: | ---: |
| 13 | 1,2,4,5,10 | SDDD | 2,2,2,2 | 2 | $5+4+2+2+2+4=19$ | 151 of 155 columns |
| 14 | 1,2,4,5,10 | SNDD | 2,2,3,2 | 1 | $5+4+4+6+2+2=23$ | 175 of 178 columns |
| 15 | 1,2,4,5 | DDDDD | 2,2,3,2,2 | 2 | $4+6+2+6+2+2+4=26$ | 201 of 207 columns |

At 14 the terminal degree is $116+58=174$. The weights on the four
blocks are $1,1,0,1$. The first width is fixed. The one gate above
the four width-two minima goes to the third block.

At 15, fix the prefix $1,2,4,5$, five D blocks, and delay two, so
the output degree is $160+40=200$. There are eleven gates in the five
blocks, each of width at least two. Exactly one block has width three.
The prefix loses four. Before corrections the widths lose fourteen,
and the delayed factor costs four or five according as the extra gate
is in one of the first three or last two blocks. Thus the uncorrected
total is 22 or 23.

The first block has $n=4,H=10,q=6$. Its correction is nine at width
three and four at width two. If it has width three, the second block
has $n=7,H=20,q=13$ and loses two more at width two. Otherwise the
second block has $n=6,A=10,H=20$. The cut at $H_j=5,n_j=4$ gives
$q\le10+5+3-6=12$, improving the direct bound fourteen. Consequently
width three in the second block costs three extra units, while width
two costs none. All later rank corrections vanish in these five tests.

| Position of the extra gate | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Uncorrected loss | 22 | 22 | 22 | 23 | 23 |
| First correction | 9 | 4 | 4 | 4 | 4 |
| Second correction | 2 | 3 | 0 | 0 | 0 |
| Total | 33 | 29 | 26 | 27 | 27 |

The allowance $15^2+1-200=26$ admits only the third position.
This uniqueness is within the five width profiles just specified.
It does not classify all degree-200 circuits. The independent script
[width_check.py](width_check.py) uses the direct cut counts and all
admissible widths for each retained proposal at budgets 11 through 15.
At that scale it rechecks 6076 proposal minima, including this example.
The scores at 14 and 15 use the entire allowance. At 13 one extra
early prefix parameter can be fixed for the square chart.

The proposal check uses reverse differentiation through the products,
including subtraction, at $0,1,\ldots,r$ in the field of 65537 elements.
These evaluation coordinates are invertible on $P_r$. It uses the full
raw lists and chronological index order before the prefix is trimmed
for the separate square witnesses.

## A small-field restriction for the thirteen-gate square chart

Let $H=LM$ and $K=NO$ be the two raw products of degree 120. The first
terminal factor is $F=(1-\gamma)H+\gamma K+p$, where $p$ ranges over
the positive old space through gate ten. The other terminal factor $G$
has degree 30. Write the output as $b F G+cH+dK+r$, with $r$ in the
old space. If $b=0$ then all terminal factor parameters are ineffective.
Otherwise at $\gamma=0$ the variations
$$
 (\delta N,\delta p)=(G,-d O/b),\qquad
 (\delta O,\delta p)=(G,-d N/b)
$$
give two independent kernel directions. Indeed $G$ uses only coordinates
below the degree-60 head, and $p$ has unrestricted old coordinates. At
$\gamma=1$ exchange the two products and use $c$ in place of $d$.
Thus no point over the two-element field has rank greater than 149 in
this particular square chart. Over the three-element field, the same
draw rule with seed 287 and coefficients reduced modulo 3 instead of
257 gives determinant 1, leading output 2. The argument concerns this
choice of chart and field only.
