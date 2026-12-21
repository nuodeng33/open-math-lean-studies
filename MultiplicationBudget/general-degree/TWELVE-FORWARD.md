# Twelve products and a degree-128 real open image

In the real model with free linear combinations, a single twelve-product
family has a nonempty open image in $P_{128}$. Together with the
[upper bound](BELLMAN-JUMP.md#an-outer-check-at-twelve-products) this gives $d_{\rm alg}(12)=128$.
The lower bound is independent of that computation. It uses a repeated
triple of products, twice, followed by one final product.

## 1. A chart with two triples

Let $Y_0=X$. For a list $I$ of register indices and an index $h$
write $[h;I]=Y_h+\sum_{i\in I}c_iY_i$. Each appearance uses
independent scalar parameters. At a row $(l,r,s)$ in the following
table form $Y_i=l r-Y_s$ with the subtraction omitted at a dash.
A range of indices includes both endpoints.

| $i$ | $l$ | $r$ | $s$ | Degree bound for $Y_i$ |
| --- | --- | --- | --- | --- |
| 1 | $[0;\varnothing]$ | $[0;\varnothing]$ | – | 2 |
| 2 | $[1;0]$ | $[1;0]$ | – | 4 |
| 3 | $[2;0,1]$ | $[2;0,1]$ | – | 8 |
| 4 | $[3;0,1,2]$ | $[2;0,1]$ | – | 12 |
| 5 | $[4;0,\ldots,3]$ | $[2;0,1]$ | – | 16 |
| 6 | $[5;0,\ldots,4]$ | $[5;0,\ldots,4]$ | – | 32 |
| 7,8 | $[5;0,\ldots,4]$ | $[5;0,\ldots,4]$ | 6 | 28 |
| 9 | $[6;0,\ldots,5,7,8]$ | $[6;0,\ldots,5,7,8]$ | – | 64 |
| 10,11 | $[6;0,\ldots,5,7,8]$ | $[6;0,\ldots,5,7,8]$ | 9 | 60 |
| 12 | $[9;0,\ldots,8,10,11]$ | $[9;0,\ldots,8,10,11]$ | – | 128 |

Read out $c+\sum_{i=0}^{12}b_iY_i$. The column count is
$$
              2+4+5+6+3\cdot10+3\cdot16+22+14=131.
$$
The two products at 7 and 8 each have the same $Y_5^2$ term as
product 6. The two products at 10 and 11 similarly share $Y_6^2$
with product 9. Subtracting the first product of the triple gives
the stated degree bounds for every choice of coefficients.
Repeated labels such as 28 denote two distinct registers. All
subtractions are free and all later lists are legal.

## 2. An independent coefficient check

Use the standard-library [twelve_forward.py](twelve_forward.py).
Set $s=1$. Before each draw replace $s$ by $48271s\bmod2147483647$,
and take the coefficient $s\bmod257$. Proceed down the table, first
left then right, in the written order of free indices. Finally draw
$b_0,\ldots,b_{12}$ and set $c=0$. Retain $c$ as the last derivative
coordinate.

Propagate coefficient lists over $\mathbf F_{257}$, with one list
per derivative and one for the ordinary value. At a product take
$(\partial l)r+l(\partial r)$ and include $-\partial Y_s$ on each
subtraction row. The degree-128 coefficient is 135. The Jacobian
has rank 129. With columns numbered from zero one can delete columns
118 and 119 and retain an invertible square matrix. Since the whole
map has integer coefficients, the minor is nonzero over the reals
at the same integer point. The inverse function theorem supplies
the real open image.

The same script verifies the chronological pivots
$$
        0,1,2,4,8,12,16,32,28,24,64,60,56,128.
$$
At the first triple use the two differences as rows and the
coefficients of degrees 28 and 24 as columns. At the second use
degrees 60 and 56. The two matrices modulo 257 are
$$
      \begin{pmatrix}241&97\\82&196\end{pmatrix},
      \qquad
      \begin{pmatrix}254&235\\171&50\end{pmatrix}
$$
with determinants 218 and 14. To see why no omitted higher
coefficient can change the real pivot, write $A,H,G$ for the
three leading vectors just before a triple, with degrees $a,h,g$.
For each difference the terms strictly above $\max(a+g,2h)$
are a scalar multiple of $AH$. Canceling the $a+h$ coefficient
therefore cancels all these terms. Here the next bounds are
24 and 56. The nonzero determinants give the same next pivot in
characteristic zero. The calculation uses the entire old span,
so at the second triple a linear combination of the two degree-28
differences supplies the degree-24 direction.

## 3. Conditional dimensions and a reusable pattern

Let $V_k$ be the space after gate $k$, $W_k$ its part with zero
constant term. Write $\kappa_k$ for the dimension of the kernel of
$\mathrm{Sym}^2 W_k\to P$, prior to quotienting out $V_k$. The
script gives the following ranks at the indicated seed.

| $k$ | Positive pairs | Rank | $\kappa_k$ | $\dim(V_k^2/V_k)$ | Projective tangent dimension |
| --- | --- | --- | --- | --- | --- |
| 5 | 21 | 21 | 0 | 16 | 10 |
| 8 | 45 | 44 | 1 | 36 | 16 |
| 11 | 78 | 77 | 1 | 66 | 22 |

For the upper rank at $k=8$, the 39 pairs with at least one
old member in $W_5$ belong to $W_5^2+W_5^3$. Each member of $W_8$ outside the old list is a
combination of products of $W_5$, and two old factors themselves
give degree at most 32. Thus the part above degree 34 comes from
triples of degrees in $1,2,4,8,12,16$. The largest possible sums
are $48,44,40,36$, with one, one, two and three unordered triples.
There is no sum 35. In the three triples of weight 36 the coefficient
at 35 is always nine times the cubic coefficient of the monic
quartic. Indeed for a leading register of degree $4j$ the next
coefficient is $j$ times that cubic coefficient, by the first five
products. Thus these three triples supply only one direction above
34. The high rank is at most five. The low rank is at most 33,
from degrees 2 through 34, so the 39 pairs have rank at most 38.
Their relation persists at $k=11$. Together with the nonzero minors
this gives the asserted kernel dimensions. To pass to $V_k^2/V_k$
subtract another $k$ dimensions, since all $k$ gate registers are
positive-pair combinations and none of their span uses degrees 0 or 1.

For the last column the script chooses the two factors on the list
$Y_0,\ldots,Y_k$ with coordinate polynomials in the index $j$
given by $1+5j^2+7j^3$ and $7+7j^2+11j^3$. Both have maximal
degree. The rank of their two multiples of $W_k$ modulo $V_k$,
less one, is $2k$. This attains the normalized factor bound.
The [same-head dimension formula](HETEROGENEOUS-BLOCKS.md) now gives conditional
triple prices $3\cdot10$ and $3\cdot16$. The first five gates cost
at most $0+1+3+5+6=15$ by normalized recording, followed by at
most 22 for gate 12 and 14 for readout. The sum is 129. Equality
at the generic point of this open image forces saturation at every
cut, by the telescoping identity in [the saturation criterion](SATURATED-HISTORIES.md).

For a larger triple the pattern of the top degrees is stable.
If before a step the top three degrees are $a,a-4,a-8$ with $a>8$,
three generic products of pairs of monic degree-$a$ factors give
$2a,2a-4,2a-8$. Indeed choose the first product $A^2$, the second
$A(A+H)$, the third $A(A+G)$ to witness the three leading rows,
then use the upper-degree cancellation argument above. The choices
need not be made literally at the generic point. This gives a
repeatable rule for assigning pivots and physical register bounds.
It makes no claim of full output rank under arbitrarily many
repetitions.

## 4. Recovering the construction from a degree and a budget

The [search](balanced.py) takes the two integers $m,r$ and an optional
prime. It uses no prescribed prefix, number of doublings, or block
widths. Its trial family consists of a strictly increasing k-product
prefix ending at $r/2^t$, followed by t blocks of maximal-degree
products. The last block consists of one product. These restrictions
apply only to construction. The upper bound is unrestricted.

With n positive old pivots, b parallel products have a loss at least
$$
 b(b-1)+b\max\{0,2(n-1)-q+b\},\qquad q=\binom n2+1.                  \tag{1}
$$
Indeed each product costs at most $2(n-1)$ parameters using the
common old space. Recording the whole b-plane instead costs at most
$b(q-b)$ because the product quotient has dimension at most q.
Compare with the unrestricted sequential price $2b(n-1)+b(b-1)$.
If $b>q$ the block cannot add b pivots. At fixed total width the
first contribution is minimized by widths differing by at most one.
The search tries those widths in both monotone orders for the
nonterminal blocks. This is a heuristic for choosing lower witnesses.
It is not asserted that the second contribution is minimized this way.

Filter with (1) and the [one-step prices](BELLMAN.md), using the
necessary loss budget $m^2+1-r$. For the prefix through 16 displayed
above the loss is at least five and the remaining seven gates have
three blocks. After reserving the last one the only possible widths
are $3,3$ since $b_1+b_2=6$ and $b_1(b_1-1)+b_2(b_2-1)\le12$.
This is the same degree-16 pivot used in the
[six-gate A ending](SYNTHESIS.md#3-results-and-exactly-where-classification-stops).
The first witness found on input $12,128$ is precisely the table in §1.

The search verifies its lower witnesses by evaluating at
$0,\ldots,r$ and propagating derivatives in reverse. The coordinate
change from coefficients is invertible over the prime field. It
uses the same seed and modulus as §2 but a different differentiation
direction, matrix construction and elimination code. Both computations
are in [the replay](twelve-replay.txt).
