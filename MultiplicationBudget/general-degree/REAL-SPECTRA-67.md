# The individual real degrees through the six- and seven-product boundaries

We test the [real same-degree problem](TYPICAL-COST.md) separately at
each budget. No convexity hypothesis, comparison with eight products,
or monotonicity in the requested degree enters the proof.

| Products | Every polynomial of these positive degrees is exact | Real open image, density not decided here | No same-degree interior in the remaining range |
|---:|---|---|---|
| 6 | 1 through 28, and 30 | 32 | 29, 31, all degrees above 32 |
| 7 | 1 through 40, and 42 | 41, 44 | 43, all degrees above 44 |

Every interior exclusion here also excludes density by
semialgebraicity. At six products **no polynomial** of degree
29 or 31 is possible. At seven, $X^{43}$ itself is attained,
via $2,3,5,10,20,40,43$. A common polynomial relation on the
43-degree coefficients prevents interior. Thus the two kinds
of missing degrees are different.

In the terminology of [typical cost](TYPICAL-COST.md), the largest
typical cost at each of $32,41,44$ is in $\{6,7\},\{7,8\},\{7,8\}$
respectively. At all other positive degrees up through 44 the
same table, together with the earlier results through five products
where relevant, supplies the information at the two budgets in question.
In particular the least budget sufficient for density **decreases**
from 7 to 6 at the transition from degree 29 to degree 30, then
increases again to 7 at 31. This concerns variation in the degree
argument. The disputed maxima stay $d(6)\in\{30,32\}$ and
$d(7)\in\{42,44\}$ irrespective of the test at 41.

## 1. The degrees used

If a program based on $1,X$ can compute every real polynomial of
degree $r\ge2$, one extra product suffices at either $r+1$ or
$r+2$. Write the target as $X^j Q+R$ with $j=1,2$ and $\deg R<j$.
The first productive product supplies $X^2$ up to free readouts.
This statement keeps the degree of $Q$ exactly $r$.

* One and two products reach all degrees through 2 and 4 respectively
  by this rule and a square. Three products give degrees 5, 6 and
  [8](MIXED-HORNER.md), and four give 7, 9, 10 and
  [12](MIXED-HORNER.md).
* Five reach 11, 13 and 14 by the same rule, 15 to 17 by §2,
  and [18](MIXED-HORNER.md) with $c=3,k=2$.
* Six reach 19 and 20 from 18, then all of 21 through 28 by §2.
  For [30 and the holes 29 and 31](../README.md) see the
  existing exact arithmetic and Lean proofs.
* Seven reach 29 from 28, and 31 and 32 from 30. Section 2 gives
  33 through 40, and the [two-product difference](SEVEN-42.md)
  supplies 42. Thus eight also suffice at 41, 43 and 44 by the
  same one-step argument.

The rank and upper proofs for the top degrees are in
[SYNTHESIS](SYNTHESIS.md) and [SEVEN-FLAG](SEVEN-FLAG.md).
At 41 use the ordinary monic factors of [BELLMAN §5](BELLMAN.md)
with ordered head pairs
$$
             (1,1),(2,2),(4,1),(5,4),(9,9),(18,18),(36,5).
$$
The full coefficient differential has rank 42, as checked
both by coefficients and by evaluations. The [five possible
histories](real67_edges.py) after the upper tests all have zero
slack. No inference to real density is made from this rank.

## 2. Nineteen real monomial certificates

Use [these data](real67.json) in the order
$(m,r,\text{word},I,\text{weights})$. Each word consists of pairs
$(a,b)$ of already available positive degrees, with $a+b$ strictly
greater than every earlier degree. The initial positive list is $[1]$,
with $W_1=X$. For each gate take the two monic factors
$$
   W_h+\sum_{j<h} t_i W_j\quad(h=a,b)
$$
using the available positive pivots in increasing order, with a
fresh scalar index at each occurrence. Multiply to get $P$ and
store
$$
                    W_{a+b}=P-\sum_j P_j W_j                        \tag{1}
$$
over the previous positive list, with $P_j=[X^j]P$.
All constants vanish. The matrix on the previous pivot rows is the
identity. One may therefore subtract in decreasing order or perform
all the subtractions simultaneously. These are genuine products
of the indicated degrees. Neither high rows nor errors are clipped.

Form the map $f$ of the nonpivot coefficients of $W_r$ at positive
degrees less than $r$, in increasing order. There are $r-m-1$ rows.
The selected variables have the zero-based indices in $I$. Divide
the stored integer weights by $2^{128}$ to get the proposed center
$x$. Freeze the other variables. The [integer verifier](real67.py)
uses interval endpoints on the grid $2^{-174}\mathbb Z$ with
outward rounding in every product. On the closed box of radius
$\delta=2^{-72}$ in maximum norm it constructs a single dyadic matrix
$B$ satisfying
$$
       \|Bf(x)\|_\infty<\delta/4,\qquad
       \sup_z\|I-BDf(z)\|_\infty<1/4.                               \tag{2}
$$
The approximate inversion used to propose $B$ is outside the
logical tests. The second inequality makes $BDf$ and hence both
square factors invertible. The map $z\mapsto z-Bf(z)$ contracts
the box into itself. Its fixed point has $f=0$ with full derivative.
It supplies a genuine regular preimage of the monic power $X^r$
after adding an independent readout on the $m$ earlier positive
pivots and the constant.

For any real polynomial $Y$ of degree exactly $r$, the monic
$s^{-r}Y(sX)/Y_r$ lies in the resulting open neighborhood for
all sufficiently large $s$. Undo the input change and the output
scaling. This proves exact evaluation, including exceptional
targets.

## 3. Reversed calculation

The [independent ball verifier](real67_adjoint.py) uses the same
words, centers and selected variables, at radius $2^{-80}$. It
runs the products in coefficient balls and calculates derivatives
of (1) backwards. A coefficient functional $c$ on the new register
sends $c-\sum_j\langle c,W_j\rangle e_j$ to the raw product and
$-P_j c$ to each old register, restricted to the appropriate degree.
Correlation against either operand then gives the adjoint on the
other. The two versions of (2) suffice separately.

[Replay](real67-replay.txt) includes both box computations and
the open-image and history checks at 41. The integer boxes require
only Python 3.10 or later. The reversed calculation and second
coefficient-rank check use python-flint. These new checks are
classical, outside the existing Lean formalization.
