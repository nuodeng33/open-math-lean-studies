# A finite target bound for the strict Gram identities

The [strict Gram test](GRAM.md) leaves the degrees of its coefficient
matrices open. They can be bounded *linearly* in the weighted Bézout
ratio of each chart, even though evaluation determinants involve
all the inverse points. The proof controls a common denominator
for the entire family of minors, not one denominator per inverse.

Use the original source weights of [J44AB](../J44AB/README.md) and
target weights \(w_j=32-j\). Each new coordinate in the graphs of
[Gram §4](GRAM.md) is homogeneous, with its weight read from its
original source expression. All weights are positive. The following
simultaneous restrictions preserve both directions of (1) there.

| chart | graph ordinary degree | graph weight | weight of each entry of \(G(Y)\) |
|---|---:|---:|---:|
| A | 20 | 113 | 611949220 |
| B | 22 | 117 | 172424083 |
| C | 24 | 97 | 57970979 |

Alternatively drop the ordinary restriction and use just the
**original** source monomials, with the bounds below.

| chart | source weight | target entry weight |
|---|---:|---:|
| A | 84 | 454900305 |
| B | 82 | 120844229 |
| C | 74 | 44225283 |

Thus one could define the space of matrices by ordinary linear
coefficient comparison on the free sources with no unknown degree
or field extension. At a trial target, test the real span for strict
positive definiteness separately on each chart, using the **same**
target. Sufficiency still holds with any smaller lists and lower
degrees. These are worst-case bounds. Expanding the full spaces is
not a practical prescription. No set of three feasible matrices
has been obtained.

## 1. Simultaneous cutoffs in the two gradings

Write \(\Delta=\sum w_j-\sum v_j\), with v the original source
weights. It is \(160,157,141\), respectively. The divided-difference
determinant of [Gram §1](GRAM.md) has total weight \(\Delta\)
over both arguments together, since column j subtracts the weight
of the variable differentiated. Target constants disappear. This
applies on the lifts as well, since every added relation has the
same weight as the new variable and the triangular changes preserve
weights. Splitting the determinant at weight
\(\lfloor\Delta/2\rfloor\) gives at least half the evaluation rank
on every set of simple inverse points, in the sense of Gram §1.
The separating coordinate q has weight 4 and is a single coordinate
also in the new graphs. Adjoining q times this space gives the
strict bound generically by [J44AK](../J44AK/README.md). This proves
the second table's source bounds.

For the first table use the graph and put \(h=19,21,23\),
respectively. Every determinant term has ordinary degree at most
\(2h+1\). We lower bound the weight of any side having at least
\(h+1\) variables counted with repetition. Even weight 2 per
variable suffices for B and C. For A use the following certificate.
In the Jacobian support, if row i with output weight \(a_i\)
has a nonzero derivative in column j with variable weight \(b_j\),
put \(d_{ij}=a_i-b_j\). It is zero for constant entries, and is
the weight of the one variable chosen from either side for a
nonconstant entry. This follows from the quadratic equations,
including for diagonal squares in a telescoping difference.
For any positive integer l give an allowed position the cost
\[
        c_{ij}=0\ (d_{ij}=0),\qquad
        c_{ij}=\min(0,d_{ij}-l)\ (d_{ij}>0).
\]
In a determinant permutation the weight of the chosen side is
at least \(l(h+1)+\sum_i c_{i,\sigma(i)}\) if it has degree above h.
Indeed positions assigned to this side contribute at least
\(l+c_{ij}\), and other positions at least \(c_{ij}\).
The checked minimum assignment costs are

| chart | l | minimum cost | resulting lower bound U |
|---|---:|---:|---:|
| A | 4 | -29 | 51 |
| B | 2 | 0 | 44 |
| C | 2 | 0 | 48 |

If both sides have degree at most h, one has weight at most
\(\lfloor\Delta/2\rfloor\). Otherwise the lower-degree side has
weight at most \(\Delta-U\). Thus every term has one side meeting
both cutoffs \(h,\max(\lfloor\Delta/2\rfloor,\Delta-U)\).
Split accordingly and apply the same rank argument, then add
one q step, costing 1 in degree and 4 in weight. This proves the
first table's two simultaneous graph bounds. These sharpened
cutoffs use generic separation by q. The full ordinary bounds
of Gram §1 do not need that hypothesis.

## 2. A common bound for an evaluation subspace

Here is the degree argument for any one of the three maps. Write
\(K=\mathbb Q(Y)\), \(D=[\mathbb Q(x):K]\), and
\(C=\prod_j w_j/\prod_j v_j\). Let \(p_1,\ldots,p_N\) be homogeneous
polynomials of source weights \(d_j\le W\) spanning \(\mathbb Q(x)\)
over K. Use the evaluation matrix on all D generic inverse points;
write \(\Delta_I\) for its D-column minors in a common ordering.
Then their projective coordinates admit a **primitive polynomial**
representative \(B_I\in\mathbb Q[Y]\) with
\[
                  \operatorname{wt} B_I\le W C .                 \tag{1}
\]
The same bound holds for the polynomial entries of a generic
kernel basis. Indeed use one nonsingular minor and solve for
each extra column in that basis by Cramer's rule, multiplying
each relation by the corresponding \(B_I\). The nonzero free
diagonal is then this same polynomial.

**A common denominator.** Introduce independent parameters \(t_j\)
and the generic element \(g=\sum t_j p_j\). It separates the D
points since the evaluation matrix has full row rank. Therefore
the primitive polynomial relation
\[
  P(Y,T,t)=A(Y)\prod_{\sigma=1}^D
              \left(T-\sum_j t_j p_j(x_\sigma)\right)
\]
is obtained by clearing the common denominator of all coefficients
in T and t. The product is Galois invariant. After removing common
polynomial content in Y, the leading coefficient A still depends
only on Y. Over \(\mathbb Q(t)[Y,T]\) this is the generator of the
kernel of substitution \(Y=F(x), T=g\). Indeed it is irreducible
over \(K(t)\) as a polynomial in T, and primitive over the polynomial
ring by Gauss's lemma, first over \(\mathbb Q[Y]\) with variables
\(T,t\) and then by localization in t.

Give T weight W. The filtered algebra argument of
[J44AK §4](../J44AK/README.md) applies also to the present
nonhomogeneous g. For clarity, put \(L=\operatorname{wt}P\), using
the largest weight of its terms. In the quotient by P the dimensions
through any weight n are those of the polynomial ring through n
minus those through \(n-L\), because weights add under multiplication
of nonzero polynomials. They are at most the corresponding cumulative
dimensions in the source: substitution is injective on the quotient
and does not increase weight. Sum the cumulative inequalities against
\(z^n\) for \(0<z<1\) and cancel \(1/(1-z)\). This gives
\[
 \frac{1-z^L}{(1-z^W)\prod_j(1-z^{w_j})}
                   \le\frac1{\prod_j(1-z^{v_j})},\qquad L\le WC
\]
by taking the leading limit at 1. In particular
\(\operatorname{wt} A\le W(C-D)\).

**All columns at once.** For a prime divisor of \(\mathbb Q[Y]\)
extend its valuation v to the splitting field, retaining the base
normalization. The minimum coefficient valuation of the product of
polynomials in T and t is the sum of the minima: scale each to
minimum zero and multiply nonzero reductions. Therefore
\[
       v(A)=\sum_{\sigma}
          \max\{0,\max_j(-v(p_j(x_\sigma)))\}.
\]
Here the left side uses the absence of common Y content. Every
determinant term takes just one entry per inverse, so
\(v(A\Delta_I)\ge0\). All minors change by the same sign under a
permutation of the inverses. Consequently
\(A^2\Delta_I^2\) is rational with no finite pole, hence polynomial.
Also \(\Delta_I^2\) is homogeneous of weight
\(2\sum_{i\in I}d_i\) as a rational function, by scaling the
source and target. Thus these polynomials have weight at most
\(2W(C-D)+2DW=2WC\).

Ratios of nonzero minors are rational. Clear them to primitive
polynomial coordinates \(B_I\) as in (1). All the polynomials
\(A^2\Delta_I^2\) are one common rational scalar times \(B_I^2\).
That scalar is polynomial because the \(B_I\) have gcd one.
Weights add, giving (1) without doubling the bound.

## 3. Apply the bound and verify it

Take the \(p_j\) to be all distinct list products by index
\(m_r m_s,\ r\le s\), pulled back to the original source. Repeated
values may be retained. They span by the last rank argument of
[Gram §3](GRAM.md). Passing between their coefficients and a symmetric
matrix only introduces factors of two. Use W twice the chosen source
weight cutoff in each table. The polynomial basis above specializes
to a full basis off a proper closed set. On a joint gap choose the
rational specialization and the three rational linear combinations
there as in Gram §3. These combinations have the same entry bound,
so no further degree is needed to clear denominators.

Run `python -B height.py` with python-flint. This replays the graph
identities, verifies both gradings on every equation, and checks
assignment lower bounds by integer row and column potentials plus
matching permutations attaining them. It computes both target
bounds using exact rational weights. The check does not compute a
generic minor. This is a classical proof, without Lean formalization.
