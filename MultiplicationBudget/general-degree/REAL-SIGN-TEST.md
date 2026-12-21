# Finite real sign tests for arbitrary product budgets

The following is a specialization of standard methods from computational real
algebraic geometry. It gives one exact arithmetic procedure for **all three**
boundary questions in [WEIGHTED-LIFTS](WEIGHTED-LIFTS.md). It is not a claim
of an efficient solver for the open budgets. Relevant background includes
[Basu's survey](https://arxiv.org/abs/1409.1534), the
[Hermite trace formula](https://web.stanford.edu/~mluciano/m2book.pdf#page=122)
and [Le and Safey El Din on parametric systems](https://arxiv.org/abs/2011.14136).
Below the original equations need not have finite generic fibers, be reduced
or contain any smooth real point.

**Claim.** In the unrestricted same-degree model one can determine
$d_{\rm alg}(m),d_{\mathbb R}(m),d_{\rm ex}(m)$ and also
$d_{\rm all}(m)$ by rational arithmetic and comparisons in
$2^{O(m^5)}$ operations. This is an arithmetic operation bound, without
any bit-cost assertion. Two finite trace computations replace a search
for classification or real inverse branches. One can use a smaller
parametrization first if it exhausts the relevant target set. If it covers
only all generic outputs, the exact-everywhere test still needs the omitted
exceptional cases.

## 1. The actual equations

Use $N=m^2+4m+2$ weights $w$ for the universal flattened program with
m product slots, including both inputs at each slot and the readout. Zero
and redundant gates are allowed. They can be removed at no extra cost.
Write its output as $\sum_{j=0}^{2^m} F_j(w) X^j$. Induction at the
product gates gives $\deg_w F_j\le 2^{m+1}-1$. For a target of degree
$r\le 2^m$ put
$$
  S_y(w)=\sum_{j=0}^r(F_j(w)-y_j)^2+\sum_{j=r+1}^{2^m}F_j(w)^2 .
$$
Only $y_r\ne0$ will count. For the four boundaries it suffices to test
$0\le r\le\min(2^m,N-1)$, by algebraic dependence of more than N
coefficients. For the last boundary check **all** degrees up to a proposed
cutoff. Do not assume that attainable degrees form an interval.

The second sum is essential. Even requiring $\inf S_y=0$ would only
test approximation using unrestricted output degrees. The exact same-degree
test used here starts by deciding whether $S_y$ has a real zero.

## 2. Turning all fibers into finite algebras

Choose an even number $2D>\deg_w S_y$, for example $2^{m+2}$.
Set $d=2D-1,\ B=d^N$. For $t>0$ put
$$
 \varepsilon=t^{B+1},\qquad
 f=S_y+\varepsilon\sum_i w_i^{2D},\qquad h=t^B-f .
$$
The gradient algebra $\mathcal A=\mathbb R[w]/(\partial f/\partial w_i)_i$
has dimension B, with the monomial basis $0\le\deg_{w_i}<d$ in
each variable. Indeed in a total-degree order the leading terms are
$2D\varepsilon w_i^d$, pairwise relatively prime after normalizing.
The reductions decrease total degree and commute on their only critical
pairs (a multiple of $w_i^d w_j^d$ admits the common reduction replacing
both powers). This proves the basis assertion. All operations use rational
polynomials in y and Laurent polynomials in t before specialization.

For each **fixed** real y the following are equivalent.

1. $S_y$ has a real zero.
2. For all sufficiently small positive t there is a real critical point
   of f with $h>0$.

In fact f is coercive and attains its minimum $u(t)$. A zero of $S_y$
gives $u(t)\le C_y\varepsilon<t^B$ eventually. If no zero exists, then
$u(t)/\varepsilon\to\infty$, since a bounded subsequence of that ratio
would give bounded minimizers and a limiting zero. We verify that
$u(t)\le t^B$ cannot hold even along a sequence tending to zero.
The characteristic polynomial of multiplication by f in the gradient
algebra, after clearing powers of $\varepsilon$, is a nonzero polynomial
$$
                \sum c_{ij}\varepsilon^i U^j,\qquad 0\le j\le B,
$$
vanishing at every critical value. The coefficients here are for fixed y.
On such a sequence set $z=u(t)/\varepsilon\to\infty$, so $z\le t^{-1}$.
Minimize $i+j$ over nonzero terms, then maximize j among these minimizers.
Divide the equation at $u(t)$ by $\varepsilon^{i+j}z^j$ at that choice.
The other terms of the same total degree tend to zero. The larger total
degrees contribute $O(\varepsilon z^B)=O(t)$. This contradicts the
nonzero selected coefficient.

The threshold $t^B$ itself is not a critical value for all sufficiently
small t. Substituting it in the same polynomial gives distinct exponents
$(B+1)i+Bj$ since $0\le j\le B$. These arguments require no common
rate over the target space.

## 3. A sign formula at the target

For $a\in\mathcal A$, form the real symmetric matrix of the bilinear form
$$
             H_a(v,w)=\operatorname{Tr}(M_{avw}),
$$
where $M$ denotes multiplication in $\mathcal A$.
Its signature equals the sum of $\operatorname{sgn}a$ at the different
real critical points. To check the formula even with nilpotents,
decompose the finite algebra into its local factors. The trace on each
is the residue-field trace times the positive module length, by the
filtration by powers of the maximal ideal. Nilpotents are in the radical
of the pairing. Each real residue gives the stated sign. A complex
residue gives zero signature, as the nonzero form on its real two-plane
has opposite signs.

Thus the number of critical points passing the threshold is eventually
$$
                 \tfrac12(\operatorname{sig} H_1+
                              \operatorname{sig} H_h).              \tag{1}
$$
It counts critical points of the auxiliary function, **not** the number
of circuits. Decide positivity of (1) by the signs of the coefficients
of the characteristic polynomials of the two symmetric matrices.
Indeed, after dropping zero roots, sign variations for the polynomial
and its reflection give the exact numbers of positive and negative roots.
Descartes gives upper bounds, their sum is at most the degree by checking
each gap between nonzero coefficients, and all roots are real.

Take the first nonzero coefficient in ascending powers of t for each
sign, or use sign zero if all coefficients vanish. Clearing denominators
by positive scalars and powers of t, we obtain a finite list of rational
polynomials $g_i(y)$, also including $y_r$. For all real targets the
signs of this list decide exact membership. For the generic tests one
can keep only the first coefficient that is not identically zero for
each sign and discard identically zero tests. This shorter list works
off its zero sets. The construction handles real singular points and
unbounded weight families without a choice of a regular inverse.

## 4. Which signs can occur?

For density or algebraic dominance keep just the strict sign patterns
of the shorter list. The union of the corresponding regions is open
dense. Algebraic dominance at degree r means some nonempty such region
with $y_r\ne0$ passes (1). Euclidean density at degree r means every
such nonempty region passes. An entire open region failing (1) is an
actual omission of the full same-degree image. No assertion about an
exceptional individual point is needed.

Here is a finite way to test all nonempty strict sign patterns of a list
$g_1,\ldots,g_s$ of nonzero polynomials. Put $G=\prod_i g_i$.
Choose $D'>\deg G$. For small $\tau>0$ take the critical algebra of
$$
                     G(y)^2-\tau\sum_j y_j^{2D'} .                  \tag{2}
$$
It has dimension $B'=(2D'-1)^{r+1}$ by the same basis argument.
Each nonempty strict sign region contains a real critical point for
every sufficiently small $\tau>0$. Indeed choose any point in that
region. The value there is eventually positive. On the boundary
$G=0$, giving a nonpositive value, and at infinity (2) tends to
minus infinity. A maximum on the closed region is therefore attained
in its interior. There are only finitely many sign patterns.

For any subset I the signature of $H_{G^2\prod_{i\in I}g_i}$ in this
second algebra is the sum of the corresponding sign products at the
critical points with $G\ne0$. Take the eventual signs by the lowest
powers of $\tau$ as in §3. We can avoid enumerating $2^s$ rows:
start with the empty sign pattern and the empty product. Maintain a
square invertible matrix M, with columns the realized patterns so far
and rows independent sign products on them. On adding the next sign
there are just two candidate extensions per column. Query the previous
row products and also each times the new sign. Up to indexing, the
matrix is
$$
                         M\otimes
                  \begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$
Invert to get the counts, drop columns of count zero and retain a basis
of rows. At each step all points are filtered by **the full** $G^2$,
including tests not yet processed. Hence no valid later pattern is lost.
At most $1+2s B'$ trace queries suffice.

For exact coverage everywhere use the longer list, including lower
dimensional sign patterns. To obtain these using strict tests only, fix
a small $\eta>0$ and then a much smaller $\delta>0$. In (2) use the list
$$
      1-\eta^2\sum y_j^2,\qquad
      g_i-\eta,\quad g_i+\eta,\quad g_i-\delta,\quad g_i+\delta .
$$
Keep points in the open ball of radius $1/\eta$. Read the three possible
signs from $g_i>\eta,\ g_i<-\eta,\ |g_i|<\delta$, respectively,
discarding intermediate values. Take $\tau\downarrow0$ first, then
$\delta\downarrow0$, finally $\eta\downarrow0$, using the successive
lowest nonzero powers for sign computations. Each realized sign pattern
has a fixed witness satisfying these strict tests for small enough
$\eta$ and then $\delta$; a small perturbation can avoid other
equality walls in the augmented list. Conversely, for fixed $\eta$
take a sequence with $\delta\downarrow0$. Compactness gives a limiting
point with the required zeros, and all intended nonzero signs have
magnitude at least $\eta$. This proves correctness even on exceptional
sets. Omitting the bound on y could introduce spurious zero patterns
from points escaping to infinity.

## 5. Operation count

Here are details of the deliberately loose bound. The first gradient
degree d is at most $2^{m+2}$, $N=O(m^2)$, and $B=2^{O(m^3)}$.
The circuit coefficients can be built by convolution. Products of basis
monomials in the trace tables, including the multiplier h, have total
weight-variable degree $O(Nd)$. All their normal forms can be computed
in order of increasing total degree. There are at most
$\binom{N+O(Nd)}N=2^{O(m^3)}$ monomials involved. Each step along a
reduction path drops the degree by at least one, contributes degree at
most two in y, and changes the t exponent by at most $B+1$ in absolute
value. Addition and multiplication of matrices, and characteristic
polynomials by traces of powers through B and Newton identities, leave
the number of sign polynomials and their degrees bounded by $2^{O(m^3)}$.
Powers with negative t exponents can always be cleared by a common
monomial before taking signs. Since $r+1=O(m^2)$, even dense expansion
of the resulting y-polynomials uses $2^{O(m^5)}$ rational operations
with ordinary polynomial arithmetic.

The product G, also for the augmented list, has degree $2^{O(m^3)}$.
We may take $D'=1+\deg G$ using total degree in all its variables.
Thus $B'=2^{O(m^5)}$. The same normal-form calculation now has
$r+1=O(m^2)$ variables, gradient degree $2^{O(m^3)}$, and multiplier
degree at most $3\deg G$. The number of monomials required is at most
$2^{O(m^5)}$. The coefficients have only the three scalar parameters
$\tau,\delta,\eta$, with degrees bounded by $2^{O(m^5)}$ by the
same path-length argument. The trace queries, characteristic polynomials
and row selections require at most polynomially many operations in these
bounds. Running over all candidate degrees preserves the stated bound.

## 6. Reductions that can be made before this test

For $r\ge5$, center the monic target and set the low three coefficients
to zero as in [the weighted reduction](WEIGHTED-LIFTS.md#1-the-precise-boundaries).
For density and algebraic dominance it suffices to use the two slices
with coefficient at $X^{r-2}$ equal to $+1$ or $-1$. Each half
of the complement of the zero wall is a product of its slice and the
positive dilation parameter, with inverse given by taking a positive
square root. For dominance one passing open set on either slice suffices;
for density both slices must be dense. This leaves $r-5$ varying
coefficients. For exactness the wall also has to be tested.

For $m\ge4$ the first three products can be replaced by just six
possible types of real spaces. Start with $P_2$ and append the two
columns in a row of this table. All displayed parameters are free and
$Q=X^4+uX^3$.

| Further columns | Number of parameters |
|---|---:|
| $X^3,X^4$ | 0 |
| $X^3,X^5+vX^4$ | 1 |
| $X^3,X^6+vX^5+wX^4$ | 2 |
| $Q,X^5+vX^3$ | 2 |
| $Q,X^6+vX^5+wX^3$ | 3 |
| $Q,X^8+2uX^7+vX^6+wX^5+zX^3$ | 4 |

To see exhaustion, omit redundant gates, then if necessary pad the
space by multiplying a member of highest degree by X. The first gate
gives $P_2$; the next gives $P_3$ or $P_2+\langle Q\rangle$.
Above $P_3$ the new pivot is 4, 5 or 6. Above the quartic space it is
3, 5, 6 or 8. The coefficient at degree 7 of the octic is forced by
the two quartic factors. These statements follow by adding the two
input degrees and reducing at old pivots. Conversely the first three
rows follow from $X^4=X^3X$, $X^3(X^2+vX)$ and
$X^3(X^3+vX^2+wX)$, respectively. For the fourth row reduce
$(Q+cX^2)X$. For the fifth reduce
$(Q+cX^2+dX)(X^2+eX)$; the displayed coefficients become
$u+e,\ d+ce-u(ue+c)$ and can be prescribed. For the last row use
[the two distinct quadratic coefficients](SEVEN-FLAG.md#2-a-finite-collection-of-normalized-choices-at-a-generic-target).

For each further gate before the last, remove the constant coordinate of
each input and normalize the last nonzero coordinate on the ordered old
register list to 1. This preserves the next span and requires just
$2(i-1)$ or fewer parameters at gate i. At the last gate take only
a first input F normalized in the same way. With V the old span the test is
$$
                       y\in V+FV .
$$
Indeed the second input and the readout are completely free; old outputs
are included as well. This condition involves all rows up to the maximum
degree, with zeros appended to the target. Make A from the coefficient
columns of V and their products by F and let $C=[A\mid y]$.
For each possible rank j test the two equations
$$
      v\,e_j(A^{\mathsf T}A)=1,\qquad e_{j+1}(C^{\mathsf T}C)=0 ,
$$
where $e_j$ is the sum of the principal minors of size j, with
$e_0=1$. For a real Gram matrix it is positive exactly up to the rank.
One auxiliary scalar v suffices. Use the sum of squares of the two
equations at §2 and take the union of the resulting predicates over
all discrete choices. The continuous dimensions are now at most
$$
      4+\sum_{i=4}^{m-1}2(i-1)+(m-1)+1=(m-1)^2-1 .
$$
This gives 24, 35, 48 and 63 variables at budgets 6 through 9. This is
a reduction in variable count, not a guarantee of smaller trace matrices:
the degrees of the Gram determinants can be large. Further structural
information such as the [single generic history at seven products](SEVEN-FLAG.md)
should be used first when available.

## 7. What was actually computed

[real_sign_examples.py](real_sign_examples.py) uses exact SymPy
arithmetic. It applies both trace stages to $w^2=y$ and $w^3=y$.
The first example is the one remaining real condition after recording
the sum of the two factors in the [unordered-pair example](REAL-DESCENT.md#4-why-the-unordered-degree-needs-a-sign-test).
The strict signs are computed rather than assuming that every formal
combination can occur. For instance the quadratic case has real tests
$y,y+1$, and the outer calculation eliminates the sign pair $(+,-)$.
At the walls themselves the univariate test recomputes the leading
terms after substitution. The quadratic image has an open omission and
the cubic image is the whole real line.

For the separate test $S(u,v)=u^2+(uv-1)^2$, taking $u\to0$ and
$v=1/u$ gives infimum zero but the equations have no common real zero.
The 25-dimensional critical algebra gives zero passing points. This
checks the distinction between an unattained infimum and a real circuit
at the exact target. [Replay](real-sign-replay.txt). These are unit tests
of the method. No full-budget density computation at degrees 32, 44,
56 or 72 is claimed.
