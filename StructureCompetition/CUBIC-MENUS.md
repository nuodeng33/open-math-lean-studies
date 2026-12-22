# Exact error of a restricted set of cubic inverses

Use $X\mapsto X^3-3a^2X$ for Hermitian or real symmetric matrices
of order $n$, with $a>0$, $b=2a^3$. By [MATRIX-POLYNOMIAL](MATRIX-POLYNOMIAL.md)
it suffices to use the $n+1$ cut positions. Denote by $B_p$ the
closed output allowing at most $p$ eigenvalues above $b$ and at most
$n-p$ below $-b$. The counts and errors here minimize over **all**
presentations retaining $X$. They are attained in the original
polynomial model. Test in the unit ball or sphere for the Schatten
$t$-norm, $1\le t<\infty$, with the same error norm.

## 1. An integer threshold for full coverage

**Theorem 1.** Let
$$
 N=\min(n,\lceil b^{-t}\rceil-1),\qquad r=n-N .
$$
The least number of components with zero worst error is
$$
             K_0=1+\left\lfloor\frac{N}{r+1}\right\rfloor
                =\left\lfloor\frac{n+1}{r+1}\right\rfloor.          \tag{1}
$$
In particular a strictly positive robust advantage survives all
presentations iff $2N>n$. A single component suffices at equality.

**Proof.** A unit target has at most $N$ eigenvalues strictly outside
$[-b,b]$, as the total $t$-mass is one. If $N>0$, every split into
$i$ positive and $N-i$ negative such values is achieved on the sphere
with magnitudes $N^{-1/t}$ and the rest zero. A menu must meet every
integer interval $[i,i+r]$, $0\le i\le N$, and that suffices because
intervals for smaller totals contain one of these. For $N=0$ all
targets are covered. Disjoint intervals starting at the multiples
of $r+1$ give the lower bound. Choose their right endpoints to hit
all intervals. This proves (1), including the convention at exact
thresholds. $\square$

## 2. Exact finite menu optimization

For an integer $p\ge0$, integer $u\ge1$ and desired error $w>0$
write
$$
                   F_p(u,w)=(p+u)(b+w u^{-1/t})^t.
$$
For a nonempty menu $T$ of integer counts, there exists a unit target
at distance at least $w$ from every selected component iff at least
one of the following tests succeeds.

* With $p=\max T$ or $p=n-\min T$, some $1\le u\le n-p$ satisfies
  $F_p(u,w)\le1$.
* With some consecutive $p<q$ in $T$, there are integers $u,v\ge1$,
  $u+v\le q-p$, with
  $$
                   F_p(u,w)+F_{n-q}(v,w)\le1 .                   \tag{2}
  $$

Equivalently assign to each edge and endpoint the largest $w$ passing
its test or zero if none passes. The worst error is the largest of those
costs. Minimal error for at most $k$ components is a minimum bottleneck
path through at most $k$ counts in increasing order. With $t=2$ each
candidate in (2) uses a quadratic equation. With fixed rational $t$ all
comparisons reduce to real algebraic ones for algebraic $b,w$.

**Proof.** For $B_p$ clip the excess positive tail to $b$ after
retaining the largest $p$ positive entries. Do likewise on the negative
side with capacity $n-p$. Optimality follows from the subspace proof
in [SYMMETRIC §2](SYMMETRIC.md), using the subspace where the
approximant is bounded above by $bI$ instead of zero, and then
applying the same argument to negatives. The two-sided residual
magnitudes are bounded below by the corresponding clipped tails.
At most one tail is positive for a given count.

If the target has $i_0$ entries above $b$ and $j_0$ below $-b$, the
exactly covering counts are the interval $[i_0,n-j_0]$. A missed
interval must lie beyond the menu or in one gap. In a gap only the
two adjacent counts matter, one per sign, by monotonicity. Beyond
the menu only the nearest endpoint matters.

Fix each sign's total $t$-mass $s$ and the number of available
positions on that side. On the decreasing simplex of nonnegative
masses $x_\ell$ summing to $s$, the $t$-th power of its tail error
is
$$
          \sum_{\ell>p} (x_\ell^{1/t}-b)_+^t .
$$
This is convex. For $t>1$ the derivative of a term above the
threshold is $(1-b x_\ell^{-1/t})^{t-1}$ and below it is zero.
For $t=1$ use the positive part. The simplex is the convex hull
of uniform initial segments, by successive differences of a
decreasing vector. Thus a maximum occurs on some flat prefix.
With positive error its length has the form $p+u$. It costs at
least $F_p(u,w)$ mass to obtain error $w$ there. The two signs can
be flattened independently, using no more positions than before.
They may need fewer. This proves necessity. Conversely prescribe
these flat prefixes on the respective sides. The position bound
is precisely $u+v\le q-p$. Fill remaining positions with zeros,
then scale up to the sphere if necessary. Both tail errors can
only increase. The single endpoint case is identical with one
sign omitted. $\square$

A worst target can therefore always be taken to have at most **two
nonzero eigenvalues as distinct scalar values**, with arbitrary
multiplicities. In a positive interior edge test both adjacent
errors can be made active at the same value by taking equality
in (2) at the maximizing $w$. Endpoint optima need only one active
sign. The proof does not assume a priori that two different extrema
must balance.

### Implementing a feasibility test

At fixed $w>0$ the derivative in continuous $u>0$ is
$$
     \partial_u F_p=(b+w u^{-1/t})^{t-1}
                    (b-pw u^{-1-1/t}).
$$
Clamp the neighbors of $(pw/b)^{t/(t+1)}$ into the permitted range
to find the first integer minimizer. For an interior edge with
$g=q-p\ge2$, find these two minimizers $u_0,v_0$ on $[1,g-1]$.
Use them if $u_0+v_0\le g$. Otherwise it suffices to take
$u+v=g$, $u\le u_0$, $v\le v_0$. In fact one can first reduce
any index larger than a minimizer to that minimizer and then
increase indices on the decreasing sides until the sum binds.
On each decreasing integer part the forward differences are
nondecreasing. The derivative is increasing up to the continuous
minimum because both positive factors in its negative are decreasing.
For the last integer step crossing that minimum the derivative
on the step is bounded below by its value at the left endpoint.
Consequently the one-dimensional sum on the binding segment is
discretely convex and its minimum follows by binary search.

The edge test only becomes easier for the **adversary** when
$[p,q]$ is enlarged. Use the same $u,v$ and both costs decrease
weakly. Thus for a prescribed tolerance, a shortest successful
menu starts at the largest count passing the left endpoint
constraint and repeatedly jumps to the farthest count allowed
by the edge constraint, stopping when the right endpoint is
satisfied. A larger current count can jump at least as far as a
smaller one whenever that destination still lies ahead. This
proves optimality by induction. For worst error **at most** the
tolerance, use cost less than one for a strict adversarial
violation at positive tolerance. At zero use (1). A one-step
edge has zero cost. The test uses $O(k\log^2(n+1))$ comparisons
and elementary evaluations to decide an error bound for $k$ counts.
These are arithmetic costs, with real comparisons, not a bound
on algebraic bit complexity.

For $n\ge2$, as $b\downarrow0$ the clipped sets converge on bounded balls to
the signature sets of [SYMMETRIC](SYMMETRIC.md) with $m=n$.
Each distance changes by at most $n^{1/t}b$, since eigenvalues
in the clipping band can be set to zero. The limiting **menu**
errors agree with that model, while setting $a=0$ in the matrix
map itself merges all branches. These two operations do not commute.

## 3. Exact local implementation

[cubic_menu.py](cubic_menu.py) accepts an integer size, exponent
one or two, a positive rational fold height and a nonnegative rational
error threshold. It returns a shortest list of positions by the
threshold proof above. Examples for Python 3.11+ use only the standard
library.

~~~sh
python -B cubic_menu.py 4000 2 1/64 1/100
python -B check_cubic.py
~~~

At exponent two the comparison of neighboring costs may involve
several square roots. The code combines equal rational square
classes, then encloses each remaining root by integer square roots
on refining dyadic grids. For completeness the roots in distinct
classes are linearly independent over the rationals. Adjoin square
roots of a basis of their span in the multiplicative group modulo
squares. Inductively the products have distinct characters under
independent sign changes. The next independent square root cannot
already lie in the field, since all sign changes would send it to
plus or minus itself, making it a rational multiple of a single
previous product. It therefore doubles the field and the sign
changes extend. This proves termination even in equality cases.

[The independent test](check_cubic.py) uses at most two positive
radicals per comparison and clears them by squaring after checking
signs. It searches all integer tail lengths for each small edge and
uses unrestricted shortest paths. See the [recorded run](check-cubic.txt)
for 600 comparisons of complete games, 27,800 edge checks and
larger examples. It does not construct large dense matrices.
The [rate calculation](CUBIC-TRANSITION.md) uses the proved formula,
independently of those tests.
