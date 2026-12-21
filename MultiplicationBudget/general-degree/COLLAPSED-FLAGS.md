# Exact lifts that cannot return the lower flag, even after affine changes

Use the real model with exact output degree and Euclidean closure.
Let $(r,d)$ be any of
$$
                         (44,32),\quad (56,44),\quad (56,32).
$$
Use $m=(r+40)/12$ products for the upper problem and
$j=(d+40)/12$ products for the lower one. Write $P_k$ for all
polynomials of degree at most $k$. We use the seven-product chart
(3) and the **one** eight-product chart (4) of
[CUBIC-LINE](CUBIC-LINE.md). In the [eight-product table](eight-flags-replay.txt)
this is row 39.

**Theorem.** Fix any monic centered real $Y$ of degree $d$.
For real $\lambda$ write $L=|\lambda|^{1/(r-d)}$. For all sufficiently
large $|\lambda|$ of either sign the polynomial
$$
       Z=X^r+\sum_{i=d+1}^{r-2} a_i X^i+\lambda Y,\qquad
                  |a_i|\le 2^{-106}L^{r-i},                       \tag{1}
$$
has a regular real inverse with $m$ products. The assertion is
simultaneous for all the indicated high coefficients and is uniform
over bounded sets of $Y$. Every coefficient is matched exactly.
The chosen inverse can be taken analytic on each sign region.

Let $W_k$ denote the space of $1,X$ and the first $k$ products of
this inverse. In the original variable, as $|\lambda|\to\infty$,
$$
                  W_{m-1}\longrightarrow P_m,\qquad
                  W_m\longrightarrow P_m+\langle Y\rangle .         \tag{2}
$$
Use ordinary convergence of spaces in the Grassmannian in $P_r$.
More strongly, let $Y$ be general, allow **any** sequence of input
changes $X\mapsto aX+b$, $a\ne0$, with both coefficients allowed to
vary or diverge. No subsequential limit of the changed $W_m$ contains
a $j$-product realization space of $Y$. Even limits of lower realization
spaces for targets approaching that general $Y$ are excluded.

In particular taking $a_i=0$ and dividing (1) by $\lambda$
gives exact lifts of $Y+\lambda^{-1}X^r$ on **both** sides.
The existence of the lifted solutions does not use reachability of
$Y$ at the lower budget. This identifies a problem with descent from
arbitrary solutions of perturbed higher-degree targets. It does
not rule out selecting special inverses or different high data, nor
does it give any counterexample to local convexity. In (2) the limit
has degree $d$, so the higher-degree exact programs alone cannot be
used as a sequence in the same-degree closure for the lower problem.

## 1. Six real inverse neighborhoods

For each sign $\sigma=\pm1$ use the center
$$
                              X^r+\sigma X^d.
$$
[The dyadic proof](collapsed_flags.py) gives a real analytic
branch on the neighborhood of radius $2^{-105}$ in the maximum
norm of the centered monic coefficients. Write $\widehat W_i$ for
its register spaces, and use $H,T,A,B$ from CUBIC-LINE. Two further
facts hold throughout these neighborhoods.

1. Projection of $\widehat W_{m-1}$ to rows $0,\ldots,m$ is invertible.
2. For **every** real $b$, projection of the first six products and
   $1,X$ to the Taylor coefficients at $b$ of orders $0,\ldots,7$
   has rank at least seven.

Here are details of the proof and its reproduction. The seed list is
in `collapsed_flags.py`. Divide the integers by $10^{17}$, round
down at 224 bits and refine four times as in
[dyadic_chart.py](dyadic_chart.py). Take the closed box of radius
$2^{-78}$ about the resulting exact dyadic center. Write $\Phi$
for the square chart, $B_0$ for the proposed inverse matrix,
$z$ for the center, and $y_*$ for the target coordinate vector.
The script checks $\kappa>2^{-5}$ and
$$
  \|B_0\|_\infty<2^{26},\qquad
  \|B_0(\Phi(z)-y_*)\|_\infty<2^{-145},\qquad
  \|I-B_0D\Phi\|_\infty<1/4
$$
on the indicated domains. The correction bound is at the center,
the derivative bound on the whole box. Since
$2^{-145}+2^{26}2^{-105}+2^{-80}<2^{-78}$,
the contraction $v\mapsto v-B_0(\Phi(v)-y)$ stays inside the box.
Its fixed point is regular and depends analytically on $y$.
The four free polynomials $1,X,X^2,X^4$ take care of their own
rows. For the first extra fact the check takes the determinant on
rows $3,5,6,7$ of $H,T,A,B$ and, at eight products, includes row
8 and the seventh product. Its absolute value is above $2^{-24}$.

For the second fact take the two order-three determinants on
Taylor rows $5,6,7$ of $(H,T,A)$ and $(H,T,B)$. Their entries are
polynomials in $b$ since row $i$ of $f$ is
$\sum_{k\ge i}\binom{k}{i}f_k b^{k-i}$. The determinants have
degrees at most 26 and 22. They never vanish simultaneously over
the reals. To verify this last assertion, take the two signs of $b$
and on each half-line test both the polynomials and their reversals
on $[0,1]$. For $f(t)=\sum f_i t^i$ of degree at most $n$, its
Bernstein coefficients multiplied by $n!$ are
$$
                    \sum_{i=0}^k f_i\binom{k}{i}
                                     n!/\binom{n}{i}
                    \quad(0\le k\le n).
$$
This follows by expanding $t^i(t+1-t)^{n-i}$. All multipliers are
integers. Subdivide at midpoints by successive averaging, which
is the binomial expansion on the two subintervals. A subinterval
passes when **one** determinant has all Bernstein coefficients
strictly of one sign on its whole parameter box. Depth at most
22 suffices. Adding the four independent Taylor columns of
$1,X,X^2,X^4$ proves the claimed rank. This is an interval check
for all translations, with no sampling of translations.

[Dyadic replay](collapsed-flags-replay.txt).
A [second check](collapsed_flags_reverse.py) with python-flint uses
the two actual products with $\sqrt\kappa$ and reverse differentiation
to certify the same six regular centers.
[Reverse replay](collapsed-flags-reverse-replay.txt).
Run `python -B collapsed_flags.py` and
`python -B collapsed_flags_reverse.py` with assertions enabled.
The first proof uses only the standard library.

## 2. Scaling and collapse

Use the following elementary fact. Suppose polynomial subspaces
in a fixed degree bound converge, and projection to the first
$k+1$ coefficients on the limiting subspace has rank at least $q$.
After $X\mapsto cX$ with $c\to0$, every limit of the changed spaces
contains a $q$-dimensional subspace in $P_k$. Indeed take $q$
converging basis elements with independent projections. On their
span the projected coefficient matrix before scaling is bounded
below uniformly in the Euclidean norm. For $0<|c|\le1$ the projection
after scaling is bounded below by a constant times $|c|^k$,
whereas the higher rows have norm $O(|c|^{k+1})$. By compactness
a subsequential limit of these $q$-planes has the stated property.

For (1) normalize first by $\widehat Z(X)=L^{-r}Z(LX)$. The
coefficient at $d$ is exactly $\sigma=\operatorname{sgn}\lambda$.
All lower coefficients are $\sigma L^{i-d} Y_i$, tending to zero
uniformly for bounded data. All higher free coefficients are at
most $2^{-106}$ in absolute value. Section 1 therefore supplies the
inverse. Undo the scaling to obtain an actual degree-$r$ program.
The scaling of chart parameters and target coefficients is
invertible, so regularity persists.

Pass to a subsequence on which the normalized high entries converge
and the sign is fixed. The normalized register spaces converge:
the chosen branch extends across the closed high box and the
degrees of the basis elements are fixed. Apply the elementary
fact with $k=m$, $q=m+1$, $c=1/L$ to $\widehat W_{m-1}$.
Its limit after the input change is $P_m$. Since $Z/\lambda$
tends to $Y$ and $\deg Y>m$, adjoining the last output proves (2).
All subsequences give the same limit.

## 3. Arbitrary changes of input

Absorb the scaling from §2 into the proposed input change and write
the resulting spaces as $\widehat W_m(aX+b)$. Again pass to a
subsequence on which the normalized target converges. The limiting
normalized target has the form
$$
        X^r+\sum_{i=d+1}^{r-2} c_i X^i+\sigma X^d.                  \tag{3}
$$
For the lower problem, all programs for general $Y$ have one of
the dominant histories in [SYNTHESIS](SYNTHESIS.md). A lower
space has dimension $j+2$, with intersection of dimension four
with $P_7$. Both statements hold also for limits at a general $Y$.
In detail take the Zariski closures of the incidences of normalized
flags with output. The dominant six- and seven-product charts give
irreducible incidences of dimension equal to the target dimension
by generic finiteness. They cover all the general flags by the
normalizations in [PREFIX-ORBIT §1](PREFIX-ORBIT.md#1-the-invariant-and-generic-finiteness).
In these closures an increase of the intersection dimension is
a proper closed rank condition and projects to a set of smaller
dimension. Discard those projections and the finitely many
nondominant histories. Equivalently, on the monic centered slice
use the square normalized charts and avoid leading-coefficient
zeros of the algebraic equations for their coordinates and the
reciprocals of the pivot guards.

Consider first bounded $b$ and $a\to0$. The second Taylor fact
gives a subspace of dimension at least seven in $P_7$ in the limit.
For $|b|\to\infty$ and $a/b\to0$, first divide each monic degree-$k$
basis element evaluated at $bX$ by $b^k$. The resulting polynomials
converge to the distinct monomials of the upper pivots, including
0 and 1. Their Taylor matrix at 1 through order seven has rank
at least seven, since the successive functions $\binom{k}{i}$
are polynomials of degrees $i$ in the distinct exponents. Apply the
same argument at 1 with scale $a/b$. Either case rules out
containment: a subspace of codimension $m-j\le2$ inside the
limiting space would intersect $P_7$ in dimension at least five.

In the other cases pass to a subsequence with either $a,b$ bounded
and $a$ tending to a nonzero value, or $|a|\to\infty$ with
$b/a$ bounded. The limiting upper space is then an affine transform
of a normalized limiting space or the span of the corresponding
translated monomials. In either situation its pivot degrees are
unchanged. Neither upper history has a pivot 32.

For $d=44,r=56$ the space through degree 44 has dimension nine,
so the proposed lower space would have to equal it. There are
only ten high coefficients in (3). The family of possible
degree-44 outputs in the limiting spaces, even allowing arbitrary
affine changes, has dimension at most $10+2+9=21$. Indeed the
chosen normalized inverse on the box is semialgebraic by uniqueness
in a fixed box and its polynomial equations. One can also use
algebraicity of the branch. The translated monomial case needs
only the translation and the readout. These families cannot
contain a general point of the 43-dimensional centered monic
slice. This proves the assertion uniformly over the high data,
including changes of input chosen after seeing the inverse.

The same argument applies if the limiting upper space is required
to contain a limit of lower spaces realizing targets tending to
a general $Y$. In particular the failure of this kind of descent
does not depend on bounded lower program weights.
