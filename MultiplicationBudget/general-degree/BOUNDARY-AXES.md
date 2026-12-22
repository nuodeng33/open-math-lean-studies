# Regular real programs around the degree-drop face at 44 and 56

Use the real coefficient charts of [CUBIC-LINE](CUBIC-LINE.md).
At degree 56 only history 39 is needed. In the same-degree
charts first make the polynomial monic and translate to remove
the next coefficient. A regular inverse means full rank on all
$n-1$ remaining coefficients. Leading scaling and translation
then restore the complete degree-$n$ family locally.

**Theorem.** At $(n,m)=(44,7),(56,8)$ the uncentered polynomial
$X^n+X^{n-1}$ has a regular real inverse using $m$ products.
More generally let $P=\sum_{i=0}^n a_i X^i$ be an ordinary
uncentered real polynomial with $a_na_{n-1}\ne0$. The sufficient
conditions
$$
 |a_i|\,|a_n|^{\,n-1-i}\le
          2^{-132}|a_{n-1}|^{\,n-i}\qquad(3\le i\le n-2)            \tag{1}
$$
give a regular real program. The entries at 0,1,2 are
unrestricted. Row 4 is included in (1), since translation
can move it into row 3. At $(32,6)$ the same assertions hold
in each of A, B, C with the larger constant $10^{-8}$ by
[J16](../degree32/function-field-abc/J16/README.md).

Consequently every point of exact degree $n-1$ has an open
neighborhood in the full coefficient space in which **all**
degree-$n$ polynomials have regular real programs, for either
leading sign. The entire space of degree at most $n-1$
belongs to the closure of those degree-$n$ regular outputs.
The closure here is in the coefficient space allowing leading
coefficient zero. No conclusion of same-degree regularity at
the lower-degree points themselves is needed.

## 1. Exact verification of the two centers

Use the following centered target:
$$
                 D_n=(X-3/(2n))^{n-1}
                         (X+3(n-1)/(2n)).
$$
It is the translation of $X^n+\tfrac32 X^{n-1}$ by $-3/(2n)$.
The two integer rows in [the seed file](boundary-axes-seeds.txt)
start with $n$, followed by the $n-1$ original chart coordinates
in units of $10^{-17}$. They are just proposals.

The [checker](boundary_axes.py) uses python-flint with 320-bit
real balls and assertions enabled. It evaluates the untruncated
centered monic chart of CUBIC-LINE, including all final readouts.
In particular the two central directions are
$$
 A=(M+N)(M-N)+\kappa(R+K)(R-K),\qquad B=MR-NK .
$$
For $\kappa>0$ the two genuine products
$(M\pm\sqrt\kappa R)^2-(N\pm\sqrt\kappa K)^2$
give $A,B$ by addition and subtraction. At the two centers
the intervals for $\kappa$ lie respectively in $(0.50,0.51)$
and $(0.10,0.11)$.

Write $f$ for the vector of the chart output minus $D_n$ in
the slots $0,\ldots,n-2$. For a derivative in one coordinate
the code adds $X^{64}$ to that coordinate and takes the resulting
coefficients at offset 64. Each term at fixed order in that
coordinate has ordinary degree at most $n<64$, so the extracted
block is exact as a derivative formula.

After five midpoint Newton proposals let $x_0$ be the dyadic
center and $C$ the matrix of midpoints of an enclosure of
$Df(x_0)^{-1}$. On the whole maximum-norm box of radius
$r=2^{-68}$ about $x_0$, the [replay](boundary-axes-replay.txt)
checks
$$
 \kappa>1/10,\qquad
 \|C\|_\infty<2^{20},\qquad
 \|Cf(x_0)\|_\infty<2^{-150},\qquad
 \sup\|I-C Df\|_\infty<1/8.
$$
Thus any perturbation of $D_n$ in those $n-1$ entries by a
vector $b$ with $\|b\|_\infty\le 2^{-92}$ admits a fixed point
of $x\mapsto x-C(f(x)-b)$ in the box. Indeed the image has
distance from $x_0$ at most
$2^{-150}+2^{-72}+r/8<r$ and the map is contractive.
The last matrix bound implies both $C$ and the chart
derivative are invertible. The solutions are real analytic
locally, including across the faces of the stated target box.

The [independent reverse pass](boundary_reverse.py) starts again
at the rational seeds. It uses the [two original product directions](seven_cubic_reverse.py)
with a positive square root, differentiates by reverse propagation,
and adds back the cubic reference term. Four midpoint proposals
at 288 bits give a box of radius $2^{-66}$ satisfying the same
strict bounds, using an interval inverse at the last center.
This proves the same perturbation radius independently of the
offset-64 derivative calculation. The replay includes both checks.

## 2. The uncentered estimate

Set $l=2a_{n-1}/(3a_n)$, keeping its sign. Normalize by
$P(lX)/(a_n l^n)$. The top terms are
$X^n+\tfrac32 X^{n-1}$ and every remaining coefficient with
$i\ge3$ has absolute value at most
$2^{-132}(3/2)^{n-i}$ by (1). Translate by $-3/(2n)$.
For every $j\ge3$ the perturbation from $D_n$ is bounded by
$$
 \begin{split}
 2^{-132}(3/2)^n
       \sum_{i=j}^{n-2}\binom ij(3/(2n))^{i-j}
 &\le 2^{-132}(3/2)^n(1-3/(2n))^{-n}\\
 &<2^{-96}.
 \end{split}
$$
Indeed $(3/2)^{56}<2^{33}$ and the other factor is less
than $e^2<8$. Take the constant, linear and quadratic rows
from the certified target first, then give them arbitrary
values by direct final readout. This last adjustment preserves
full rank because those three output columns are constant
unit directions and the corresponding readout parameters
occur nowhere else. Undoing the affine normalizations proves
the theorem. At every point with $a_n=0$, $a_{n-1}\ne0$
the inequalities in (1) are strict, giving the asserted
neighborhood by continuity. Such points are dense in
$a_n=0$, giving the full closure statement.

## 3. Consequences for worst errors and individual lower targets

There is an explicit uniform approximation on the lower
coefficient ball. Suppose $a_n=0$ and $|a_i|\le1$ for
all lower entries. For any $0<\epsilon<1$ choose
$\sigma=1$ if $a_{n-1}\ge0$ and $-1$ otherwise. Then
$$
          P+\sigma\epsilon X^{n-1}
                      +2^{-132}\epsilon^2 X^n
$$
satisfies (1), since the new next coefficient has magnitude
at least $\epsilon$ and $2(n-1-i)\ge n-i$ for $i\le n-2$.
The Euclidean coefficient distance is at most
$\epsilon+2^{-132}\epsilon^2$. This also works with the
opposite leading sign. In a homogeneous coefficient norm
one may subsequently rescale nonzero outputs to the unit
sphere without increasing the budget. In particular any
positive maximum of distance from the degree-$n$ program
closure on the unit sphere must be attained at exact
degree $n$. No assertion that this maximum is positive
is made.

More strongly, for an individual fixed polynomial of degree
at most $n-1$, one can vary just the leading entry:
$P+\epsilon X^n$ has a real program for every sufficiently
small nonzero $\epsilon$ of either sign. At degree $n-1$
use (1). If the next coefficient vanishes and a remaining
active coefficient is nonzero, divide by $\epsilon$ and use
[ALL-LINES](ALL-LINES.md) on the resulting centered line.
The remaining case is $P\in\langle1,X,X^2,X^4\rangle$,
where the monomial needs only the indicated degree chain
with the low powers available. For example the chains ending
at 44 and 56 are $2,4,8,12,24,20,44$ and this chain followed
by $56=44+12$, using $20=12+8$. To retain the parallel history use $X^{12}(X^{12}+X^8)$ and subtract $X^{24}$ for the twenty. This last direct argument
makes no claim about the derivative at the monomial.
