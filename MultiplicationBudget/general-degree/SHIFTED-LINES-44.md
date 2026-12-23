# Seven full real cubic lines at degree 44

This argument uses only seven-product equations at degree 44.
Write $q_j=X^4+a_jX^2+b_jX+c_j$ for the seven real algebraic
quartics of [the shifted coefficient theorem](SHIFTED-COEFFICIENTS.md)
at $n=44$. These satisfy $C_0=C_1=C_2=0$ for the expansion of
$(X+1)^{44}$. They are ordered by increasing $a_j$.

**Theorem.** There is a $\delta>0$ such that, for every $j$ and
every nonzero real $s$, every centered monic $Y$ of degree 44 with
$$
 \left|[X^i]\big(Y-s^{44}q_j(X/s)^{11}\big)\right|
              \le\delta |s|^{44-i},\qquad 5\le i\le42,              \tag{1}
$$
has a real analytic local section in all coefficients by seven
products. The first five ordinary coefficients $Y_0,\ldots,Y_4$
are entirely unrestricted. In particular every point
$q_j^{11}+L X^3+e$, $L\in\mathbb R$, $e\in\langle1,X,X^2,X^4\rangle$
is regular. There is also an open neighborhood of each $q_j$
in centered monic quartics on which (1) holds with a smaller
uniform $\delta$. The constant in (1) is existential.

## 1. Parametrizing the entire line

It suffices to take $s=1$ by dilation. Let $p$ be the positive
power of two for a shape from [the algebraic data](shifted-seven44.txt).
Write $q=p^{-4}q_j(pX)=X^4+aX^2+bX+c$. The three coefficients
are each enclosed to within $2^{-161}$ of the displayed integers
times $2^{-160}$. The coefficient of $X^3$ after this change is
$L/p^{41}$. Its range is still all of $\mathbb R$.

The [interval data](shifted-lines44.txt) use the format
$f,m,z,i,h,d$ followed by 37 integer seeds in units of $2^{-49}$.
The zero-based shape index is $f$, and $S=m/16$ is fixed for that
shape. Apply the further dilation by $S$. Denote $S^{41}L/p^{41}$
by $l$. The three segments in the data cover all real values.

| Mode $z$ | Parameter range | Relation | $v$ | $w$ |
|---|---|---|---|---|
| 0 | $[-1,1]$ | $l=t$ | $1$ | $t$ |
| $-1$ | $(0,1]$ | $l=-1/t^{41}$ | $t$ | $-1$ |
| $+1$ | $(0,1]$ | $l=1/t^{41}$ | $t$ | $1$ |

Each record covers the closed interval $[i,i+h]/2^{24}$.
On the two outer pieces the test even includes $t=0$.
Dilate by $v$ and by the fixed scale $D=d/16$ of that record.
In the notation of [the seven-product equations](QUARTIC-POWERS-67.md)
the physical table has $\mu=1$ and
$$
 \begin{split}
 U^4&=Z+A U^2+B U+C,\\
 (A,B,C)&=(-a(SvD)^2,-b(SvD)^3,-c(SvD)^4),\qquad x_5=D^{41}w .
 \end{split}                                                     \tag{2}
$$
Here $x_5$ is the prescribed slot 3 and the objective is
$Z^{11}+x_5 U^3$ modulo the four readout slots. Thus all the
other 36 entries of the input vector are independent inverse
variables, and the three upper drops $2,3,5$ are fixed at zero.
This is ordinary multiplication in a univariate polynomial basis
of distinct degrees. No truncation has been made in the output.

## 2. Verification

[The driver](shifted_lines.py) reads all 591 intervals, checks
that each line has a single initial scale and tiles all three
closed segments with no gaps. It then encloses (2) for every
point of every interval, allowing the three independent algebraic
coefficient errors quoted above.

* For the $2^{-96}$ calculation it expands powers of the affine
  parameter by the binomial theorem. The coefficient uncertainty
  is bounded by $2^{-161}$ times the largest scale power on the
  segment. The [univariate loader](qface_verify.hpp) sets
  `PURE_CENTER` and `POWER_LINE`. The
  [explicit derivatives](quartic_power44.cpp) use the same
  prescribed right side independently of the inverse variables.
  This check runs with overflow and undefined-behavior traps.
* At $2^{-128}$ it multiplies rational univariate polynomials
  directly, charging the shape errors using absolute sums
  of their coefficients. It then applies
  [the arbitrary-precision test](pure_check.py). The latter
  collects the powers of $U$ in each $Z$-block and reduces in
  descending powers.
* Both calculations round target coefficients down and charge
  one unit for each inexact rounding. The degrees of the four
  entries in (2) are at most four. Both use total degree eight
  for the predictor and a rigorous absolute bound for the
  remaining terms.

The [integer box test](QFACE-CERTIFICATE.md) gives a real
nonsingular zero in all 36 residual rows, with $|h_{\rm gate}|,|v_{\rm gate}|$
and the real splitting variable $\kappa$ bounded strictly away
from zero, $\kappa>0$. The fourth denominator is
$77h_{\rm gate}v_{\rm gate}/9$.
The [transcript](shifted-lines44-replay.txt) gives inclusion
ratios at most $0.999970463$ and $0.999863882$ respectively,
and all three guard margins at least $0.000280470$ in both tests.
Restoring drops two, three and five gives an identity derivative
block, since these outputs are fixed by the prefix formulas
independently of the residual variables. The final four readouts,
leading coefficient and input translation supply the remaining
coordinates.

## 3. One ordinary width independent of the cubic entry

Apply the implicit function theorem on each of the compact
parameter intervals including its endpoints. An ordinary perturbation
of coefficient $i$, $5\le i\le42$, at $s=1$ is multiplied by
$(SvD/p)^{44-i}$. These factors are uniformly bounded, also as
$v\downarrow0$. Conversion to the slot basis has bounded norm
since it is triangular with fixed unit diagonal in variable $U$
and its entries are polynomial in the bounded shape parameters.
Thus a finite subcover supplies a single positive perturbation
size across every interval and shape. For any finite $l$ only
nonzero physical dilations are used. The zero endpoint just
provides uniformity on the tails. At a fixed output all these
scales can be frozen for local inversion. The first five
coefficients are absorbed by the free cubic parameter and the
four readout slots. This proves (1). The assertion for nearby
quartics follows by continuity of the coefficients of the
eleventh power, using half the width if necessary.

Run `python -B shifted_coefficients.py`, then
`python -B shifted_lines.py 44 --jobs 2` with python-flint,
assertions and Clang with signed 256-bit integers. This is
an open set of regular values. It does not determine the
seven-product maximum.
