# Two integer proofs on the five closed quartic faces

This verifies the limit lemma of [the cubic remainder test](QUARTIC-POWERS-67.md).
For six the real eighth root requires the two signs separately. For
seven a real eleventh root allows either sign. The cover is over the
three normalized quartic coefficients. Its area measures no fraction
of the original degree-32 or degree-44 target space.

## Records and coverage

Each line in [qface32.txt](qface32.txt) or [qface44.txt](qface44.txt)
contains four integers $f,i,j,s$ followed by 25 or 37 integers
encoding $x_0,x_1,\ldots$ in units of $2^{-50}$. The entry $x_5$ is a
fixed nonzero right hand side $z$. All other entries are proposed
centers. Faces $0,1,2,3,4$ respectively fix $C=1,C=-1,B=1,A=1,A=-1$.
In the remaining coordinates, in their order in $(A,B,C)$, the square is
$$
 [i,i+s]/1024 \ \times\ [j,j+s]/1024 .
$$
Each coordinate ranges over $[-1,1]$ except for $B$, which ranges
over $[0,1]$. Check containment, disjoint interiors and the exact
sum of areas separately for each face and sign group. The finite
closed union covers the face, since any missed point would have
a relative neighborhood of positive area.

| group | $C=1$ | $C=-1$ | $B=1$ | $A=1$ | $A=-1$ | total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| six, $z>0$ | 170 | 131 | 256 | 158 | 128 | 843 |
| six, $z<0$ | 128 | 137 | 256 | 251 | 131 | 903 |
| seven | 128 | 323 | 256 | 128 | 128 | 963 |

## Common criterion

Parametrize each square by affine functions of $\theta=(u,v)$ in
$[-1,1]^2$. Write $f_\theta$ for the 24 or 36 residuals in the
[program equations](QUARTIC-POWERS-67.md), with $\mu=D_2=D_3=D_5=0$.
These are polynomial equations in the unknowns. The rational
reconstruction of the prefix and the real split are applied only
after checking their guards. Choose a dyadic matrix $B_0$ and a
degree-eight vector polynomial $P(\theta)$. To find them one can
approximate the inverse derivative at the proposed center and use
$P_d\approx -B_0[f_\theta(P_{<d})]_d$ for homogeneous degrees 1
through 8. The proof evaluates the resulting predictor afresh.
No inverse accuracy or formal-series identity is assumed.

Put $J=D_xf_\theta(P)$, $D=I-B_0J$. Take $D_1$ to be the stored
degree-one part of the polynomial approximation to $D$ and set
$R=(I+D_1)B_0$. The identity
$$
 I-RJ=D-D_1+D_1D
$$
holds for this exact choice of $D_1$, with all previous approximation
errors still included. Compute nonnegative entrywise bounds
$M\ge |I-RJ|$, $R_*\ge |R|$ and $\delta\ge R_*|f_\theta(P)|$ on the
whole square. For a candidate vector of positive radii $r$, bound
the terms of order at least two in $w$ in $f_\theta(P+w)$ by $N(r)$
on $|w|\le r$. This uses triples bounding constant, linear and higher
terms in $w$. The product of triples $(a,b,c)$ and $(d,e,g)$ uses
$$
 (ad,\ ae+bd,\ ag+cd+(b+c)(e+g)).
$$
Add absolute bounds at sums or differences. Each parameter in
$\theta$ has only a constant term with respect to $w$. Each variable
has the triple $(\sup |P_i|,r_i,0)$ with a certified upper bound in
the first position. Check, in every component,
$$
 \delta+Mr+R_*N(r)<r .
 \tag{1}
$$
In the same box verify $h,v\ne0$ and, for seven, $\kappa>0$.
The choices used to find a successful radius have no role in the
conclusion.

For fixed real $\theta$ the map $H(w)=w-Rf_\theta(P+w)$ maps the
closed real box strictly inside itself by (1). Brouwer gives a real
fixed point $w_*$. The absolute estimates also work on the complex
polydisk with the same radii. After rescaling to unit disks, conjugate
$H$ by coordinatewise disk automorphisms sending the fixed point to
zero. Its compact image is contained in some concentric polydisk of
radius strictly less than one. Apply the one-variable Schwarz lemma
to each component on lines through zero in the polydisk. The derivative
of the conjugate at zero has maximum-norm operator bound strictly less
than one. Thus $I-DH(w_*)=R D_x f_\theta(P+w_*)$ is invertible.
Both square factors are invertible, so the fixed point is an actual
zero with nonsingular derivative. This proves regularity even though
(1) only imposed a self-map estimate.

## First implementation

[Six](quartic_power32.cpp) and [seven](quartic_power44.cpp) give
explicit derivatives, stored transposed. [Slot multiplication](qface_product.hpp)
uses the reduced products of powers of $U$ at $\mu=0$.
[Series arithmetic](qface_series.hpp) uses $W=2^{50}$, with 45
integer coefficients through degree eight and a nonnegative
remainder in units of $1/W$. For $p/W\pm e/W$ and $q/W\pm f/W$,
discard products of monomials above total degree eight, bounding
their absolute sum by $T$. Truncate each retained coefficient of
$pq/W$ to an integer. The new error in grid units is bounded by
$$
 \left\lceil\frac{T+e(\|q\|_1+f)+\|p\|_1f}{W}\right\rceil
 +\#\{\text{inexact retained divisions}\}.
$$
For positive integer division use the ceiling of the previous error
divided by the integer plus the count of inexact divisions.
[The inclusion test](qface_verify.hpp) subtracts the two stored
linear coefficients from $D$ and encloses the entire $D_1D$ by
the same rule, including degree nine in the remainder.

For clarity the following are bounds on the fixed-width accumulators.
The code enforces $2^{61}$ on a series' absolute sum including error
and on each nonnegative triple component. Sums of two such signed
64-bit entries fit. Products of series have absolute total at most
$2^{122}$ before division. The high component of a product of triples
uses at most six such terms. The integer matrix for $B_0$ has absolute
row sums below $2^{63}$. Hence its products with coefficient columns
use at most $2^{124}$, plus $2^{100}$ for the identity when needed.
In forming the absolute bound on $R$, each accumulator is checked
against $2^{61} W$ after each addition of size at most $2^{122}$.
The rounded rows of $R_*$ have sum below $2^{64}$. Trial radii stay
below $W$ by the explicit $W/4$ test before enlargement. The last
positive sum uses at most $2^{125}+36\cdot2^{111}+2^{111}<2^{126}$.
These bounds include room for rounding in signed 128-bit arithmetic.
Each driver also has an overflow and undefined-behavior trap run.

## Independent implementation

[The second verifier](quartic_power_check.py) uses Python and
arbitrary-precision FLINT integers with $W=2^{128}$. It collects
each block in $Z$ first and reduces $U^6,U^5,U^4$ in descending
order. At six it differentiates the two actual successive products
instead of using the difference of two squares. It encodes a
bivariate monomial $u^iv^j$ by exponent $17(i+j)+j$. Through degree
sixteen these exponents have no collisions. Thus ordinary integer
polynomial multiplication gives all coefficients, including the
discarded tail. The rounding allowance is 45 grid units for each
series product or scalar division. A 220-bit ball matrix inverse
only proposes an integer matrix. The final inequalities depend on
integers alone.

The second implementation uses units $W^{-2}$ for $D$, $W^{-3}$
for the bound on $R$ and $W^{-4}$ for the bound on $I-RJ$. It
collects signs in each matrix coefficient, including the degree-nine
part, before summing absolute values. The two tests have different
rounding budgets and can accept different radii. Both verify (1).

The [physical checks](quartic_power_physical.py) use ordinary
univariate rational polynomial products, repeated division by the
quartic and the explicit split. For each budget there are 160
nonzero-scale tests, five identities at the limit by evaluation at
twelve distinct values of $Z$ (degree at most eleven), and five
full derivative checks. The four-sample centered derivative formula
is exact here since each single-variable degree in the residuals
is at most four. These checks audit the interpretation of the maps.
The proof on a continuum of shapes uses (1).

## Reproduction

Use Python 3.10 or newer with assertions enabled, python-flint and a
C++17 compiler supporting signed `__int128`. The first drivers use
Clang if available. Set `QFACE_CXX` to select a compiler. The
`--trap` options below are for Clang. The arbitrary precision and
physical checks need no C++ compilation. Worker count affects scheduling.

~~~text
python -B quartic_power32.py
python -B quartic_power32.py --trap
python -B quartic_power44.py
python -B quartic_power44.py --trap
python -B quartic_power_check.py 32 --jobs 5 --progress
python -B quartic_power_check.py 44 --jobs 5 --progress
python -B quartic_power_physical.py
~~~

Replays for [six](quartic-power32-replay.txt),
[seven](quartic-power44-replay.txt),
[arbitrary precision](quartic-power-check-replay.txt) and
[ordinary polynomials](quartic-power-physical-replay.txt) record the
actual checks. The reported ratios are strict inclusion bounds in
(1), with the displayed scaling factors. They are unrelated to
volume estimates for polynomial targets.
