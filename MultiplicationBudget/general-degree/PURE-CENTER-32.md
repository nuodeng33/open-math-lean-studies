# Every nontrivial centered quartic eighth power is a regular six-product value

Let $\mathcal R$ be the real outputs of degree exactly 32 from
$1,X$ by at most six nonscalar products with free linear combinations.
All neighborhoods below are in ordinary coefficient space. A local
section chooses *all the actual program weights* as functions of the
target, with exact output and no terms of higher degree.

**Theorem.** Put $E=\langle1,X,X^2,X^4\rangle$. For every
$$
 Q=X^4+aX^2+bX+c,\qquad (a,b,c)\ne(0,0,0),\qquad e\in E,
$$
the point $Q^8+e$ has a real analytic local section in history B,
with product degrees $2,4,8,12,20,32$. In particular a whole
neighborhood lies in $\mathcal R$. This includes quartics with
repeated roots, real roots of either multiplicity and no real roots.
The [quantitative version](PURE-RADIUS-32.md) gives a common
weighted neighborhood for all such $Q$.

At **every** $X^{32}+e$ the value itself is attainable,
but a [continuous local section](LOW-SELECTION-67.md) does not exist
even using arbitrary histories. Thus in this family the condition
$(a,b,c)\ne0$ characterizes both continuous and real analytic local
selection. For any real quartic of degree four, divide
by its leading coefficient and translate away its cubic term first.
The exceptional pure powers are exactly those of scalar multiples
of fourth powers of linear polynomials. If a readout is added, the
condition on $e$ refers to the centered coordinates.

The proof uses one six-product chart. It makes no assumptions about
any other budget.

## 1. Keeping the full multiplication table

Define
$$
 \rho=\max(|a|^{1/2},|b|^{1/3},|c|^{1/4}).
$$
Take $|\sigma|=1/\rho$ with the sign chosen so that
$$
 (A,B,C)=(-a\sigma^2,-b\sigma^3,-c\sigma^4),\qquad B\ge0.
$$
The largest absolute coordinate is one. For a scale $s>0$ put
$\tau=s\sigma$, $U=\tau X$, $Z=\tau^4 Q(X)$. Then
$$
       U^4= Z+\widehat A U^2+\widehat B U+\widehat C,\qquad
       (\widehat A,\widehat B,\widehat C)=(s^2A,s^3B,s^4C).       \tag{1}
$$
We use the [quartic equations](QUARTIC-POWERS-67.md) with **coefficient
one on $Z$** throughout. No parameter is sent to zero in (1).
Slot $4i+j$ stands for $Z^i U^j$, $0\le j<4$. The slots through 32
are a basis by ordinary leading degree. The goal after scaling the
output by $\tau^{32}$ is $Z^8$ modulo the four free slots
$1,U,U^2,Z$. The table and scale can be held fixed when inverting
the map locally at this target.

Use $h,b_1,j_1,k_0,v$ at indices $0,\ldots,4$. Set the fixed
right side at index 5 to zero. For the three upper slots
$D_2=D_3=D_5=0$ of drops 2, 3, 5 from 32, put
$$
 \begin{aligned}
 H &= Z^2+(hU^2+vU)Z+5hvU^3/2,\\
 T &= Z^3-(hU^2+vU)Z^2/2
       +(-hvU^3/2+b_1U^2+j_1U)Z+k_0U^3 .
 \end{aligned}
$$
The first two products give $U^2,U^4$, so $Z$ and all four readouts
are available. Products three and four give $H,T$ up to available
linear terms by the prefix identities in the cited equations. The
fourth denominator is $10hv$. Let $[i]_V$ mean the linear combination
of the ordered list $V$ with weights beginning at $x_i$, and use
$E'=(Z,U^2,U,1)$. Form
$$
 \begin{aligned}
    M&=T+[6]_{(H,E')}, & K&=H+[11]_{E'},\\
    L&=[15]_{(H,E')}, & V&=[20]_{E'},\\
    Y&=\big(K(M-L)+V\big)(M+L)+x_{24}K .
 \end{aligned}
$$
The parentheses in the last line specify exactly the two remaining
products. The 24 equations require slots 28 through 3 except 27
and 4 to vanish. Their 24 variables are $x_0,\ldots,x_{24}$ except
$x_5$.

If the derivative of these equations is invertible and $hv\ne0$,
restore the independent $D_2,D_3,D_5$ in the general prefix formulas.
These three output coordinates equal their three inputs identically,
giving a block triangular derivative. The four readout coefficients
give four further independent rows. This accounts for all 31 free
coordinates on the monic centered slice. Real analytic inversion
is valid with the same nonzero denominator in a neighborhood.
Leading normalization and translation give the last two degrees
of freedom in the full coefficient space. In particular, even at a
boundary of two cells one can use a single local section on an open
set in **all** coefficient directions. Smooth gluing across cells
is unnecessary.

## 2. Finite cover and arithmetic proof

A row of [the data](pure-center32.txt) is
$f,i,j,w,d$ followed by 25 integer seeds for $x$ in units of
$2^{-49}$. Here $s=d/16$. A row covers the **closed** square
$$
          [i,i+w]/65536 \ \times\ [j,j+w]/65536
$$
in the remaining two coordinates in their order in $(A,B,C)$.
The ranges are $[-1,1]$ for $A,C$, and $[0,1]$ for $B$.

| $f$ | Fixed coordinate | Squares | Minimum grid width | Maximum grid width |
|---:|---|---:|---:|---:|
| 0 | $C=1$ | 116 | 4096 | 16384 |
| 1 | $C=-1$ | 1,274 | 512 | 4096 |
| 2 | $B=1$ | 1,654 | 512 | 8192 |
| 3 | $A=1$ | 1,799 | 256 | 8192 |
| 4 | $A=-1$ | 2,525 | 256 | 8192 |

Of the 7,368 rows, 7,299 use $s=1$ and 69 use $s=2$. The
[first check](pure_center.py) rules out overlap of interiors by
dyadic alignment and testing every ancestor, then checks exact
areas. A missing point of a face would leave a relatively open
set of positive area. The [independent check](pure_check.py)
instead partitions the first coordinate at all square edges and
verifies gapless coverage in the other coordinate on each strip.

For each row write $\theta\in[-1,1]^2$ for the two affine position
coordinates and $F_\theta$ for the 24 equations with (1). Each
implementation uses its own polynomial predictor $P(\theta)$ and
matrix $R(\theta)$, with bounds $M\ge|I-RDF_\theta(P)|$,
$R_*\ge|R|$ and $b_*\ge|F_\theta(P)|$. The
[integer proof of the box criterion](QFACE-CERTIFICATE.md) applies
to (1) with the extra $Z$ term retained in every product. In detail
it bounds the nonlinear terms of $F_\theta(P+z)$ of degree at
least two in $z$ by $N(r)$ on $|z|\le r$, and verifies
$$
                  R_*(b_*+N(r))+Mr<r                           \tag{2}
$$
componentwise, as well as strict lower bounds on $|h|,|v|$ on that
box. All predictor and inverse choices are proposals only.

For fixed real $\theta$, the polynomial map
$z\mapsto z-R F_\theta(P+z)$ sends the closed box strictly into
itself and has a real fixed point. The same estimates give a
relatively compact image in the open complex polydisk with those
radii. Move the fixed point to the origin by disk automorphisms.
The Schwarz lemma on lines gives derivative norm strictly less
than one in the resulting unit polydisk. Thus $R DF_\theta$ at
the point is invertible. Both factors are square, so we have a
genuine zero with invertible derivative. This proves the theorem.

### Details specific to the two verifiers

* [C++ equations](quartic_power32.cpp) use the
  [physical product rule](qface_product.hpp) with `PURE_CENTER`.
  In the case $U^6$, the new terms are $ZU^2$ and $\widehat A Z$,
  since $U^6=ZU^2+\widehat A U^4+\widehat B U^3+\widehat C U^2$.
  The target is always zero at the fixed index. The
  [series](qface_series.hpp) and [inequality test](qface_verify.hpp)
  use 96 fractional bits, signed 128-bit entries and signed 256-bit
  accumulators. The absolute sums have cap $2^{121}$ in grid units.
  A product of two sums costs at most $2^{242}$ and the higher
  component of a triple uses at most six such products. The initial
  matrix has row sums below $2^{123}$ and each final entrywise
  majorant is capped at $2^{121}$. In a final row even 48 products
  of two capped entries fit within $2^{248}$. Overflow and undefined
  behavior traps were enabled. The [first transcript](pure-center32-replay.txt)
  gives an upper bound $0.999999250$ for the maximum inclusion ratio.
* [FLINT integer arithmetic](quartic_power_check.py) with $2^{128}$
  as unit denominator uses a further Newton proposal, arbitrary
  precision throughout the final inequalities and a different
  implementation of multiplication and differentiation. It
  multiplies by collecting blocks in $Z$ and reducing $U^6,U^5,U^4$
  in descending order. Its [own transcript](pure-check32-replay.txt)
  also supplies the margins for [the explicit radius](PURE-RADIUS-32.md).
* [Formal identities](pure_symbolic.py) compare the chart with an
  ordinary polynomial expression reduced by the monic quartic, and
  compare all 576 derivative entries symbolically. The
  [physical audit](pure_physical.py) separately checks prefix
  identities with the three upper entries variable and tests
  ordinary univariate products at rational centers. The two
  [symbolic](pure-symbolic32-replay.txt) and
  [physical](pure-physical32-replay.txt) replays supplement (2).

The default quartic and `NIL_TARGET` preprocessed equations at 32 and
44 were byte-identical to commit `534992bf` under
`clang -E -P -x c++ -std=c++17`.

## 3. What remains at the monomial

At $X^{32}+E$ [the three low coefficients](ORDINARY-356.md)
bound the ordinary missed fraction by $O(r^{7/25})$ at radius $r$.
This permits thin open gaps. By [weighted dilation](WEIGHTED-LIFTS.md)
the assertion
$$
      X^{32}\in\operatorname{int}\overline{\mathcal R}
$$
is equivalent to $d(6)=32$. Indeed every monic degree-32 target
$P$ moves to $X^{32}$ under $s^{32}P(X/s)$ as $s\downarrow0$,
with the inverse dilation preserving exact degree and the budget.
The theorem gives whole neighborhoods at the other powers, with
radii shrinking as the monomial is approached. It does not give
a neighborhood of the monomial in the closure.

### Reproduction

Use Python 3.12, python-flint 0.9 and Clang with support for signed
`_BitInt(256)` in C++17 mode. The second verification and the
identity checks require no C++ compiler. Keep assertions enabled.

~~~text
python -B pure_center.py 32 --jobs 4
python -B pure_check.py 32 --jobs 3
python -B pure_symbolic.py 32
python -B pure_physical.py 32
~~~
