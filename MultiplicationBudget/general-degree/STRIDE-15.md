# A 15-degree tail beyond the regular 70 chart

Use the [degree-70 program](NINE-70.md) and its coordinates. Write
$$
 V=(H,R,Q,X^2,X,1),\quad W=(P,E,B,H,R,Q,X^2,X,1).
$$
For $r=70,85,\dots,250$ append one actual product and read out
$$
 Y_{r+15}=Y_r(D+[z_{r:r+6}]_V)+[z_{r+6:r+15}]_W+\kappa_rY_{70}.
$$
The intervals of indices are zero-based and exclude the right endpoint.
Set $\kappa_{70}=0$. For $r\ge85$ use the successive fixed integers
in the certificate, divided by $10^{17}$ and rounded down to a multiple
of $2^{-224}$. They depend on the final budget, as do all the coordinates.
All outputs remain monic of the indicated degree, with no coefficient
truncation. The two squared spacings are $z_{22},z_{44}$.
In particular all larger-budget solutions reparametrize the old program.

## Certified conclusions

**Theorem.** With m products every real polynomial of exact degree
$15m-65$ can be evaluated for $9\le m\le22$. Each of these
degrees admits a regular monomial and a real analytic choice
of weights. For the nine-product case use [the base proof](NINE-70.md).
For the remaining cases use the thirteen rows below. These extend
the degree at **the same budget** beyond the earlier
[degree-12 recurrence](BRIDGE.md). They do not determine the
maximal degrees.

### Direct certificate

Run `python -B stride15.py` with Python 3.10 or later, no packages
required. The [forward script](stride15.py) uses
[the common register function](nine70.py) and the
[integer interval proof](EIGHT-55.md#3-an-integer-certificate-on-2).
Each record in [the data](stride15-seeds.json) gives a seed and a list
of fixed readout scalars in units of $10^{-17}$, rounded down to
the $2^{-224}$ grid. At the j-th step the list contains a row of
$j-1$ scalars multiplying the registers from $Y_{70}$ through
$Y_{70+15(j-2)}$ in order, starting at $j=1$ with the empty row.
In this table only the first entry of each nonempty row can be
nonzero. For the variable center take three dyadic Newton proposals.
The exponents $a,b,e,d$ give the box radius $2^{-a}$, upper
bounds $2^b,2^{-e}$ on inverse norm and center correction, and
derivative defect $<2^{-d}$ in maximum norm.

| Degree | a | b | e | d |
|---:|---:|---:|---:|---:|
|85|50|18|150|2|
|100|55|22|140|2|
|115|55|22|140|2|
|130|75|24|130|2|
|145|75|24|130|2|
|160|75|24|130|2|
|175|96|32|125|2|
|190|96|32|125|2|
|205|96|32|125|2|
|220|96|32|125|2|
|235|96|32|125|2|
|250|96|32|125|2|
|265|96|32|125|2|

[Integer replay](stride15-replay.txt). Both squared spacings are
strictly above $1/256$ on every box. Only real multiplications of
the claimed degrees are used, including the two parallel pairs.
With any prescribed lower coefficient vector of maximum norm at most
$2^{-a-b-1}$, the fixed Newton operator maps the closed box
strictly into itself since $2^{-e}+2^{-a-1}+2^{-a-2}<2^{-a}$.
It contracts and gives a nonsingular preimage. As in the base
proof, monic normalization and a small positive scaling give the
analytic choice over every exact-degree input.

### Reverse check with the actual factor pairs

Run `python -B fifteen_reverse.py` with python-flint.
This [separate program](fifteen_reverse.py) reads only the seeds
and fixed scalars, at 320 bits of precision. It forms both
parallel pairs by the two actual products involving the square
roots and then takes their linear combinations. In the first pair
the old correction in slots $10,5,4,2$ can be calculated on the
unreduced low expression in each case. Indeed H vanishes at the
three lower pivots, R has no fourth or second coefficient, Q no
second coefficient, and the linear correction vanishes. The
normalizations of higher zeros and leading units are the identities
of [the two-pair proof](NINE-70.md#1-a-direct-program), valid
throughout the real box. Interval inclusion alone would not
justify discarding an output coefficient.

For each lower output coefficient the script differentiates by
reverse propagation on the scalar graph. It uses three new point
proposals and a fixed matrix of inverse midpoints. The
[reverse replay](stride15-reverse-replay.txt) gives one common
choice $(a,b,e,d)=(90,32,140,2)$ and verifies the two splitting
guards on all thirteen boxes. The same contraction argument applies.
The checks share no derivative implementation.

## Removing the start and end restrictions on the bound

For every integer $m\ge8$ **the exact degree** $15m-65$ has
a regular monomial. The family above handles $9\le m\le22$,
and [the eight-product chart](EIGHT-55.md) handles $m=8$.

For $m\ge23$ use the explicit integer point in
[HORNER-SEED §3](HORNER-SEED.md#3-an-explicit-integer-point-with-h2q).
With $c+k$ gates it gives degree $2c(k+1)$ and keeps all powers
through $X^c$ identically available. With $u$ more products we can
raise the degree by **any** integer from $0$ through $cu$.
For a step of length $1\le j\le c$, multiply the current output
by $X^j$ and add an arbitrary polynomial of degree below $j$.
At the monomial point the differential is triangular with the
new $j$ coefficients first. A zero step costs nothing.

Except at $m=24$ put
$$
 c=10,\qquad u=\left\lceil\frac{m-23}{4}\right\rceil,\qquad k=m-c-u .
$$
Here $k\ge0$ and the desired increment is $20u-5(m-23)$.
It lies in $[0,10u]$, since for $m-23=0$ or $m-23\ge2$
we have $(m-23)/4\le u\le(m-23)/2$. For $m=24$ take
$c=12,k=11,u=1$ and add seven to 288. This proves the claim
at all the indicated budgets without extrapolating the numeric
centers.

For $m\le7$ the line $15m-65$ is dominated by known lower bounds
on the maximum, including [30 at six](../README.md) and
[42 at seven](SEVEN-42.md). Thus $d_{\rm ex}(m)\ge15m-65$
globally. There is a construction at the stated exact degrees
from eight onward. Beyond 22 the degree obtained by optimizing
$2c(m+1-c)$ already gives a larger maximum lower bound.

## How the proposals were obtained

Here are the equations for the reverse search, not additional
hypotheses in the integer proofs. They apply to a regular prefix of
degree r with old coordinates x, a monic multiplier D of degree h, tuner
polynomials $V_i$ monic of degrees $e_i<h$, and correction vectors
$W_j$. For a set I of $\#W$ coefficient positions whose square
submatrix is invertible, let $W'_i$ be the combinations with the
identity in columns I. Thus $[X^j]W'_i=\delta_{ij}$ for $i,j\in I$.
Use a scalar continuation parameter $s>0$ and write
$$
 \widehat D=D(x;X)+\sum_i d_i s^{e_i}V_i(x;X/s),\qquad
 X^{r+h}-\sum_{i\in I}b_i s^{-i} W'_i(x;sX)
       =\widehat D\,Q+R,\qquad \deg R<h.
$$
The equations imposed are precisely
$$
      R=0,\qquad [X^j]Y_r(x)=s^{r-j}[X^j]Q\quad(0\le j<r).
$$
At $s=1$ the required multiplier coefficients are d and the
correction coordinates are the row b times the inverse of the
original coefficient submatrix. This change of coordinates avoids
optimizing an ill-scaled set of low readout variables before division.
The derivative of division is obtained by dividing
$\delta(\widehat D Q+R)-Q\,\delta\widehat D$ by $\widehat D$.
The path at $s\ne1$ is not claimed to be an allowed circuit.

With $I=0,\ldots,w-1$, $w=\#W$, and $w\ge9$, the limiting
scaled basis consists of $X^i$ for $i\in I$. At zero the old
equation returns to $Y_r=X^r$. Use the multiplier
$$
        D_0=D+\sum_i d_i X^{e_i}
$$
at the previous approximate solution. In the six-tuner example the
six positions are 10,5,4,2,1,0, in that order. Optimize their actual
coefficients $a_i=[X^{e_i}]D_0$, so initialize
$d_i=a_i-[X^{e_i}]D$. With
$X^{r+15}=D_0 Q_0+R_0$, take the six residuals
$[X^{9,\dots,14}]R_0$ and initialize b with the remaining entries
(including a tenth adjustable row if used). The Jacobian in each
trial direction $a_i$ is the same projection of
$-X^{e_i}Q_0\bmod D_0$. When $w>9$, requiring all six residuals
at zero is just one initialization, with the additional initial b
coordinates zero at an ideal solution.

**First step exception.** In the supplied 70 seed reflection forces
a deficient 9-by-9 block in columns $0,\ldots,8$ of W.
The available even correction rows are $E,B,H,Q,X^2,1$, six
rows supported on only five even slots in that interval. Instead
use $I=(0,1,2,3,4,5,6,8,10)$, with complement
$7,9,11,12,13,14$ for the six-residue solve. At that symmetric seed
the reduced forms have no lower powers than their respective pivots,
by parity. Along a general path this is not an ordinary initial system
at s zero: a coefficient of degree 7 under pivot 10 could acquire
$s^{-3}$. The search starts at a small positive s and does not
assume extension of a path through zero. At approximately 0.9988 the
first shooting path turned back before reaching one. A tangent
predictor and a correction in its normal hyperplane followed it
through the turn and to a later crossing of one. For r at least 85 use
$W,Y_{70}$ with $I=0,\ldots,9$. Old and new $\kappa$'s are
allowed to change during continuation by minimum norm corrections,
then frozen for final verification. The preliminary 6-variable
least squares fit need not have zero residual, in particular the fits
for the steps to 145 and 160 did not. All search outputs, including the
existence of the paths and their regularity, are dispensable in the
proof. For the longer extensions a useful alternative was to fix
the trial constant at $1/2$, use five coordinates against residues 10 to 14
and give residue 9 to the extra correction first, then release the
constant. The certificates suffice for reproduction without any
numerical continuation.

## A warning about pure multipliers

Suppose at an exact monomial in this family D *can* be made $X^{15}$
by a free correction in V. Then $H_9=H_8=H_7=H_6=0$ and
$L=X^5$, and in fact $R=X^5,\ H=X^{10}$. To see this, through the
first four deficits the output after j extensions agrees with
$H^4 D^{2+j}$. Indeed B agrees with $H^2$ there, P with BD, the
second square in the ninth gate starts at deficit 10, and all
subsequent readout and multiplier corrections miss these four
slots. D itself agrees with HL there. Since D is pure in those
slots, first $H^4$, then H, then L has zero entries for all
four deficits. Thus $L=X^5$, and its definition with Q forces
$a=0$ and $R=X^5$. The first two missing slots of H now give
$c+d=cd=0$, hence $c=d=0$. The next two give $b=u+v=0$
in the fourth product. Stripping its quadratic term gives $H=X^{10}$.

In particular this lies on the repeated-root discriminant of the
fourth product. The simple open-discriminant coordinate proof cannot
be reused there. At such a point the infinitesimal relation
$\delta H_8=2\delta a+t\delta H_9$ holds in the actual chart,
so a full derivative check must respect this restriction. This
observation alone does not exclude regularity of the whole circuit.
The nonsingular residue matrix at the 160 solution proves neither
purity nor the requisite multiplier derivative condition.

## Uniform extension with a pure multiplier

The obstruction just discussed does not require paying for the
whole low basis. In particular **for every $m\ge 15$** we get
$d_{\rm ex}(m)\ge15m-95$. Also for every $m\ge18$ we obtain
$d_{\rm ex}(m)\ge18m-164$. These bounds are for the exact degrees
displayed on the right. Their main use below is to enable changes
of step with a full residue space.

Use this elementary preparation lemma. Given $P_b=\mathbb R[X]_{\le b}$
and a monic H of degree $a$, $b<a\le 2b+1$, one extra product
gives $X^{a+b}$. In fact for *any* monic Z of that degree let
$L=[Z/H]_+$, and divide $Z-HL=AL+B$ by L. Then $\deg L=b$,
$\deg B<b$ and $\deg A\le a-1-b\le b$, so
$$
                              Z=(H+A)L+B .
$$
All divisions are by monic polynomials in the coefficient
preparation. For $Z=X^{a+b}$ the resulting register is identically
the pure power, including while H varies.

In the present prefix one additional product gives $X^3$. Together
with Q and R this gives all of $P_5$, since their only corrections
to $X^4,X^5$ are multiples of $X^3$. Using $a=10,b=5$ therefore
prepares $X^{15}$ at a total additional cost of two products.
Alternatively after $X^3$ use $X^4 X^5$ and square the result,
at a total of three products for $X^{18}$.

In the table below start with the indicated degree-r solution.
Take the nine register rows W, then all the intermediate extension
outputs $Y_{70},Y_{85},\ldots,Y_{r-15}$ (excluding $Y_r$),
then the indicated extras. The number h of rows is the last column.

| r | Extra registers | h |
|---:|---|---:|
|130|$D,X^3$|15|
|145|D|15|
|145|$D,X^3$|16|
|160|none|15|
|160|D|16|
|160|$D,X^3$|17|
|160|$D,X^3,X^9$|18|

Run `python -B stride15_residues.py` with the standard library.
The [script](stride15_residues.py) and [replay](stride15-residues-replay.txt)
verify that the residues modulo $X^h$ span all h coordinates.
They use the identical refined forward center and the entire
closed box proved above. For the square matrix of register coefficients
at $0,\ldots,h-1$ the integer check gives a fixed left inverse
candidate with row-norm defect less than $2^{-25}$. In particular
this holds at the actual regular zero, without requiring the
approximate center to be a zero.

To finish, let a regular polynomial output of degree r be $X^r$
at its center and let $\mathcal W$ denote h available residue
vectors of degrees below r. If $X^h$ is prepared identically,
successively multiply by it, adding a fresh arbitrary combination
of $\mathcal W$ each time. At zero new weights the successive
outputs are $X^{r+jh}$. The new lowest h derivative rows are
filled by the current correction, while all older derivatives
are shifted up by h. Block triangularity proves regularity by
induction. Apply monic scaling at each finite budget. The first
and last rows of the table give the two stated bounds. No
numerical continuation is needed after the seed check here.

All arguments on this page are classical with the indicated
integer and interval certificates. No end-to-end Lean check is claimed.
