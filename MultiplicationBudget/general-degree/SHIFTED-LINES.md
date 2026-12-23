# Seven special quartic lines and a three-coordinate limit at degree 32

This verifies the two input facts used in
[the arbitrary-translation theorem](SHIFTED-CORRECTION-32.md).
The first concerns ordinary polynomials and complete real lines.
The second concerns the auxiliary limiting algebra.
We use six nonscalar products throughout.

## 1. All cubic coefficients at seven algebraic shapes

For each of the seven real quartics $q$ in
[the coefficient calculation, §2](SHIFTED-COEFFICIENTS.md), every
$L\in\mathbb R$ and $e\in E=\langle1,X,X^2,X^4\rangle$,
$$
                          q^8+L X^3+e
$$
has a regular exact program of type B. Regularity means there is a
local analytic right inverse on an ordinary neighborhood of the
output. The proof uses the physical chart of
[PURE-CENTER-32](PURE-CENTER-32.md) with the right side of slot 3
allowed to vary. This is the fixed entry $x_5$, independent of
the 24 inverse variables. The prefix and all derivative formulas
are unchanged. In particular the output of the six actual products
has ordinary degree 32, and no higher coefficients are discarded.

After the positive dilation of
[§5 of the coefficient calculation](SHIFTED-COEFFICIENTS.md),
write the shape as $X^4+aX^2+bX+c$ again. Each of $a,b,c$
lies within $2^{-161}$ of a specified multiple of $2^{-160}$.
The [interval data](shifted-lines32.txt) have six initial integers
$f,s,z,i,h,d$ followed by the 25 integer seeds in units of
$2^{-49}$, with entry five zero. Here $f$ is the zero-based shape
index in [the algebraic boxes](shifted-seven32.txt).
The factor $S=s/16$ is fixed across that entire line. It scales
the shape coefficients by $S^2,S^3,S^4$ and the cubic coefficient
by $S^{29}$. Denote the latter scaled coefficient by $l$.
All real $l$ are covered by three modes.

* For $z=0$ use $l=t$, $-1\le t\le1$. Write $v=1$ and $w=t$.
* For $z=\pm1$ use $l=z/t^{29}$, $0<t\le1$. Write $v=t$
  and $w=z$. The interval test also includes $t=0$.

Under the additional dilation by $v>0$, the cubic entry is $w$.
Each record uses the interval $t\in[i,i+h]/2^{24}$ and a further
fixed positive scale $D=d/16$. The three shape coefficients in
the relation $U^4=Z+A U^2+B U+C$ and the prescribed cubic slot are
$$
      (A,B,C)=\big(-a(SvD)^2,-b(SvD)^3,-c(SvD)^4\big),
           \qquad  x_5=D^{29} w.                                  \tag{1}
$$
The sign convention follows by writing the quartic itself as
$Z=U^4-AU^2-BU-C$. Each preimage is used at fixed scale
when restoring the full coefficient derivative. No assertion at
a finite point depends on inverting the zero dilation.

[The two proofs](shifted_lines.py) separately enclose (1).
Put $t=(2i+h+h u)/2^{25}$ for $|u|\le1$. The fixed-point verifier
expands by the binomial theorem and charges the coefficient
uncertainty by $2^{-161}$ times the maximum possible scale power
on the interval. The arbitrary-precision verifier multiplies
ordinary rational polynomials, using the absolute sum of the
coefficients of each scale power for the uncertainty. Each retained
coefficient rounded down incurs a charge of one grid unit if the
division is inexact. The degrees in (1) are at most four.

The grids are $2^{-96}$ in C++ with arithmetic traps, and $2^{-128}$
for arbitrary-precision integers. Both check the
[strict box inequality](QFACE-CERTIFICATE.md) through Taylor
degree eight, including the upper bound on all discarded terms
and $hv\ne0$. The first implementation uses the
[univariate loader](qface_verify.hpp) with `POWER_LINE` and
`PURE_CENTER`. The second uses the underlying
[arbitrary-precision equations](pure_check.py) with the prescribed
polynomial right side. The 248 closed intervals tile the three
parameter segments exactly for each shape. The largest inclusion
ratios are bounded by $0.999588530$ and $0.997984321$, respectively.
See [the line transcript](shifted-lines32-replay.txt).

Compactness gives a further consequence. Around each of the seven
shapes there is an open set of shapes on which **every** cubic
coefficient works. Indeed the same compact intervals include
the two limiting tails at $t=0$, and a finite subcover of open
inverse neighborhoods suffices. The same argument allows all
ordinary coefficients except the leading two to change by a
uniformly small amount before the cubic coefficient is specified.
These perturbations have nonnegative powers of $v$ after dilation.
The amount need not be fixed for an entire unbounded family of
unnormalized shapes.

## 2. Three coefficients in the limiting table

In $\mathbb R[Z,U]/(U^4)$ the targets
$$
          Z^8+U^3(3Z^6+xZ^5+yZ^4+z),\qquad
                 \max(|x|,|y|,|z|)=1
$$
have regular inverses in the B equations with all 24 active rows
and $1+10hv\ne0$. Use
[the limiting chart](NIL-GRADES-CHECK.md), with target coordinates
$(23,19,3)$. A [data row](cubic-three32.txt) starts with the
signed fixed slot number, the lower endpoints of the other two
coordinates in the indicated order, and the common width. These
three grid values use units of $2^{-18}$. The remaining 25
integers encode the center in units of $2^{-48}$, with index five
unused. The [checker](cubic_three.py) verifies the exact dyadic
partition on all six faces and both strict inclusion proofs from
NIL-GRADES-CHECK. The 1,182 closed squares have maximum inclusion
ratio at most $0.999633040$ with 96 fractional bits and
$0.99981267$ with arbitrary precision. See
[the square transcript](cubic-three32-replay.txt).

In particular every nonzero triple of arbitrary size is covered in
this *limiting* system. Use
$N=\max(|x|,|y|^{1/2},|z|^{1/6})>0$, rescale $Z=N Z'$,
$U=N^{2/3} U'$ and divide by $N^8$. The three entries become
$x/N,y/N^2,z/N^6$, and the leading cubic entry stays three.
The diagonal parameter and row multipliers are all nonzero by
[the scaling identities](SHIFT-BINOMIAL.md).

## Replay

Run with Python 3.12, python-flint and Clang supporting signed
256-bit integers. Use assertions in both checks.

~~~text
python -B shifted_coefficients.py
python -B shifted_lines.py 32 --jobs 2
python -B cubic_three.py 32 --jobs 2
~~~
