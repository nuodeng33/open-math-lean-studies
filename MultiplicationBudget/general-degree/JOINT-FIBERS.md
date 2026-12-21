# One seven-product space and three real divisions

At degree 44 use the seven-product chart and at degree 56 use
its extension (4) in [the cubic-line note](CUBIC-LINE.md). Use
[the notation for division](COMMON-FIBER.md). All statements concern
real programs. Coefficient ranks below are on the monic centered
slices, with dimensions $31,43,55$.

## Statement

Prescribe an **arbitrary** real target $U$ of degree $n=44$ or $56$,
and allow its coefficient of $X^3$ to vary. Each sufficiently large
positive or negative value gives a regular program at the upper budget
with the following simultaneous properties.

* If $n=44$, let $Y_0$ be the polynomial on the cubic tail.
  If $n=56$, let $D$ be the monic degree-12 last factor, including
  the final shift by a scalar, and put $Y_0=\pi_D U$.
  This is unchanged by the cubic shift. In both cases $Y_0$ has
  a regular true seven-product program using the first seven
  products of the upper program.
* That **same** space $K$ through product seven contains another
  regular degree-44 readout $Y_*$. The first six products of its
  regular seven-product program can be kept. The changes to the
  last two operands are constants, so they give the same space.
  The difference $Y_*-Y_0$ has degree 24.
* One and the same $Y_*$ has three further real programs. Each is
  a six-product computation in the corresponding A, B or C chart
  followed by multiplication by a twelve $D_i$ already available
  after its first four products, and an old readout.
  The $D_i$ are pairwise distinct. Both
  $$
   Q_{i*}=\pi_{D_i}Y_*,\qquad Q_{i0}=\pi_{D_i}Y_0
  $$
  have regular six-product inverses of type $i$. The first uses
  the four-product space supplying $D_i$. The second uses a
  different third space in the certified choices.
* At 44 the three $Q_{i0}$ are the quotients of the **unmodified**
  $U$. At 56 they are the quotients of $U$ by $D D_i$. In the
  normalized monic variable $Q_{i*}-Q_{i0}$ has degree 12 and
  the **same** nonzero leading coefficient for all three letters.

The extension sheets at $Y_*$ meet transversely even along the
three coordinates $5,6,7$. The intersections in $K$ itself admit
a local one-parameter variation modulo the four low free readouts.
[The implicit derivative calculation](JOINT-ARB.md) shows that
if the base seven-product output and that parameter vary, a
single quotient has rank 31. Any one pair of quotients has rank
39, also the joint rank of all six. This rank is on the indicated
moving family, not on a single cubic line.

In [the other construction](COMMON-FIBER.md) the adjustment to
a common degree-44 completion has degree at most 11 and the
three degree-32 quotients do not change at all. Here we keep
a specified seven-product space instead and record the change in
the quotients. The two results impose different conditions.

## 1. The cubic centers

First work at the two polynomials $X^n+X^3$. Use
$V=\langle T,H,X^4,X^2,X,1\rangle$ with $T=HL$,
$W=V+\langle A,B\rangle$ and
$$
           Y_0=FG+w,\qquad F=A+bB+u,\qquad G=B+v,
           \qquad u,v,w\in V,\qquad K=W+\langle FG\rangle .
$$
The polar letters $A,B$ here have degrees 24 and 20. They are
independent of the letters for six-product endings. The squared
spacing is strictly positive. At eight products the effective
upper output, using (4) of CUBIC-LINE, is
$$
 N=(Z+P)(T+J)+cZ+w_0
   =(Z+P)D+w_0-cP,\qquad D=T+J+c,\qquad P,w_0\in W .
$$
Here $Z$ is the seventh product. By the quotient lemma of
COMMON-FIBER §2,
$Y_0=Z+P+\pi_D(w_0-cP)$ is available with the last correction
in $V$. The use of $w_0-cP$ accounts for all high columns of
the outer readout. Absorb the two columns of $P$ on $A,B$ by
constants in $F,G$ and correct the rest by $V$.
The resulting coefficient differential of the seven-product map
is invertible by the checks below.

## 2. A common system of 129 equations

For each $i=A,B,C$ let $U_i=D_i Z_i+w_i$ be the full
42-parameter extension (2) of COMMON-FIBER. Use independent
parameters in the three families. Set
$$
          Y_*=Y_0+\alpha A+\beta B+c_1T+c_2H .
$$
Hold $\alpha\ne0$ fixed at the indicated dyadic coordinate and
solve $U_i=Y_*$ for all $i$ simultaneously. There are $3\cdot43$
equations in $3\cdot42+3$ variables. At each of the two starting
points the arithmetic verifies a real root with invertible
derivative. In particular the three extensions are immersions
there. The normal covectors to their three local images are
independent on $B,T,H$. The same holds on $X^5,X^6,X^7$ by a
separate matrix check.

To obtain a regular seven-product inverse of $Y_*$ with the same
space, replace $G$ by $G+\alpha$ and $F$ by
$F+\beta-b\alpha$, subtracting the unintended old terms and
adding $c_1T+c_2H$. In particular $K$ is unchanged and the
degree-24 coefficient of the difference is exactly $\alpha$.
This proves the quotient-difference identity by monic division.
For each extension $i$ correct the readout of $Z_i$ by
$\pi_{D_i}w_i$ to evaluate $Q_{i*}$. This correction belongs to
its own four-product space. For $Q_{i0}$ independently solve the
31 equations of type $i$. The two checked octics in each pair
differ at degree six, which survives the free earlier readout.
There is no assumption that $D_i$ is present in the second
inverse.

All input changes in the construction are polynomial or analytic
with the stated strict guards. The implicit function theorem gives
simultaneous real choices on an ordinary neighborhood of each
starting polynomial. It permits variation of $\alpha$ as well.
In the centered monic variables a change of sign of the cubic is
obtained by reflecting $X$. Dividing by $s^n$ after input dilation
by $s$ of magnitude equal to the $(n-3)$rd root of the absolute
cubic coefficient brings any fixed other coefficients to one of
these neighborhoods for all sufficiently large cubic magnitudes.
Equivalently a signed root uses just the positive center. For
a noncentered target translate after leading normalization. The
translation does not depend on the varying cubic, which changes
the centered coefficient with nonzero slope and also affects
degrees at most two. Those changes divided by the corresponding
powers of $s$ tend to zero. Undo the free operations. Polynomial
quotients transform by the same input substitution and the
appropriate leading scalars, since remainder degrees are preserved.
This proves the assertion for the two full tails.

## 3. Exact verification

[Integer script](joint_fibers.py) · [seeds](joint_fibers.json) ·
[replay](joint-fibers-replay.txt) · [independent reverse check](joint_arb.py) ·
[reverse replay](joint-arb-replay.txt). Run with assertions enabled.
Only the independent check uses python-flint.

For the integer check the source boxes and maximum-norm upper bounds
from the three stages are as follows. Each preconditioner is fixed,
each defect bounds the whole box, and data from earlier stages
remain enclosed.

| Stage | Radius | Center correction below | Derivative defect below |
|---|---:|---:|---:|
| Base $X^n+X^3$ | $2^{-174}$ | $2^{-184}$ | $1/8$ |
| Three extensions | $2^{-112}$ | $2^{-121}$ | $1/32$ |
| Independent $Q_{i0}$ | $2^{-66}$ | $2^{-71}$ | $1/16$ |

In each row the fixed Newton map contracts into the box. The
additional derivative checks bound the row norm of the defect by
$2^{-24}$. The seed lists use units of $2^{-46}$ apart from the
existing cubic seeds. The independent check verifies the same
existence and regularity results by reverse differentiation and
ball arithmetic. See [the paired rank calculation](JOINT-ARB.md)
for details. These are classical proofs with rigorous interval
computations.

The estimates supply no global inverse outside their stated
regions. Whatever the answer to [local convexity](TYPICAL-COST.md),
a possible gap on a bounded part of a cubic line is consistent
with all the lower quotients and real program coincidences just proved.
