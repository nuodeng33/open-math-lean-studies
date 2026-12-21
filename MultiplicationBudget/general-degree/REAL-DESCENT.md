# Real descent for finite families of circuit flags

For the [MF-25 model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md), this note separates the real structure of intermediate spaces from the existence of actual real products generating them. See [weighted lifts](WEIGHTED-LIFTS.md) for the precise algebraic and real boundaries and [the real descent formalization](../../MatrixFormal/MatrixCertificates/MultiplicationRealFactorDescent.lean) for the earlier special cases. The new assertions here have classical proofs.

All statements below concern real polynomials in one variable. The target has
degree exactly $r$ and a program starts with $1,X$, allowing linear combinations
for free. A convenient meaning of **general real target** is every target
outside the zero set of one nonzero polynomial in the coefficients, with the
leading coefficient nonzero. Exact representation for every general real
target implies same-degree Euclidean density. Representation on one nonempty
Euclidean open set gives algebraic dominance but by itself does not imply
this density.

## 1. Data over independent coefficients

Let $K=\mathbb Q(y_0,\ldots,y_r)$, $Y=\sum_{i=0}^r y_iX^i$.
One can instead use monic targets, restoring the leading coefficient by
a final scaling. Extra parameters $\mathbf z$ are allowed, with
$K'=K(\mathbf z)$. In applications these can be coordinates of an auxiliary
projection on positive-dimensional fibers.

Take a finite separable $K'$-algebra $B$ of dimension $d>0$, possibly
a product of fields. Suppose it carries the following data, given by rational
formulas over $B$.

* Spaces $V_0=\langle1,X\rangle\subset V_1\subset\cdots\subset V_m$,
  with $Y\in V_m$. Spaces over a product are interpreted componentwise.
* Each gate either adds an ordinary product of two members of the preceding
  space or adds the line of
  $F_i^2-k_iG_i^2$ modulo that space, with $F_i,G_i$ in it and
  $k_i\in B^\times$. There are $b$ marked gates of the latter kind.
  It suffices that the stated computations produce spaces **containing**
  the required registers. Fixed extra readouts, nonzero factors and
  changes of basis do not alter the argument.
* All formulas and guard conditions, including the needed ranks, hold at
  the generic point on every component being used.

Such data arise from an unordered pair of lines when the lines are distinct
and their unordered set is defined over the flag field. Normalize each line
by a common linear functional nonzero on both, over that field. The half-sum
$F$ is defined there. A nonzero coordinate of the half-difference $D$ gives
$G=D/D_j$ and $k=D_j^2$. Both descend, since the exchange sends $D$ to
$-D$. The product is $F^2-kG^2$. Changing the chosen coordinate alters k by
a square. Previously solved real factor descents can simply be omitted from
the marked list. If a finite family retains ordered inputs throughout, use
$b=0$.

All these statements specialize simultaneously off a proper algebraic
exceptional set in $(y,\mathbf z)$. For example choose a basis of $B$, clear
all denominators in its multiplication table and the identities of the
formulas, and invert the nonzero determinant of the trace pairing. Invert
also the norms of all required units, including the $k_i$. Ranks can be
checked by minors separately on the field factors. At the remaining real
points the specialized algebra is a product of copies of $\mathbb R$ and
$\mathbb C$, of total real dimension d. This follows from nondegeneracy of
the trace pairing, which rules out nilpotents, and real closedness.
After excluding a further proper algebraic set in y the exceptional
polynomial does not vanish identically in the extra parameters. Thus,
for each such y, its complement in $\mathbf z$ meets every nonempty open
set. Statements using a strict inequality stable under small changes of
$\mathbf z$ may avoid all exceptional parameters this way.

## 2. Three tests

At a good real specialization let $N_+$ count the real algebra factors
on which all the $k_i$ are positive. Each such factor gives a genuine real
program with at most $m$ products. Indeed each marked step uses
$(F_i-\sqrt{k_i}G_i)(F_i+\sqrt{k_i}G_i)$. This is a count of successful
descents of the displayed family. Other programs or different product
representations of the same flag can also work.

**Odd degree without marked exchanges.** If $b=0$ and d is odd, the number
of real factors is odd, hence positive at every good specialization.
In particular an odd-degree closed point on the generic fiber of an ordered
circuit map suffices. A rational multisection of odd total degree suffices
as well.

**One marked exchange.** Let $k=k_1$. For any d,
$$
                   (-1)^d\operatorname{Norm}_{B/K'} k<0              \tag{1}
$$
at a good real specialization implies $N_+>0$. More precisely the sign
of the left hand side is $(-1)^{N_+}$. Each complex factor contributes
a positive absolute square to the norm and two to d. The remaining factors
give the formula by multiplication of signs. In particular if the norm,
as a rational function of one adjustable real parameter, has odd order
at zero or infinity over the field of the other parameters, we obtain
same-budget density. After avoiding the zeros of the nonzero leading
coefficients, the two sides of that parameter value have opposite signs.
For a fixed target one can then choose a good parameter satisfying (1).
The same argument works if the norm has an odd-order zero or pole along
a known real smooth transverse parameter section for every general target.

**Arbitrarily many marked exchanges.** For $I\subseteq\{1,\ldots,b\}$ let
$k_I=\prod_{i\in I} k_i$, including $k_\varnothing=1$. Form the symmetric
trace pairing on the d-dimensional algebra
$$
                 Q_I(u,v)=\operatorname{Tr}_{B/K'}(k_Iuv).
$$
By the [Hermite trace principle](https://web.stanford.edu/~mluciano/m2book.pdf#page=122), at each good real specialization its signature is the sum of the signs of
$k_I$ over the real factors. Indeed the real matrix at one complex factor
with $k_I=a+ib$ has entries $2a,-2b,-2b,-2a$ in row order and has
one positive and one negative eigenvalue. It follows that
$$
   2^b N_+ = \sum_{I\subseteq\{1,\ldots,b\}}
                      \operatorname{sig} Q_I .                       \tag{2}
$$
The contribution at a real factor is the product
$\prod_i(1+\operatorname{sgn} k_i)$. Inserting
$\prod_{i\in I}\epsilon_i$ in the sum instead counts the factors with
any prescribed sign vector $\epsilon$. This remains valid when the
square classes are dependent. Equivalently, the right side of (2) is
the signature of the ordinary trace form of
$B[t_1,\ldots,t_b]/(t_i^2-k_i:1\le i\le b)$, by using monomials with
individual exponents zero or one.

For each general y it suffices that at least one listed family admit a
good parameter with positive sum in (2). For example a nonzero sum
modulo $2^{b+1}$ ensures an odd number of successful real descents.
This is a sufficient certificate on the full problem. A failed test is
conclusive for noncoverage only when the listed representations and their
signs exhaust the possible real programs at the target. Even under
exhaustion, a missed exceptional target need not witness a failure
of density.

## 3. A uniform finite cost for real descent

If d is odd, a real factor always exists. If at most c marked quantities
are negative at some real factor at each general target, the corresponding
flag can be computed with at most $m+c$ real products. A negative marked
quantity requires at most two products, $F_i^2$ and $G_i^2$, followed by
a linear combination. The previous spaces themselves were defined on
the real factor, so this replacement works in order through the whole
flag. In particular $d_{\mathbb R}(m+b)\ge r$ under the hypotheses with
d odd. The full sign distribution from (2) permits sharper c, including
zero, even for some even-degree families.

One can sometimes avoid the extra product altogether. At a negative
marked gate the binary quadratic form on $\langle F_i,G_i\rangle$ is
positive definite when the two directions are independent. If the
multiplication map on its symmetric square modulo the earlier available
space has a nonzero kernel, take a nonzero real kernel form $C$.
After a real linear change making the positive form the identity, $C$ is
a nonzero symmetric matrix. Subtract a scalar multiple of $C$ making
one eigenvalue of the resulting form zero. Its rank is then at most one,
so it costs at most one square and a linear combination to realize the
required class. Dependent directions cost at most one square directly.
Extra squares already retained at previous gates may be included in the
available space for this test. The same reasoning applies to a negative
definite form after an overall sign change.

## 4. Why the unordered degree needs a sign test

Here is a sparse family using only genuine polynomial products. For $k\ge3$
make $X^2,\ldots,X^{2k-3}$ and use as the final product
$$
                  (X^k+aX^{k-1})(X^k+bX^{k-1}).
$$
Allow an arbitrary final linear readout. For monic targets of degree $2k$
the two highest remaining coefficients are $u=a+b$ and $v=ab$.
All lower coefficients are free. The generic unordered orbit has degree
one, with quadratic class $u^2/4-v$. The actual closed real image on the
monic slice is exactly $u^2-4v\ge0$. At every target with negative
discriminant a real unordered pair of lines in the algebraic quotient
represents two conjugate nonreal factors.

This example concerns that particular wiring family. It proves that
odd degree **after** quotienting cannot be the only hypothesis of a
general descent test. It does not exclude other same-budget programs
for these targets. Nor does the existence of a dominant complex family
by itself provide an odd-degree multisection in its ordered data.
