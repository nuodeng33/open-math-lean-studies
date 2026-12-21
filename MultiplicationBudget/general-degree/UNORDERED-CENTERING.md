# The equal split survives cancellation of the signed degree

In [CYCLIC-PACKETS](CYCLIC-PACKETS.md) the signed degree for two
equal even degrees is zero. Exchanging two centered monic factors
of degree $a$ interchanges two blocks of $a-1$ coefficients and
reverses orientation. The following result counts unordered **real**
factors. It does not accept a conjugate pair of nonreal polynomials.

**Theorem.** Let $n=2a$, with $a\ge4$ even. Take $j<a$ positive
and odd, $\gcd(n,j)=1$, and assume the real packet condition in
[§1 of CYCLIC-PACKETS](CYCLIC-PACKETS.md). The mod-two degree of
the centered real product map with row $j$ removed, on **unordered**
pairs, is
$$
 \begin{cases}
    \dfrac12\binom{a/2}{a/4}\pmod 2,&4\mid a,\\
    0,&4\nmid a .
 \end{cases}                                                       \tag{1}
$$
It equals one exactly for $a$ a power of two. In this case every
centered monic degree-$n$ polynomial is a product of two centered
monic real factors of degree $a$ after changing just row $j$.
This existence conclusion persists with arbitrary symmetric
continuous corrections of smaller weight, as defined below.

In particular at degree 32 both $j=1$ and $j=3$ work for the
16 plus 16 split. The packet primes are 31 and 29 and the number
in (1) before reduction is 35. At 56 with $a=28,j=3$ it is
1716, so this argument does not force existence there.
[Independent counts](packet_crosscheck.py), [replay](packet-replay.txt).

## 1. The quotient degree

Use two real monic centered polynomials $P,Q$ of degree $a$.
Send them to
$$
             \pi(P,Q)=\big([PQ]_i\big)_{n-2\ge i\ge0,\ i\ne j}.
$$
This is a square map of dimension $N=2a-2$ before the finite
quotient. It is proper by the scaling proof of CYCLIC-PACKETS.
The unordered domain away from $P=Q$ is a smooth real manifold.
The excluded diagonal has dimension $a-1$. Its image is closed
by properness and has codimension at least two. The complement
is path connected. For instance two points outside this closed
semialgebraic set can be joined via a generic third point by
two line segments avoiding it, by the dimension bound. Over this
complement the quotient map is proper. Its mod-two degree is the
parity of the number of preimages of any regular value there,
or the sum of local mod-two degrees at an isolated finite fiber.
Nonzero degree implies surjectivity off the diagonal image and
then everywhere by properness.

Allow continuous corrections, invariant under $P,Q$ exchange, to
the displayed product rows. At input radius $L$ of CYCLIC-PACKETS
assume each correction is $o(L^{n-i})$ at row $i$. The straight-line
homotopy is uniformly proper by the same proof. To see why an
image of the diagonal under an arbitrary continuous function
causes no problem, fix a desired target and a closed ball around it.
Use a sufficiently large closed input ball, invariant under exchange,
so no boundary point maps into that target ball throughout the
homotopy. Uniformly approximate the corrections on this input
ball by polynomials and average over exchange. The boundary
exclusion persists. For each approximant the entire swept image of
the diagonal has dimension at most $a<N$. Choose a target as close
as desired to the requested one outside this image and the original
diagonal image. On the quotient complement of the diagonal the
solution set of that homotopy is compact in the interior, so its
mod-two degree is unchanged. When (1) is one this gives a solution
for the approximant. Pass to a subsequence on the compact input
ball as the approximations and target perturbations tend to zero.

## 2. Reflection along one real line

For the unperturbed degree use the target given by the retained
rows of $X^n+1$. Follow all real monic factorizations
$$
                         PQ=X^n+1-tX^j,\qquad t\in\mathbb R,
                                                                    \tag{2}
$$
temporarily allowing noncentered $P,Q$. There are at most two
real roots counting multiplicity. For $t>0$ they can only be
positive, and the polynomial has only one critical point on the
positive axis. Reflect for $t<0$. A multiple root $z$ satisfies
$z^n=j/(n-j)$ and $z^{n-j}=jt/n$. Coprimality gives uniqueness
at that $t$, so it is real by conjugation, and direct differentiation
gives multiplicity two.

Both real roots, when present, must lie in the same even-degree
factor. Hence in every real factorization $P,Q$ are coprime,
including at the double root. There is no diagonal point.
The differential of ordinary multiplication is invertible there:
$Q\,\delta P+P\,\delta Q=0$ forces $P\mid\delta P$ and
$Q\mid\delta Q$, hence both variations vanish. Thus (2) gives
analytic real branches over the entire real line. Indeed all
factors are bounded on compact parameter intervals by the root
bound, so the local diffeomorphism to that line is proper and is
a covering. Label its ordered sheets by the choices at $t=0$.
Each label is a selection $I$ of $a/2$ of the $a$ conjugate pairs
of roots of $X^n+1$. Exchange replaces $I$ by its complement.

For one ordering let $c_I(t)=[P]_{a-1}$ on the sheet. The sum
of the two next coefficients is zero, so centering is the single
condition $c_I=0$, and $c_{I^c}=-c_I$. The packet condition
gives definite nonzero signs near both ends of the line. Thus
the analytic functions have only finitely many zeros. The local
mod-two contribution on an unordered sheet is one precisely at a
sign change, even for a multiple zero. Indeed use all product
coefficients as local coordinates by the coprimality just proved.
In these coordinates impose the retained rows, the vanishing of
$[PQ]_{n-1}$ and the condition $[P]_{a-1}=0$. The last two
conditions on source coefficients are independent linear equations
equivalent to centering both operands, so this computes the local
degree on the centered slice. Eliminating the product coordinates
leaves exactly the scalar equation in $t$. The quotient is locally
a choice of one ordering. It follows that a sheet contributes the
parity of the difference of its two end signs.

The involution $X\mapsto-X$ acts on the labels by a permutation
$\rho$ with $a/2$ transpositions and no fixed conjugate pair:
there are no imaginary-axis roots of $X^{2a}+1$ for even $a$.
Uniqueness of continuation and odd $j$ give
$$
                      c_{\rho I}(-t)=-c_I(t).
$$
Two distinct unordered sheets paired by $\rho$ have equal
contributions and cancel. If $\rho I=I^c$, the function $c_I$
is even and contributes zero. If $\rho I=I$ it is odd and
contributes one. The latter labels are unions of whole transpositions.
Their count divided by two for complements gives (1).
Finally the two-adic valuation of $\binom{2b}{b}$ is the number
of ones in the binary expansion of $b$, by counting factors of
two in the factorials. This proves the power-of-two criterion.

## 3. Consequence at the three budgets

Combining (1) with the nonzero signed degrees, changing only the
linear term suffices for a centered real split in each row:

| Degree | Factor degrees | Relevant case |
| ---: | ---: | --- |
| 32 | 16 and 16 | six A |
| 32 | 12 and 20 | six B |
| 32 | 8 and 24 | six C |
| 44 | 20 and 24 | seven |
| 56 | 24 and 32 | selected eight-product histories |

These statements are global. The linear term may be different
in each row. It is a free final readout in the original problem.
The rows impose no other common-space constraint. For example,
at six A the difference of the two degree-16 factors must also
lie in the old space with maximum degree 12. Centering alone
does not even force equality of their degree-14 entries.
At seven both factors must lie on a realizable two-product
plane. Consequently these results do not settle either real
contact inequality.
