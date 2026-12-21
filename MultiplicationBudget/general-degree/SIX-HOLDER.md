# Six raw gates near the degree-32 monomial

A raw program has six ordered products. Gate i has two rows of real
coefficients on $1,X,Z_1,\ldots,Z_{i-1}$, with $Z_i$ the product
of the resulting two polynomials. The last row reads out a linear
combination of $1,X,Z_1,\ldots,Z_6$. Use Euclidean coefficient
norms on the flat list of rows and on targets. A section must output
the target exactly, with every higher coefficient zero.

Write $T_sP=s^{32}P(X/s)$, $s>0$. Initially use monic targets,
with 32 free coefficients $Y_0,\ldots,Y_{31}$. Then the following hold.

1. No continuous raw section exists on a neighborhood of $X^{32}$.
2. Let U be any nonempty open set of targets. If a domain contains
   $T_sP$ for every $P\in U$ and every $0<s<\epsilon(P)$, with
   $\epsilon(P)>0$, it admits no raw section satisfying a pairwise
   Hölder bound of exponent $\alpha>2/29$ near $X^{32}$. The
   monomial need not be in the domain.
3. For some such U, there is a $2/29$-Hölder section on the union
   of those rays and the monomial. It is real analytic away from the
   monomial. Both signs of the centered coefficient of degree 30
   admit such examples.

A pairwise bound uses one constant for every pair in the domain near
the monomial. A one-point estimate from the monomial is a different
condition. The claims concern selection of programs and leave open
the density of attainable targets. The proofs below are self-contained.
The square-chart argument in Section 4 illustrates the general rule
in [the general theorem](HOLDER-LAW.md). See [the sphere obstruction](CONTINUOUS-SELECTION.md) for the stronger
approximation obstruction even on a sphere.

## 1. The actual raw histories

Outside one proper algebraic set of monic targets, **every** raw
program has exactly one of the following histories of operand degrees,
up to ordering the two rows at each gate.

| Chart | Gates 1 through 3 | Gate 4 | Gate 5 | Gate 6 |
|---|---|---|---|---|
| A | $1,1$, $2,2$, $4,4$ | $8,4$ | $12,4$ | $16,16$ |
| B | same | $8,4$ | $12,8$ | $20,12$ |
| C | same | $8,4$ | $12,12$ | $24,8$ |

Here are the dimension checks, including why a reordering creates no
extra generic histories. They expand the reductions of
[the degree-32 classification](../degree32/classification.md). Along a strictly increasing history all
earlier degrees are distinct. Use monic generators and replace each input of degree
$d_i$, in the sorted basis with $d_0=0$, by its monic version
minus its constant. The change of the product is an invertible
rescaling plus an element of the old span. For a pair $a=d_i,b=d_j$
the new direction uses at most $i+j-2$ parameters. Its change from
the product of the two basis heads has degree at most
$$
 M=\max\big(\{a+d_h:0<h<j\}\cup\{b+d_h:0<h<i\}\big)
$$
with empty maximum $-1$. Reduction by old pivots gives the alternate
bound $\#([0,M]\cap\mathbb Z\setminus\{d_h\})$. Use the smaller bound,
then add seven parameters for a monic readout. Two refinements suffice.

* With degrees $0,1,2,4,6$, a $6,6$ gate adds at most five.
  Only the product of the heads of degrees 6 and 4 can occur above
  degree 8 in the change, and only $3,5,7,8$ are free below it.
* Through $2,4,8$ the basis can be reduced to $1,X,X^2,Q,R$, where
  $$
  Q=X^4+tX^3,\qquad R=X^8+2tX^7+aX^6+bX^5+cX^3.
  $$
  If the result has ordinary polynomial degree at most four in those
  five symbols, modulo degree 22 it is $R^4+R^3L$ with
  $L\in\langle 1,X,X^2,Q\rangle$. Indeed $R^2Q^2$ reduces to
  $R^3$ there. This gives at most $4+4+23=31$ parameters.
  An upper bound on symbolic degree starts at one for all five
  symbols and adds the two maxima on the accessible prefixes at
  each new product.

The routine `strict_paths` in [six_holder.py](six_holder.py) enumerates all 20 strictly
growing histories ending at 32 by adjoining all sums of two previous
positive degrees larger than the current maximum and at most 32.
Only the three rows reach 32 free parameters. A strict last maximum
above 32 forces the readout to omit that product, leaving five gates.

At least five increases are necessary. With just five they are
doublings through $2,4,8,16,32$. A redundant extra step leaves at
most $0+1+3+6+8+6=24$ free monic parameters. Otherwise the unique
nongrowing product has two positive input degrees strictly below
its own degree d. All earlier positive pivots are distinct powers
of two, so both inputs use only earlier degrees below d. Move the
extra product across higher degrees. If d is new, the resulting
strict history still contains all five doubling pairs, including
$8,8$. None of the three rows does. In particular this operation
cannot turn a nongrowing raw history into a surviving case.

If d duplicates a doubling, its pair must also be $d/2,d/2$.
For $d=2$ the duplicate adds nothing. For $d=4$ independence
gives the whole span through four, and the remaining doublings and
readout cost at most $3+8+10+7=28$. For $d=8$, modulo the
earlier span the two monic octics differ only at $3,5,6$.
Normalize the difference by its highest surviving slot (two free
parameters), then remove that slot from the first octic (two more).
Including Q gives at most $1+2+2+8+10+7=30$. For $d=16,32$ the
symbolic degree bound four above applies. These arguments allow the
difference to vanish, in which case a step is redundant. Every
dimension exclusion uses finitely many polynomial parameterizations
over $\mathbb Q$, or rational ones on nonzero pivot loci, so their
images lie in a proper algebraic set over $\mathbb Q$.

Each listed **ordered** history is relatively open and closed in the
raw programs giving a monic degree-32 result. In a limit, degrees of
all inputs and products can only drop. The last product must retain
degree 32 since every other register has smaller degree. Both its
inputs therefore retain their degrees, and one of these needs the
immediately preceding product at its original degree. Induct backwards.
For openness, a small perturbation keeps every specified leading slot
nonzero, each coefficient using the immediately preceding product at
its top degree nonzero, and the final readout coefficient nonzero.
Inductively the preceding product stays uniquely highest and at least
one input takes that new highest degree. The other input cannot lose
degree. The excess in the successive maximum degrees is thus
nonnegative and nondecreasing, hence zero by the output degree.
All the operand degrees are preserved.

## 2. Square maps and normalization

Use $1,X,X^2,Q,R$ as above. Starting at gate four, use each
new product directly as the next basis vector. Each input of degree d
is its basis head plus arbitrary coefficients on all earlier
positive degrees below d. Use the displayed order, keeping both raw
row labels when degrees agree. Read out the final product plus
arbitrary coefficients on every earlier basis vector including 1.
This defines a polynomial map F to the monic coefficients for each
row of the table. There are $4+5+16+7=32$ parameters. Normalization
from a raw program on the history is locally Lipschitz, since the
basis reductions, divisions by leading coefficients, subtractions
of constants and triangular readout changes use rational expressions
regular at that program. In particular the quartic and octic are
reduced at all previous pivot slots, giving exactly the displayed
forms, because the third gate multiplies two normalized quartics
with the same cubic coefficient.

Conversely there is a polynomial realization in raw rows. Use gates
$X^2$, $X^2(X^2+tX)$, and
$$
 Z_3=(Q+uX^2+vX)(Q+wX^2+zX).
$$
Take
$$
 u+w=a-t^2,\quad u-w=1,\quad
 K=b-t(u+w),\quad
 v=uK-t(tK+uw)-c,\quad z=K-v.
$$
Then $R=Z_3-(tK+uw)Q-vzX^2$. Substitute this expression in every
later row. This realization is regular even at the zero parameters.

An input coefficient on basis degree h in a degree d input has
weight $d-h$, and readout coefficients have weights $32-h$.
The first four parameters have weights $1,2,3,5$. Only t has
weight one. Write $D_s$ for scaling each parameter by s to its
weight. Then
$$
 F(D_s\theta)=T_sF(\theta),\qquad Y_{31}=8t.
$$
The last identity follows by adding the next-to-leading coefficients
at each product. From gate four onwards every input degree exceeds
the next available lower degree by at least two.

## 3. Nonexistence of a continuous section on a ball

Restrict a proposed section to a connected open ball about the
monomial. At some target its program has one of the ordered histories
by Section 1. Relative openness and closedness give that same
history throughout the ball. Normalization gives a continuous section
g of F. It is injective, so invariance of domain gives an open image,
on which F is injective. At $\theta=g(X^{32})$ the entire orbit
$D_s\theta$ maps to the monomial. Local injectivity and positivity
of the weights force $\theta=0$.

There is also a nonconstant real fiber curve through zero. At gate
four use $H=(X^8+\lambda X^4)X^4$. Wherever a later factor needs
$X^{12}$, use $H-\lambda R$, including in both inputs when
needed. All other inputs are pure powers. With zero lower readout
the result is $X^{32}$ for every $\lambda$, contradicting
injectivity in the open image.

## 4. A two-point obstruction on every open sector

Order the first coordinates by $t,a,b,c$, then by gate and input
as displayed, and within each row by increasing lower degree.
Use $Y_0,\ldots,Y_{31}$ for Jacobian rows. The independent script
[six_holder.py](six_holder.py) ([replay](six-holder-replay.txt)) starts at $z=1$, repeats $z\gets(73z+37)\bmod1009$
and takes $z\bmod17-8$ as the next source coordinate 32 times.
Set the three readout coordinates 25 through 27 (zero-based) to
$(0,0,46)$ in A, $(0,0,20)$ in B, or $(0,0,40)$ in C. The third
entry cancels the full degree-two coefficient of all the other
terms. Already $t=0$.
With J the Jacobian and $J'$ obtained by replacing row 3 by the
coordinate row of a, integer dual-number arithmetic with determinants reduced modulo 1009 gives

| Chart | $\det J$ | $\det J'$ | $(J^{-1})_{a,3}$ | $Y_{30}$ |
|---|---:|---:|---:|---:|
| A | 892 | 183 | 490 | 2 |
| B | 766 | 6 | 137 | $-5$ |
| C | 462 | 334 | 372 | $-5$ |

In particular the 32 outputs are algebraically independent over
$\mathbb Q$, and so are a and the 31 outputs other than $Y_3$.
For precision, each assertion follows from a nonzero integer
determinant giving an open real image. Thus each source coordinate
is algebraic over the field of the first list, and $Y_3$ is
algebraic over the field of the second. Clear denominators to get
polynomial identities whose leading coefficients are nonzero
polynomials in the corresponding list.

Choose $P,P'\in U$ differing only at degree 3, with all 33 jointly
specified coefficients algebraically independent over $\mathbb Q$.
This is possible in an open box. A Hölder section as in claim 2
has a unique continuous limit at the monomial, by completeness and
the pairwise estimate. Its limit program outputs the monomial.
By Section 1 along a subsequence on the first ray the programs
have one fixed ordered history, since the proper exceptional
polynomial is nonzero at $s=1$ and hence for all sufficiently
small positive s. Closedness gives the same history at the limit
and openness gives it on both rays for small s.

Normalize each program and undo $D_s$. The resulting parameters
map to P and $P'$, respectively, so each list takes only finitely
many values by the first algebraicity assertion. No value of a is
shared between the two lists. Indeed at any such preimage all 32
parameters are algebraically independent, since their polynomial
outputs already have transcendence degree 32. The second leading
coefficient above therefore remains nonzero when evaluated there.
If a were shared, both coefficients of degree 3 would be algebraic
over the 31 common coefficients and a, contradicting transcendence
degree 33. Consequently the two original normalized a coordinates
differ by at least $c_0s^2$ for some $c_0>0$. But the targets
differ by $s^{29}|Y_3(P)-Y_3(P')|$. Local Lipschitz normalization
bounds the parameter difference by $O(s^{29\alpha})$, impossible
when $\alpha>2/29$.

## 5. Sharp sectors

Use the slice
$$
 \mathcal S_\sigma=\{P:Y_{31}=Y_2=Y_1=Y_0=0,\ Y_{30}=\sigma\},
 \qquad \sigma\in\{-1,1\}.
$$
At the real integer samples of Section 4 the coefficients at
$0,1,2,31$ vanish. The listed $Y_{30}$ are the exact integer
values, by multiplying the top three slots. In fact at $t=0$,
if h is the degree-two coefficient in the smaller fourth input
and k the same coefficient in a degree-four fifth input when present,
then $Y_{30}=2(a+h+k)$ in A and $3a+2h$ in B and C.
Here $a=-7,h=8,k=0$ in A, and $a=-7,h=8$ in B and C.
Scale by $s=|Y_{30}|^{-1/2}$. The equivariance of F preserves
invertibility of J. The analytic inverse function theorem now gives
a branch $\psi$ on a small relatively open ball V in the slice,
bounded and Lipschitz on its closure after shrinking. Its t is zero.

For $p\in V,\ 0<s\le 1$, assign $D_s\psi(p)$ to $T_sp$, and
assign 0 at the monomial. This is single valued since s is recovered
from $Y_{30}=\sigma s^2$. Compare $T_sp,T_{s'}q$ with
$0<s'\le s\le1$, put $r=s'/s$, and let $\delta$ denote
their coefficient distance. All slots below 3 are zero. Hence
$$
 \delta\ge s^{29}\|p-T_rq\|,\qquad
 1-r\le1-r^2\le\|p-T_rq\|.
$$
Boundedness of q gives $\|p-q\|\le C\|p-T_rq\|$. Using only
source weights at least two on these branches gives
$$
 \|D_s\psi(p)-D_{s'}\psi(q)\|
 \le C s^2\min(1,\delta/s^{29})
 \le C\delta^{2/29}.
$$
The comparison with the monomial follows by taking $s'\to0$.
The polynomial conversion to raw programs is Lipschitz on this
bounded parameter range.

To recover open sectors, for a monic Y put $h=Y_{31}/32$ and
decompose $Y(X-h)=C(Y)+L(Y)$, with L of degree at most two and
C having no terms through degree two. These operations are smooth
and $C(T_sY)=T_sC(Y)$. Take a small bounded open U around a point
of V such that $C(Y)=T_\rho p$ with $\rho>0,\ p\in V$ there.
For all sufficiently small s the centered part of $T_sY$ belongs
to the sector just handled. Substitute $X+h$ for X in its program
and add $L(Y)(X+h)$ at readout, now with h and L evaluated on the
actual input target. This is smooth in the rows and the extra
coefficients, since the first gate after substitution is
$(X+h)^2$. On the bounded range it preserves the pairwise exponent.
These maps are analytic on the part with nonzero centered degree-30
coefficient.

All three conclusions also hold with the leading coefficient free
near one. For a negative assertion fix a nonzero leading coefficient
slice and divide the readout by that constant. For a positive
assertion use a bounded open range of leading coefficients away
from zero, normalize to monic, then multiply the final row back.
The same estimate extends to the corresponding monomials.
