# All dominant eight-product histories at degree 56

**Theorem.** There are exactly **32** chronological histories
$(a,b,z)$ with full-dimensional image at 56, up to exchanging
operands. Every one has zero slack, one repeated pair of input
degrees and no pivot above the target. In the 32 histories nine
repetitions drop farther than the usual leading cancellation.
The upper proof allows arbitrary intermediate degrees and cancellations.

Thus outside a proper algebraic subset of the degree-56 targets
the full real problem is the union of these 32 families. Each has
only finitely many choices of the entire sequence of register
spaces at a general target. Neither the individual open images
nor their number proves that the union is dense.
For history 25 see [the two signs](MIXED-25.md),
[recovery from one scalar](MIXED-SCALAR.md),
[terminal escape](MIXED-TERMINAL.md) and
[compensation on the same target](MIXED-SIGNS.md).

## 1. Finite list and method

Use [BELLMAN](BELLMAN.md) and the unmerging rule in
[SYNTHESIS](SYNTHESIS.md). Lower budgets have algebraic boundary
at most 44. At eight products there are 38 terminal transitions
at the threshold 56 and 58 restored histories, one rejected by
the initial root test. The [complete table](eight-flags-replay.txt)
numbers the other 57. Each line starts with the index, slack and
test. After the common $1+1,2+2$ it writes `a.b` for the
ordinary pivot $a+b$ and `a.b:z` for a cancellation to $z$.
The following table accounts for every entry.

| Indices | Count | Test |
| --- | ---: | --- |
| 1–13, 21 | 14 | Seventh-root equation, §2 |
| 15, 16, 19, 20, 26, 27, 33, 34, 50, 51 | 10 | Lost dimension in a plane, §3 |
| 14 | 1 | Square-root equation, §4 |
| 17, 18, 22, 23, 24, 36, 37, 45, 46 | 9 | Lower cancellation, §5 |
| 25, 28–32, 35, 38–44, 47–49, 52–57 | 23 | Ordinary leading cancellation, §5 |

All arguments concern an actual polynomial of exact output degree 56.
One may divide by its leading coefficient. Write $\mathrm{res}$ for
the coefficient of $X^{-1}$ in a Laurent expansion at infinity. A
zero residue of the monic $k$-th root is a proper equation since
the coefficient at degree $56-56/k-1$ enters with multiplier $1/k$.

## 2. Cancelling before charging for a product

Start with the space $E$ after the quartic and its degree-eight
monic product $H$. Put
$$
 \mathcal F_j=\sum_{i=0}^j H^{j-i} E^i,\qquad E^0=\langle1\rangle .
$$
These spaces are increasing and multiplicative. We call membership
in $\mathcal F_j$ level at most $j$. The root lemma of
[SYNTHESIS §1](SYNTHESIS.md#1-a-root-obstruction-common-to-several-histories)
gives $\mathrm{res}(Y^{1/7})=0$ as soon as $Y\in\mathcal F_7$.
Here the old maximum is four with no degree-three pivot.

The improvement over a charge for the two inputs separately is
to expand **the difference** of two monic products. Two copies
with the same top $P$ differ by
$$
        (P+a)(P+b)-(P+c)(P+d)
            =P(a+b-c-d)+ab-cd.                                  \tag{1}
$$
If $P$ has level $i$ and the four lower parts have level at most
$j\le i$, the result has level at most $i+j$. The argument uses
a common representative for the pivot. One need not preserve any
particular factorization of the other lower parts.

For entries 1–13 and 21, the degree-16 register $A$ has level two.
Any 24 obtained either as $16+8$ or by repeating $16+16$ has
level at most three by (1). A third copy at entries 10–13 can be
reduced additionally by the 24 without exceeding this level.
An ordinary 32 has level four. In entry 9, the difference of the
two copies of $24+24$ has degree 32. Its degree-40 row forces the
degree-16 term in $a+b-c-d$ to vanish since $ab-cd$ has degree at
most 32. Thus this difference also has level at most four.

* In 2–6, applying (1) to the two copies of $32+32$ gives level
  at most seven. This holds even in 6 where a new 24 intervenes.
* In 7–13 the final $32+24$ has level at most seven. The 48
  in 7–9 has level at most six.
* In 21 the second $24+24$ gives a 40 of level at most five.
  The final $40+16$ has level at most seven and the 48 at most six.

In 1 let $B$ be the 32 made by $16+16$. Then
$B-A^2\in\mathcal F_3$. The 64 made by $32+32$ is
$B^2\bmod\mathcal F_6$. The normalized 48 obtained by repeating
that pair is $BA\bmod\mathcal F_5$ by (1), since the lower terms
below $A$ have level one. The last cancellation at 64 is therefore
$$
      (BA)A-B^2=B(A^2-B)\pmod{\mathcal F_7}.
$$
The right side belongs to $\mathcal F_7$.

In each case remaining lower readout terms satisfy the same bound.
Any pivot above 56 has already been removed at the level of the
basis, as required for an exact-degree output. This proves the
claim without forbidding the intermediate 64.

## 3. A plane costs less than two successive choices

Suppose two new products, both computed from the same space $V$,
are used only through their enlarged space. If
$e=\dim(V^2/V)$, the two-dimensional increment needs at most
$2(e-2)$ scalars over $V$. Indeed choose two pivot columns of
a matrix for the plane and reduce them to the identity. This
price applies to every continuation, even if the two products
originally had different heads.

At 15, 16, 19, 20, 26, 27 take $V=E+\langle H\rangle$ before
adding 16 and then 12. Both products use only $V$. Translate so
the quartic has zero cubic coefficient, giving
$E=\langle1,X,X^2,X^4\rangle$. Then $\dim E^2=8$,
$H\in E^2$, and $V^2$ adds at most $HX,HX^2,HX^4,H^2$
to $E^2$. Hence $e\le12-5=7$. The plane needs at most ten
parameters, whereas the sequential prices are six and five.

At 33, 34, 50, 51 use $V=E$ before 8 and 6. Now $e=8-4=4$.
The plane costs at most four versus the sequential three and two.
Translation in these calculations uses a coefficient of the old
space and does not enlarge its field. Each saving contradicts
the zero slack in the [table](eight-flags-replay.txt).

## 4. A different root obstruction at 14

Translate as above. Write $T$ for the degree-12 pivot, $P$ for
the degree-16 pivot and $B,D$ for the next two, of degrees 32 and
28. All are monic and centered. For any monic centered Laurent
series $M$ use $[M]$ to denote drops $2,3,5$ in the logarithm
after removing the leading monomial. These entries add under
multiplication. A centered correction first allowed at drop four
does not change them.

The product for $P$ uses degrees 12 and 4. Write its second
factor as $L$. We have
$$
                 [P]=[T]+[L],\quad [B]=2[P],\quad [D]=[P]+[T].
$$
For the last identity (1) gives $P$ times a degree-12 member plus
a centered correction of degree at most 24. Completing the final
square gives
$$
           Y=M^2+U,\qquad M=D+O(X^{16}),\qquad
           U=\alpha B-N^2+O(X^{16}),\qquad \deg N\le16.
$$
Here $N$ belongs to the space through $P$. Absorb the final
coefficient of $D$ into the constant of $M$. In rows 32, 30,
29 and 27 the numerator $U$ is proportional to $P^2$ with the
same scalar, including when that scalar vanishes. Row 31 is zero.
Consequently
$$
  \mathrm{res}\sqrt Y
     =\tfrac12\mathrm{res}(U/M)=0 .
$$
Indeed the next error has degree at most $64-84=-20$, and the
residue on the right is proportional to that of $P^2/M$. The latter
has degree four and its three logarithmic drops agree with those of
the polynomial $L$, so it has no term at $X^{-1}$.

## 5. The 32 lower witnesses

For each word take the monic input heads plus arbitrary real linear
combinations of lower nonconstant registers. At a repetition subtract
the old product of the same heads by a free operation. New registers
after that subtraction need not be monic. For the direct rows this is
exactly the leading cancellation of SYNTHESIS.

At the other nine rows a second copy with equal head $a$ must
fall to $z$. Write $h$ for the largest earlier pivot below $a$.
In the two current inputs prescribe the sum of coefficients on
each pivot $j<a$ with $a+j>z$ to match the sum in the old inputs.
The difference (1) then has degree at most $z$ if $2h\le z$.
In the other two cases the prescribed sum at $j=2h-a$ is increased
by the old product of the two coefficients at $h$ minus their new
product. This is triangular. The only extra high expression to
control is then a scalar multiple of $V_h^2-V_a V_j$ where $V_d$
is the monic register of degree $d$.

* At 22, $(a,h,z,j)=(24,16,28,8)$. We have
  $\deg(V_{16}-V_8^2)\le12$ and
  $\deg(V_{24}-V_{16}V_8)\le20$. Thus
  $V_{16}^2-V_{24}V_8$ has degree at most 28. All the other lower
  cross products apart from the square at 16 have degree at most 24.
* At 45, $(a,h,z,j)=(12,8,14,4)$. The next coefficients of
  $V_{12},V_8,V_4$ are in ratio $3:2:1$, with a common factor
  allowed to vanish. Hence $V_8^2-V_{12}V_4$ has degree at most 14.
  All other lower cross products have degree at most 12.

These are polynomial identities in all free parameters. They also
show that every realization of a listed word can be represented by
the chart after monic input normalization before the cancellation.
Indeed the required high sums are forced in descending order. No
other pivots lie between the old product and the new pivot in the
nine cases. After cancellation a nonzero register may be rescaled
and its lower entries absorbed into new free input coordinates.
For each new pivot the specified leading row is nonzero generically:
there is a free lower entry at $z-a$ in the nine equal-head cases
and a corresponding free entry on one side in the direct cases.
All monicity or nonvanishing restrictions can thus be imposed on
a common nonempty open set.

The script [eight_flags.py](eight_flags.py) implements these formulas
and differentiates the free readout at $X=0,\ldots,56$ by the chain
rule. It checks rank 57 modulo 1009 in all 32 cases. Evaluation is
invertible on polynomials of degree at most 56. A nonzero minor
gives the same generic rank in characteristic zero and a nonempty
real open set. An [independent implementation](nine56_reverse.py)
with different integer data also checks all nine special cancellations,
their pivots and derivative degrees by finite differences, through
the formal degree bound 96. [Second replay](nine56-reverse-replay.txt).
Both scripts use only the Python standard library. Run with assertions
enabled, for example `python -B eight_flags.py`.

## 6. Implication for the real problem

Each surviving path has total recorded price 57 including output.
By [the slack identity](SATURATED-HISTORIES.md#1-an-exact-budget-for-failures-of-saturation),
the reduced register spaces on an independent output are algebraic
over it. This gives finitely many flags at general targets: apply the
field statement to each dominant irreducible component of the
incidence, clear denominators and discard the images of nondominant
components. No finiteness of the **raw** gate coefficients is needed.

The complement of the exceptional algebraic set is dense. Therefore
the original real density question is exactly density of the finite
union of the 32 real images, or equivalently coverage by the union of
their same-degree Euclidean closures. The assertion allows arbitrary
sequences of diverging parameters. It does not require taking limits
inside any chart. For the restrictions this puts on sharing spaces
with six and seven products see [the inclusion theorem](SPACE-INCLUSION.md).
