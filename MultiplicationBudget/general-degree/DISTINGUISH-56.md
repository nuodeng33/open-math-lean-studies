# The final space distinguishes all 32 dominant histories at degree 56

For every general degree-56 target, each attainable final space has
just **one** chronological degree history, up to exchange of operands.
This assertion concerns the ordered degree triples, not the actual
register spaces encountered during computation. For example, the two
orders of the parallel pair in [row 18](SPACE-INCLUSION.md#5-the-exact-two-choices-at-18)
give the same degree history.

The [complete list](eight-flags-replay.txt) has 27 different final
pivot sets. Only five pairs occur with a common set. At 17 and 18
the distinction is $\mathrm{res}(P_{16}/T)$, which generically
does not vanish at 17 and must vanish at 18 by
[SPACE-INCLUSION §2](SPACE-INCLUSION.md#2-the-a-and-c-tests-at-17-and-18).
Exactly the same distinction holds between 24 and 25. The relevant
initial gates coincide with those of 17 and 18 through the production
of the 16 pivot, respectively. The 16 and 12 representatives are
unambiguous modulo lower pivots, which do not change the residue.
Common translation of the input does not change a Laurent residue.

## The three other pairs

Write $U_j$ for the cut of a space $U$ at degree $j$ and
$U_a U_b$ for the span of all products. For the three remaining
pairs of histories, the rows up to the indicated stage coincide.
Let $U$ be the space just before they diverge. It is intrinsic to
the final space: take the degree cut at 40 for rows 28 and 29,
and at 24 for the other four rows. Each subsequent gate adds a
strictly higher pivot. For the new pivot to arise from either
choice of operands, the new direction must be in **both** spaces
$$
            C_i=U+U_{a_i}U_{b_i},\qquad i=0,1.
$$
The direction is taken modulo $U$ and determined by the final
space by cutting at that new pivot. Here are the dimensions at
a general common prefix.

| Indices | $(a_0,b_0)$ | $(a_1,b_1)$ | $\dim C_0$ | $\dim C_1$ | $\dim(C_0+C_1)$ at least |
| --- | --- | --- | ---: | ---: | ---: |
| 28, 29 | 40, 16 | 36, 20 | 33 | 29 | 34 |
| 41, 42 | 24, 8 | 20, 12 | 25 | 22 | 26 |
| 43, 44 | 24, 4 | 20, 8 | 22 | 21 | 24 |

For the upper bounds use the common first three spaces
$E=\langle1,X,X^2,X^4\rangle$ and $S=E+\langle H\rangle$,
centering the quartic. Then $\dim E^2=8$, $H\in E^2$,
$\dim SE\le11$ and $\dim S^2\le12$.

At 28 and 29 add $A$ of degree 16 in $S^2$, then $B$ of
degree 20 in $(S+\langle A\rangle)E$. Put
$V=S+\langle A\rangle$, $W=V+\langle B\rangle$.
The two remaining pivots in $U$ are $D$ of degree 36 and
$F$ of degree 40, from two products with inputs in $B+V$.
By subtraction, $D\in WV$ and $F\in W^2$. Hence
$$
 \dim V^2\le12+4+1=17,\quad
 \dim WV\le17+5=22,\quad \dim W^2\le23.
$$
For the first bound $A$ is already in $S^2$. For the second,
$B\in V^2$, so only the five remaining multiples by $V$ need
be counted. Now $C_0=UV$ adds at most five directions from $DV$
and six from $FV$ to $WV$. Also $C_1=W^2+DW$, since it already
contains $F$. This adds at most six to 23.

At 41 through 44 put $V=S+\langle T\rangle$ with
$T=HL\in SE$. Here $U=V+\langle G,F\rangle$, with degrees
20 and 24 from two products with inputs in $T+S$. Thus
$G\in VS$ and $F\in V^2$. We have
$$
 \dim VE\le11+3=14,\quad
 \dim VS\le12+4=16,\quad \dim V^2\le17 .
$$
At 41, $US$ adds at most four directions from $GS$ and five from
$FS$ to $VS$. At 42, $V^2+GV$ adds at most five to 17.
At 43, $UE$ adds at most eight to $VE$, and at 44 the space
$VS+GS+\langle F\rangle$ adds at most five to $VS$.

[distinguish56.py](distinguish56.py) verifies all the matching ranks
and the joint lower bounds by coefficient arithmetic modulo 1009,
with integer witnesses in the common prefix chart for each pair.
The first six products for the last two pairs use the common
polar formula of [CUBIC-LINE](CUBIC-LINE.md), taking $F,G$ from
the two factors in the seventh product of the eight-product chart.
They span precisely the two required classes modulo $V$.
For 28 and 29 the script builds the shared prefix separately.
Run with assertions enabled. [Replay](distinguish56-replay.txt).

Thus neither $C_i$ contains the other on a general prefix. For
each choice the possible gate products with the two indicated exact
input degrees linearly span $U_{a_i}U_{b_i}$: they come from a
dense open set of pairs, and a linear functional vanishing there
annihilates all products by bilinearity. Therefore, in either
history, belonging to the other span is a proper algebraic
condition. This remains true after adjoining all later gates.
As in [SPACE-INCLUSION §1](SPACE-INCLUSION.md#1-first-filter-by-the-degree-sets),
the flag incidence for every dominant history is irreducible and
generically finite over the output space, so all exceptional flags
can be removed by deleting a proper algebraic subset of targets.
This proves the claim over both the real and complex numbers.
