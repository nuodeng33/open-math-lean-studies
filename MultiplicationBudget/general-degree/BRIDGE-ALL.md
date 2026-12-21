# The degree-12 recurrence works at every budget from seven onward

Use the notation and the single recurrence (1) in [BRIDGE](BRIDGE.md).
For every integer $m\ge7$, with at most m products, it gives a regular
monomial of degree
$$
                         r_m=12m-42 .
$$
Consequently every real polynomial of **exactly** that degree is
evaluable. All products have degree at most $r_m$. The finite table
through $m=11$ is in BRIDGE. We construct a starting point at $m=12$
with an extra property for all subsequent steps. No extra product is
needed to prepare a multiplier.

## 1. Three additional equations at twelve products

Use $k=5$, set $r=102$, and write $D_j=[X^j]D$. The square system
consists of the 103 coefficients of $Y_5-X^{102}$ followed by
$$
                        D_7=D_8=D_{10}=0 .                         \tag{1}
$$
At the certified real solution these 106 rows have full rank, and the twelve
registers
$$
                   1,X,X^2,C,T,P,Q,Y_0,Y_1,Y_2,Y_3,Y_4            \tag{2}
$$
give a basis modulo $X^{12}$.

For the certificate run `python -B bridge_checks.py --augmented` and
`python -B bridge_forward.py --augmented`. Both programs use
[the additional integer seed](bridge_augmented.json). This point differs
from the unconstrained seed at the same degree in [BRIDGE §2](BRIDGE.md).
The parameter order and interval proof are as there, now with 120 parameters,
14 fixed. The reverse check orders the last three rows as in (1) and
the independent forward check takes them in reverse order.
The columns in (2) are obtained by deleting D, column 5 with indexing
from zero, and using degrees 0 through 11. The contraction and center
bounds were respectively $q<2^{-30}$ and $e<2^{-121}$, and the
inverse defect for (2) was below $2^{-40}$. The script also checks
the thirteen columns including D modulo $X^{13}$, with the same
$2^{-40}$ bound. The contraction gives the claimed solution and
ranks. The [independent forward check](bridge-augmented-replay.txt)
gives $q<2^{-35}$, $e<2^{-121}$ and both residue inverse defects below
$2^{-46}$. With the twelve readout variables for one more step, the
118-row system (including the three constraints and the derivative of D)
has inverse defect below $2^{-35}$. This is a check of the first extension.
In particular there is a right inverse J of $dY_5$ taking
values in the kernel of the three differentials in (1).

## 2. The fourth register is forced to be a pure power

We prove that $D=X^{12}$ at every such solution of the equations.
Write $a,b,c,\eta,\zeta,l$ as in [BRIDGE §3](BRIDGE.md). The three
coefficients immediately below the leading one give $b=c=\beta=0$
there, so $T=X^6$. Before specializing the parameters the definition
of D gives
$$
 D_{11}=2b,\qquad D_{10}=b^2+2p_5,\qquad D_9=2c+2p_5(a+b).
$$
In particular (1) forces $p_5=D_9=0$. The prescribed reductions
at degrees $6,4,2,1,0$ and (1) now give
$$
                        D=X^{12}+D_5 X^5+D_3 X^3.                  \tag{3}
$$

For clarity let the deficit j mean the coefficient j places below
the leading one of a monic polynomial. All deficits through 9 of
$Y_5/l$ are those of the product
$$
                 F\,(G/l)\prod_{i=0}^4 A_i,\qquad A_i=D+[H]_i.
$$
Indeed each additive correction has deficit at least 24 at the step
where it is introduced, and later multiplication cannot reduce it.
Expanding the original two products P and Q, and using $l=2p_{26}\eta$,
we can write
$$
 \begin{aligned}
 F &= D^2+D(\alpha T+\theta C+f_2X^2+f_1X)+U,\\
 G/l &=D(T+\gamma C+g_2X^2+g_1X)+U',\qquad \gamma=\zeta/\eta ,
 \end{aligned}
$$
where $U,U'$ belong to the span of D and products of two members
of $H=(1,X,X^2,C,T)$. Hence both have degree at most 12. Under (3),
$U'_{11}=0$ and $U'_9=aU'_{10}$, since among products of H only
$TC$ contributes to degrees 9 and 10. Here subscripts on $U'$ mean
ordinary coefficient indices.

Under (3) the deficits $2,4,5$ of the full product vanish successively,
giving $\gamma=g_2=g_1=0$. Each factor now has zero deficits 1
through 5. Deficits 6 through 9 simply add. The two combinations
needed below are given in the table, writing $c_j$ for a deficit
of the factor in that row.

| Factor | $c_7$ | $c_9-a c_8$ |
|---|---:|---:|
| $F$ | $2D_5$ | $2D_3$ |
| $G/l$ | $D_5$ | $D_3$ |
| each $A_i$ | $D_5$ | $D_3$ |

Indeed the terms containing C at deficits 8 and 9 cancel from the
second column of combinations. Thus $8D_5=8D_3=0$ in the monomial
equations. This proves (3) is precisely $X^{12}$.

## 3. The differential in the constrained directions

Order the coordinates of $P_{102}$ by decreasing degree. On this
space the operator $M=X^{90}dD\,J$ is lower triangular. Its only
nonzero diagonal entries are
$$
             2/17\ \text{at deficits 1 and 3},\qquad
             1/8\ \text{at deficits 7 and 9}.                      \tag{4}
$$
Indeed in the direction $Jv$ the equations in (1) have zero first
variation, and $dp_5=0$ since $b=0$. Formula (3) of BRIDGE gives
$$
 dD_{11}=2v_{101}/17,\qquad
 dD_9=2(v_{99}-a v_{100})/17 .
$$
For the remaining two rows assume $v$ vanishes at all preceding
coordinates of the row being tested. In particular $db=dc=0$.
Then (3) above holds through first order, and the deficit equations
at $2,4,5$ imply $d\gamma=dg_2=dg_1=0$. Therefore the table holds
through first order as well. It gives $8\,dD_5=v_{95}$ for the row
of deficit 7. For the row of deficit 9 it gives $8\,dD_3=v_{93}$,
since $v_{94}=0$ in this test. Normalization by l does not affect
any of these variations at the monomial. The contribution from differentiating $a$ in the table sums to zero
because the total deficit 8 is zero at the monomial. This proves (4).

## 4. All further products

Keep the same initial family, restricted locally by (1). Starting
with $Y_5$, append u products of the form $Z\mapsto DZ+[W]$, where
$[W]$ is a fresh free combination of the list (2) with coefficients
zero at the center. This is (1) of BRIDGE with some parameters fixed.
The center becomes $X^{102+12u}$, with the degree bound valid on the
whole family. The original directions along J contribute
$$
                    X^{12u}(I+uM)P_{102}.
$$
By (4) the determinant of $I+uM$ is
$(1+2u/17)^2(1+u/8)^2>0$. The new directions fill the successive
low blocks of width 12 by (2), starting with the last product.
Together the columns have full rank, proving the assertion for all u.

The same starting point also gives $102+h(m-h)$ for any
$12\le h<102$ and $m\ge h$. First prepare $XD,\ldots,X^{h-12}D$
with $h-12$ products. The last of these, or D for $h=12$, is the
multiplier A. The twelve columns (2) and the available powers of
degrees 12 through $h-1$ at the center span the required residues.
Here $X^{102-h}dA\,J=M$, so the same determinant works without
another certificate.
