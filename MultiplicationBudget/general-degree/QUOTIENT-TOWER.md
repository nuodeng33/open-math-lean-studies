# A common 56-degree target and every fixed finite family of quotients

This concerns the two downward steps of the real gap question.
It gives a sharp algebraic obstruction, including the exception for
one sign of the A chart. The input translation used below is **free**
in the original problem. We work over complex function fields to
analyze algebraic selection, and return to real assertions in §5.

Let $N$ be a general monic degree-56 polynomial with its coefficient
at degree 55 free. For $D$ monic write $\pi_D$ for Euclidean quotient.
Fix arbitrary finite lists of pairwise different monic degree-12
divisors $D_i$ and pairwise different monic degree-24 divisors $B_j$.
Either list may be empty. Use the targets
$$
                 Q_i=\pi_{D_i}N,\qquad P_j=\pi_{B_j}N .
$$
This includes any number of ordinary two-step divisions, since
$\pi_L\pi_D=\pi_{DL}$. Divisors differing only by a scalar must first
be made monic and duplicates removed. The lists are fixed independently
of $N$. Write $N(X)=N^\circ(X+b)$ with $b=N_{55}/56$.

## 1. Joint group and the one shared sign

For $Q_i$ use **all** ordered seven-product inverses from
[the complete group at 44](TERMINAL-MONODROMY-44.md), with group
$G_7=D_8\wr S_m$. For $P_j$ use all ordered A, B, C inverses from
[the joint theorem at 32](../degree32/function-field-abc/JOINT-MONODROMY-15/README.md),
abbreviated JM. Write $G_6=W_a\times S_{n_B}\times W_c$, where
$S_{n_B}$ denotes the symmetric group on the number of B sheets,
with that number denoted by $n_B$. Write $\chi_A:G_6\to\{\pm1\}$
for the total A sign, the product of the individual signs in $W_a$.
Group the degree-24 divisors by
$$
                 B_j\sim B_{j'}\quad\Longleftrightarrow\quad
                      \deg(B_j-B_{j'})\le2 .                      \tag{1}
$$
Thus the first 21 coefficients below the leading term agree.

**Theorem.** The joint splitting group is exactly
$$
 \boxed{\displaystyle
   \prod_i G_7\ \times\
     \big\{(g_j)\in\prod_j G_6:
            \chi_A(g_j)=\chi_A(g_{j'})\text{ whenever }B_j\sim B_{j'}\big\}.
 }                                                                 \tag{2}
$$
This holds over $\mathbb C(N)$ and even over
$\overline{\mathbb C(N^\circ)}(b)$ with **only the common input
translation varying**. Hence adjoining any finite algebraic data
of the centered target cannot change (2). In particular one may
adjoin all normalized flags of all 32 dominant eight-product
histories at once. Only the normalized register spaces are used. These are finite algebraic data by
[EIGHT-FLAGS §6](EIGHT-FLAGS.md). Translation transports the flag
coordinates back rationally. No restriction to bounded weights
or to one chosen history is involved. Extra raw gate coefficients need
not be algebraic over the target.

A single chain $P=\pi_L Q$, $Q=\pi_D N$ therefore has the direct
product of the **complete** six- and seven-product groups even
after every such eight-product flag has been given. The argument
for the degree-32 list alone also works starting from a monic
degree-44 target and any distinct fixed twelves. In that case
all its lower groups are independent.

## 2. Generating divisors survive the common translation

For a general monic target of degree $r=32$ or 44, take its
normalized problem after centering and ignoring the four old
readouts $E=\langle 1,X,X^2,X^4\rangle$. Restore the readouts
and the centering parameter as independent variables. The full
splitting field is the same up to this purely transcendental
extension. In particular every divisorial branch component
is constant in the centering parameter and independent of $E$.
In centered coordinates it is invariant under weighted dilation,
including any component coming from unbounded inverse data.
Indeed the torus acts on the chart and permutes a finite list
of divisors, so fixes each.

The generating divisors needed are the following.

* At 44 the fold, the position collision and the escaping input
  from TERMINAL-MONODROMY-44 have nonvanishing cubic normal.
  Their inertia normally generates the whole $G_7$.
* At 32 the three fold divisors and $\Sigma_{C,1}$ have nonvanishing
  cubic normal by JM §§3–4. Their inertia normally generates
  $\ker\chi_A=W_a^+\times S_{n_B}\times W_c$. Indeed the three
  finite folds already give $W_a^+\times S_{n_B}\times W_c^+$,
  and $\Sigma_{C,1}$ gives odd C and even A.
* The remaining divisor $\Sigma_A$ is transverse to row 11
  and independent of row 12 and all rows through 10. It has
  odd A inertia. The A sign character has a square-class
  representative independent of all rows through 10 as well as
  row 12, by the [high norm formula](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-high-norm.md)
  and JM §4.

Each quotient pulls back its divisors to irreducible cylinders in
the full source by the isomorphism with quotient and remainder.
Take any one of these divisors and denote its first active row
by $j$, equal to 3 or 11. Let $P$ be the quotient of a monic
input of degree $n$ by a fixed polynomial $D$ of degree $d=n-r$.
At any value of the next coefficient of $P$, take its centering
argument $a=-P_{r-1}/r$ and write $P^\circ(X)=P(X+a)$.
The change of $P^\circ$ under input translation has derivative
$$
   -\frac d r (P^\circ)' +
        \left[\frac{D'}{D}(X+a)P^\circ(X)\right]_+ .                \tag{3}
$$
This follows from differentiating $N=DP+R$ and using
$\deg R'<d$ and change of the quotient's next coefficient at
rate $n$. Here $[\,]_+$ is the polynomial part at infinity.
Row $j+1$ is free on the divisor. Varying this row in $P^\circ$
changes the velocity in row $j$ at nonzero rate $d(1-(j+1)/r)$,
with no change of higher velocities or of the normal.
Consequently the translation direction is transverse at a general
point. All these cylinders dominate the $N^\circ$ base. Their
inertia is still available over the algebraic closure of that
base field, since the corresponding valuations restrict trivially
to it. Equivalently one can use the transverse complex meridians
on a general translated orbit.

## 3. Separating quotient maps of the same degree

Let $D_1,D_2$ be two distinct fixed monic divisors of degree $d$.
For this section put $P_i=\pi_{D_i}N$, $a_i=-(P_i)_{r-1}/r$ and
$U_i(X)=P_i(X+a_i)$. Write
$$
        D_1/D_2=1+\delta X^{-l}+O(X^{-l-1}),\qquad
                   \delta\ne0,\quad 1\le l\le d .
$$
Then $P_2=[(D_1/D_2)P_1]_+$ exactly. With $a=a_2$, the difference
$c=a_2-a_1$ is constant and
$$
              U_2=[(D_1/D_2)(X+a)U_1(X+c)]_+ .
$$
Vary $a$ at fixed $U_1$. Differentiating gives
$$
        \partial_a U_2\big|_{U_1}
          =\left[\left(\frac{D_1'}{D_1}-\frac{D_2'}{D_2}\right)
                            (X+a)\,U_2\right]_+ .                 \tag{4}
$$
The strictly negative discarded tail stays negative after multiplication
by the logarithmic derivative. This works also when $l=1$.

Consider one generating divisor of the second system. In the
independent coordinates $(U_2,a)$ its equation is $f(U_2)=0$.
The first system's branch components are invariant under the
variation in (4), because only its independent translation changes
in its quotient, and it ignores its remainder. But if
$l\le r-j-1$ the highest power of $a$ in the relevant rows of
(4) occurs only at $X^j$. Its coefficient, at power $r-j-l-1$,
is
$$
        -l\delta\,(-1)^{r-j-l-1}\binom{r-j-1}{l}\ne0.              \tag{5}
$$
Indeed the leading term of the logarithmic derivative is
$-l\delta(X+a)^{-l-1}$ and $U_2$ is monic. No lower term enters
this highest power. Hence the derivative of $f$ in (4) is nonzero
generally on its divisor. This excludes coincidence with **any**
branch component of the first system, including possible
unclassified components.

This applies to every generator at 44, and at 32 to all the
generators except possibly $\Sigma_A$. For that last test it
works through $l=20$. If $l=21$, the two centerings agree and
the substitution is a constant nonzero shift $\delta$ at row 11,
modulo entries through 10. Thus the second $\Sigma_A$ becomes a
translate of its equation on the first quotient. That translate
cannot be weighted homogeneous. Otherwise dilating both it and
the original divisor by a factor two would give invariance of
the original under translation by a nonzero multiple of $X^{11}$.
Invariance by one nonzero translation gives invariance by the
whole line by iteration and polynomial vanishing, contradicting
transversality. If $l\ge22$, the centered quotients agree in all
rows from 11 up. The A square classes then agree by the preceding
high norm formula. This proves the necessity of the equalities
in (2) and explains the threshold in (1).

## 4. Generating the product

All inertia arguments can be made in the joint normal closure.
A small complex loop at a general point of a chosen divisor gives
the stated generator up to conjugacy on its own factor, and acts
trivially on all factors unramified there. By §2 the geometric
subgroup after extending the centered constants contains such
inertias. It is normal in the original group. Conjugation therefore
uses the whole individual group, since each individual projection
of the original group is onto by adjoining independent remainders.

First take the seven-product queries. Their generating cylinders
are distinct from all competing seven-product branch components
by (5). Moreover every six-product branch component is invariant
under changes of $N_{15}$. In each degree-44 quotient this change
acts on the core by pure cubic translation, hence is generically
transverse to each generating divisor. Thus the geometric subgroup
contains each whole $G_7$ supported just on its own factor.

We can now omit all seven-product factors. At degree 32, (5)
shows that the four cubic-transverse generators are supported
separately on each individual factor. They give the direct product
of the individual kernels of $\chi_A$. For each class in (1)
take the $\Sigma_A$ inertia of one representative. By §3 it acts
trivially outside that class. It has nontrivial A sign on every
member of that class by equality of the characters. Modulo the
kernels these elements generate exactly the independent signs
allowed by (1). This proves (2) simultaneously over the two
fields stated. The same proof when $n=44,r=32,d=12$ never reaches
the shared-sign case.

In particular the joint field is regular over $\mathbb C(N^\circ)$.
One can also specialize the centered coefficients to a general
complex or real point and retain the stated group over the complex
translation line. Indeed remove a closed exceptional set to obtain
the finite étale cover defining the joint splitting field. Geometric
integrality of its generic fiber over the centered base spreads to
a nonempty open subset. On the remaining open line the group acts
with the same degree on the corresponding connected Galois cover.
This specialization statement is for each fixed finite list.

## 5. Implications for real transfer and for algebraic constructions

**The translation preserves upper minimum cost.** For monic real
$N$ the path $N(X+t)$ stays in the same cost stratum component.
The same holds in an open gap if the initial point is in one.
Consequently if the upper gap is nonempty, each of its components
contains a translation orbit with the full complex group (2) for
the prescribed list. For a negative leading coefficient restore
its sign after monic normalization. At both real ends of the orbit
all fixed quotients are in their respective regular real interiors
by [AFFINE-GAPS §1](AFFINE-GAPS.md). The unrestricted complex
monodromy can therefore coexist with a very simple real answer on
both ends of the same line.

**A real parity correlation.** When $B_j\sim B_{j'}$, the A
characters agree over the reals as well. The square-class
representative from the high norm formula is over the rational
field and the coefficients entering it agree literally.
On any simultaneous general real specialization the numbers of
genuine ordered A solutions at the two quotient targets are
congruent modulo four. Indeed complex conjugation is a permutation
of the $2a$ sheets commuting with their exchanges. Its permutation
sign is the total A sign and is $(-1)^{a-c_{\rm real}/2}$ if
$c_{\rm real}$ sheets are fixed. Those fixed sheets are the real
ordered solutions. For divisors in different classes the sign
characters are algebraically independent modulo squares. This last
fact makes no assertion that all real sign patterns are attained.
[Real tests §4](REAL-QUOTIENTS.md) gives all pairwise possibilities
for distinct classes, even with actual regular programs.

**Lower bounds on selection by algebraic operations.** Omit one
of the indicated queries, giving all the others and arbitrary
centered upper algebraic data. For a degree-32 omitted query the
remaining geometric group contains the independent subgroup
$W_a^+\times S_{n_B}\times W_c^+$. For a degree-44 omitted query it
contains the whole $G_7$. No ordered inverse degree decreases,
even after arbitrary radical steps mixed with arbitrary algebraic
steps of degrees strictly below 29 for an omitted six-product
query, or strictly below 41 for an omitted seven-product query.
This also holds on the corresponding unlabelled sheets.

Here are details for the bounds and the group argument. Each of
the three numbers of unlabelled sheets at 32 is at least 29.
Use the real regular chart points at $X^{32}+X^3$ in
[J15](../degree32/function-field-abc/J15/README.md).
All essential source weights in the
[ordered charts](../degree32/function-field-abc/J44AA/README.md)
are positive and at most 24, as is seen by subtracting an entry's
degree from the degree of the expression it changes. The exact
bound needed is that no weight is a multiple of 29. At least one
parameter is nonzero there. Dilation by a primitive 29th root
of unity therefore produces 29 distinct regular inverse points
of the same target. They are still distinct modulo any twofold
exchange, since a cyclic group of order 29 has no nontrivial
permutation on a pair (and the exchange commutes with dilation).
These regular points persist at a general nearby target.
The bound $m\ge41$ is the same argument at degree 44 in
[CUBIC-LINE §5](CUBIC-LINE.md).

For a block group $D^n\rtimes S_n$ with $D=C_2$ or $D=D_8$,
take the subgroup generated by the alternating group $A_n$ and
the elements $d_i d_j^{-1}$ for distinct indices, where $d_i$
places $d\in D$ in block $i$. For $D=C_2$ it lies in the even
sign subgroup. It is transitive on all ordered labels because
the action in an individual block can be prescribed while changing
a second block. It is perfect. Indeed the alternating group is
perfect, and the commutator with an even permutation fixing $i$
and moving $j$ to $k$ gives $d_k^{-1}d_j$. These generate all
the required differences. The same argument applies with no
internal group for the B chart. For $n\ge 5$ any homomorphism of
these subgroups to $S_d$ for $d<n$ is trivial. This follows first
on $A_n$ by simplicity and order, and then on the displayed
commutators. Consequently the subgroups survive a degree-$d$
extension, by the action on its conjugates, and survive any
solvable extension by perfectness. Iterate through the tower.
The constants contain all roots of unity. Ordered transitivity
descends to the label quotients.

In particular the conclusion also holds if the supplied lists
of **different** fixed queries are infinite, as long as the
desired formula only uses finitely many answers and the omitted
query is absent. A finite menu of such constructions with selection
by real signs cannot succeed on a real open set. On a small ball
avoiding the algebraic exceptions the finitely many candidate
germs are analytic. A success on the entire ball would imply an
identity for one germ on a nonempty open subset, hence an
algebraic inverse in one of the excluded fields.

These results concern normalized finite algebraic data. The choice
of a divisor depending on a solution, a nonlinear change of the
high coefficients, and a proof by existence over the reals are
outside the exclusion. In particular none of the three open-gap
implications of [TYPICAL-COST §3](TYPICAL-COST.md) follows from (2).

[Local replay of the degree-32 inputs](quotient-tower-replay.txt) covers
the joint guards, the three critical divisors, the extra polar test and
the J15 intervals. The complete norm valuations are used as cited.
The group and specialization arguments above are classical.
