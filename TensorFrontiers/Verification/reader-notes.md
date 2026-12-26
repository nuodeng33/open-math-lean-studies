# Reading the exact ratio results

[Preprint v1](https://doi.org/10.5281/zenodo.25659620) · [Lean 4.37.1 verification](README.md) · [Full statement](../Lean/TensorFrontiers/TR19/Answer.lean)

## Which values can be read off?

Write $M=\tau^{-2}$. Theorems 10.1 and 11.1 give a counting formula for all 84 ordered triples and 206 of the 210 ordered quadruples with entries from 2 through 8. Here “ordered” means nondecreasing. The three-mode result also gives families of unbounded size, including arbitrary $2\le a\le b\le c$ with $a\le 4$. For example, $M(5,5,5)=19$ and $M(6,6,6)=28$.

Theorem 1.1 supplies a terminating computation of algebraic data for every format. A nonzero integer polynomial together with a rational interval specifying one real root defines $\tau^2$ exactly. Quantifier elimination already gives computability in principle. Sections 13–15 give explicit recurrences, termination and verification of the selected root. The general branch is impractical even for some small inputs. No evaluation of that branch is claimed here. Its existence and correctness should be distinguished from availability of a useful formula throughout the dimension range.

| Dimensions | Lower bound on $M$ | Upper bound on $M$ |
| --- | ---: | ---: |
| $(5,5,5,5)$ | 89 | 95 |
| $(5,5,5,6)$ | 101 | 105 |
| $(5,5,5,7)$ | 113 | 115 |
| $(5,5,6,6)$ | 118 | 120 |

The lower endpoints are the numbers of tuples with zero bitwise XOR. Equality at these four lower endpoints is left undecided. The count ceases to give the optimum in general, as $Q(10,15,15)=141>M(10,15,15)$.

## Direct finite checks for Sections 9–11

Run the following from the repository root with Python 3.11 or newer.

~~~sh
python3 -B TensorFrontiers/Verification/check_small_tables.py
~~~

The [script](check_small_tables.py) generates all products of basis vectors from the seven oriented triples printed in Section 9. It compares the resulting sign bits with the printed hexadecimal integer, checks all $8^4$ inner product identities and enumerates the slice histogram for each of the 210 quadruples. It parses the ten strict rows directly from the manuscript, checks every histogram, finds precisely the four interval rows, and compares all 290 direct outputs and isolating intervals with the [Lean run](small-table.txt).

The six strict rows that have exact values require the geometric arguments in Section 11. Those arguments enter [the four-mode theorem](../Lean/TensorFrontiers/TR19/Xor/Table.lean#L21). Counting alone verifies only the two elementary bounds in these six rows. The [three-mode theorem](../Lean/TensorFrontiers/TR19/Small/Unbounded.lean#L34) treats arbitrary last two dimensions when the first is at most four.

## Induction for Theorem 7.1

Fix positive prefix dimensions $a_1,\ldots,a_r$, $k\ge1$ and odd $p>1$. In the induction, take **any** real tensor $T$ of format $(a_1,\ldots,a_r,k,p,p)$ with $\|T\|_\sigma\le1$ and $\|T_x\|_F^2=k(p-1)+1$ for every unit prefix tuple $x$. Here $T_x$ is the contraction in all prefix slots and $M(x,v)$ is its last two-mode matrix after contraction by $v\in\mathbb R^k$. The claim at length $r$ gives a single multilinear map $F$ on the prefix such that for all prefix tuples $x$ and all $v$,

$$
\|M(x,v)\|_F^2-(p-1)\left(\prod_{i=1}^r\|x_i\|^2\right)\|v\|^2
=\langle F(x),v\rangle^2,\qquad
\|F(x)\|^2=\prod_{i=1}^r\|x_i\|^2.
$$

For an empty prefix this is the single tight pencil assertion. Restrict the first argument to any fixed unit vector. The smaller tensor satisfies the same hypothesis because any remaining unit tuple completes it to a unit tuple of the original tensor.

Apply the induction hypothesis first to each $e_i$ and then to $a_1^{-1/2}{\bf 1}$. Write the resulting maps as $F_i$ and $G/\sqrt{a_1}$. At each fixed unit tuple $y$ the vectors $F_i(y)$ and $z_{(e_i,y)}$ define the same squared functional on $v$. Evaluating at the latter vector gives absolute inner product one, hence the vectors differ by a sign. The same argument identifies $G(y)$ up to sign with $\sqrt{a_1}z_{({\bf 1}/\sqrt{a_1},y)}$.

The transition identity makes the $F_i(y)$ orthonormal and gives $\langle G(y),F_i(y)\rangle^2=1$. Since each scalar is quadratic in each remaining argument, the sign lemma allows a single sign choice for each map $F_i$ on the entire product of unit spheres. With those signs fixed, the orthogonal projection of $G(y)$ onto their span is $\sum_i F_i(y)$, whose squared norm equals $\|G(y)\|^2=a_1$. Thus $G(y)=\sum_i F_i(y)$. The nonnegative-orthant and parallelogram argument now applies to $\sum_i u_i F_i(y)$. Homogeneity extends the identities to arbitrary prefix tuples, with both sides zero if any factor is zero.

See [the induction on the list](../Lean/TensorFrontiers/TR19/Reduction/Choose.lean#L27) and [the extension from nonnegative inputs](../Lean/TensorFrontiers/TR19/Reduction/Line.lean#L89).

## The cochain calculation in Theorem 8.1

All additions in this argument are modulo two. On dimension zero let $V_0=1$ at a tuple of singletons. A cell with an empty list contributes zero. For $j>0$ use the cochain $V_j=\delta(\sigma_j V_{j-1})$ on dimension $j$. In the boundary of a cell every double deletion appears twice, so $\delta^2=0$. Also $\delta V_0$ vanishes on edges because they have two endpoints. Thus $\delta V_{j-1}=0$ in dimension $j$ in every induction step.

For a nonzero vector $x$, negation preserves the first index of maximal absolute coordinate and reverses its sign. The bit $u(x)$ therefore satisfies $u(-x)=1+u(x)$. The [Lean choice](../Lean/TensorFrontiers/TR19/Hopf/Signs.lean#L38) uses a fixed maximizer selected from the absolute-value vector. The selection is identical for $x$ and $-x$, which is the property used below. If $F_j$ vanishes at the first-vertex tuple, the tie bit $\sum_i a_{ji}u(x_i)$ changes by $a_{ji}$ under reflection $A_i$. At nonzero values the transformation rule for $F_j$ gives the same change. Reflections commute with deletions. Assuming $V_{j-1}$ invariant gives, on dimension $j$,

$$
A_i^*V_j+V_j
=\delta\big((\sigma_j+a_{ji})V_{j-1}+\sigma_jV_{j-1}\big)
=a_{ji}\delta V_{j-1}=0 .
$$

Terms with an empty factor vanish before this computation uses any sign. For a product of the hemisphere chains, boundary in factor $i$ with $b_i>0$ gives a chain and its reflection. Evaluating $\sigma_j V_{j-1}$ on each such pair of cells $C,A_i C$ gives

$$
\sigma_j(C)V_{j-1}(C)+(\sigma_j(C)+a_{ji})V_{j-1}(C)
=a_{ji}V_{j-1}(C).
$$

The other factors are unchanged. At $b_i=0$ the deleted singleton gives an empty list. Summing over $i$ yields the coefficient recurrence of Section 8. If $F_h$ has a strict constant sign throughout the vertices of a top cell, then on each $h$-dimensional subcell the constant sign bit factors out of the boundary sum. This makes $V_h$ vanish there. Inductively every evaluation contributing to $V_p$ on that top cell vanishes. This contradicts a coefficient of one.

The [tie rule](../Lean/TensorFrontiers/TR19/Hopf/Many/Sphere.lean#L47), [reflected terms](../Lean/TensorFrontiers/TR19/Hopf/Many/Step.lean#L125), [product boundary](../Lean/TensorFrontiers/TR19/Hopf/Many/Boundary.lean#L78) and [recurrence](../Lean/TensorFrontiers/TR19/Hopf/Many/Count.lean) are separate Lean lemmas.

## The two induction parameters in Section 15.2

Use the cost convention of the paper. Suppose there are at most $b$ rows, each of degree at most $b$ and with coefficient costs at most $b$. Differentiating a row multiplies a coefficient by an integer at most $b$. After $t\le b$ differentiations the cost is at most $b+t\le2b$. One pseudo-remainder step uses two products and their difference. For the pseudo-remainder $r(P,g)$ the pivot $P$ is the initial dividend. If $g$ is constant, the remainder is set to zero. Otherwise the current coefficient bound also dominates the coefficients of the divisor $g$, so the cost rises by at most two per step. There are at most $b$ steps because the divisor has positive degree and each step strictly reduces the degree of the dividend. Thus $3b$ bounds the coefficient costs in a division. The child contains at most $b+1+H(b)$ rows before padding. These are the estimates for $R$ and $J$.

For the inner induction fix any lower-level procedure whose output family has bound $f(b)$ for **every** input row bound $b$. With at most $k$ further pivot steps at the current degree, the output has bound $U_f(k,b)$. At zero steps or an empty layer one uses $f(b)$. Otherwise the head family has bound $H(b)$ and the pivot set is a subset of the rows, of size at most $b$. Each child has row bound $J(b)$ and at most $k-1$ further steps. Summing the size bounds over at most $b$ children and the heads also dominates the individual costs. This proves the maximum recurrence for $U_f$.

For the outer induction the assertion at $h$ bounds the output for every actual number of layers $j\le h$ and every row bound $b$. At $j=0$ take just the constant coefficients. At $j>0$ use the assertion at $h-1$ as the lower-level procedure, since $j-1\le h-1$. The current layer begins with at most $b$ possible pivots, so the inner induction applies with $f=D_{h-1}$ and $k=b$. Each new degree layer uses its own current row bound in this argument. A drop past one or more empty levels is included by quantifying over $j\le h$. Equivalently, $D_{h+1}\ge D_h$ follows from $D_1\ge D_0$ and the pointwise monotonicity of $U_f$ in $f$, proved by induction on $k$. Initial padding has row bound $A(b)$ and does not increase degree, giving $D_b(A(b))$.

See [the sweep](../Lean/TensorFrontiers/TR19/Effective/Projection/Sweep.lean) and [the induction over layers](../Lean/TensorFrontiers/TR19/Effective/Projection.lean).

## Use of the monograph and the companion Lean library

The [monograph](https://doi.org/10.5281/zenodo.25578336) is by Minrui Xu and Zemao Wang. Its v1 archive identifies revision M as [fe18309b](https://github.com/nuodeng33/open-math-lean-studies/tree/fe18309ba63388af480aa1ebd3190139ce9bdd05). The manuscript includes the mathematical arguments needed here. The Lean implementation directly reuses the following checked results. A reader can verify the imports and the uses separately.

| Question | Companion library at revision M | Call in TR-19 | Proof-dependency check |
| --- | --- | --- | --- |
| What does equality force on a binary plane? | Theorem 9.1, p. 190, [odd square classification](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition/Lean/StructureCompetition/BinaryMode/Global.lean#L56) and [exceptional slices](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition/Lean/StructureCompetition/BinaryMode/PartialComplex.lean#L23) | [Planes](../Lean/TensorFrontiers/TR19/Rigidity/Planes.lean#L102) and [axis](../Lean/TensorFrontiers/TR19/Rigidity/Axis.lean#L35) | [Odd square slice criterion](axioms.txt#L348) |
| Why do finite menus converge? | Proposition 7.1, p. 148, [finite approximation](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition/Lean/StructureCompetition/MenuError.lean#L198) | [Section 12](../Lean/TensorFrontiers/TR19/Menu/Infinite.lean#L70) | [Dictionary theorem](axioms.txt#L346) |
| How are signs lifted in the all-formats proof? | [Real projection library](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition/Lean/StructureCompetition/RealProjection/Transfer.lean#L59) | [Sign transfer](../Lean/TensorFrontiers/Exact/Remainder.lean#L128) | [Coordinate statement](axioms.txt#L319) |

The third row refers to a lemma in the companion code. The two printed results have different roles. The odd square argument uses the equality structure, with no need for the classification of local minima. The finite-menu limit enters the approximation theorem in Section 12.

The source tree identifier for the library directory is identical at revision M and at the pinned TR-19 proof revision. The following commands print the same Git tree ID in a clone containing both commits.

~~~sh
git rev-parse fe18309ba63388af480aa1ebd3190139ce9bdd05:StructureCompetition/Lean/StructureCompetition
git rev-parse 92d1e60703e638c4e5b4d7116225c2938e44863c:StructureCompetition/Lean/StructureCompetition
~~~

The [full verification guide](README.md) explains how to reproduce the Lean 4.37.1 proof and its axiom and dependency checks. The [Clopen package](../Publication/Clopen/README.md) imports only the dependencies of its declared endpoints.

OpenAI models assisted with the proofs, writing, code and checks. These notes accompany v1 and leave its text and proof sources unchanged.
