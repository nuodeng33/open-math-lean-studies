# TR-19 geometry and small formats

Independent AI source review, 26 December 2026

I found no material gap in the XOR equalities for all 84 nondecreasing triples and 206 of the 210 nondecreasing quadruples with sides from 2 through 8. `Xor.table` leaves XOR optimality undecided for the other four. TR-19 asks for all formats, so the general answer needs a separate argument.

I matched all 274 files to `sources.sha256`, whose SHA-256 was `f8d455fcc0bb079cfb389360cc78511be1a98fa9aa7e73ec47d0028cec7bf5cb`. I reviewed the Lean sources against the supplied TR-19 statement and ran independent Python checks. I did not build Lean, replay proof terms, evaluate the general root algorithm or assess novelty.

## Counts and bounds

`Model` uses the absolute real contraction on products of Euclidean unit spheres. By scaling and attainment, $M=1/\tau^2$ is the maximum squared Frobenius norm on the spectral unit ball. Let $Q$ count zero-based tuples with XOR zero. The scalar component of right-nested octonion multiplication gives $Q\le M$. I checked all 4,096 basis polarization identities from the sign mask and compared the entry recurrence with direct signed products for all $8(8^3+8^4)=36{,}864$ combinations of basis tuple and output coordinate.

Slicing $(a,b,c,d)$ gives $M\le U=aQ(b,c,d)$ by the triple formula. Direct enumeration agreed with the eight-bin recurrence throughout. There were 200 matches $Q=U$ and the ten strict comparisons below.

| Format | $Q$ | $U$ | Improved upper bound on $M$ |
|---|---|---|---|
| 2 × 3 × 5 × 7 | 29 | 30 | 29 |
| 3 × 3 × 5 × 6 | 41 | 42 | 41 |
| 3 × 3 × 5 × 7 | 43 | 45 | 43 |
| 3 × 3 × 6 × 6 | 46 | 48 | 46 |
| 3 × 3 × 6 × 7 | 50 | 51 | 50 |
| 5 × 5 × 5 × 5 | 89 | 95 | — |
| 5 × 5 × 5 × 6 | 101 | 105 | — |
| 5 × 5 × 5 × 7 | 113 | 115 | — |
| 5 × 5 × 6 × 6 | 118 | 120 | — |
| 5 × 5 × 6 × 7 | 134 | 135 | 134 |

## Geometric checks

In `Hopf.Many.zero_property`, the mod-two deletion operators commute across factors and square to zero. Empty factors contribute zero at the exponent boundary. Input orientations enforce the reflection laws even at scalar zeros. A nowhere-zero map on the compact shells would have a coordinate of constant nonzero sign on each sufficiently fine cell. This annihilates the product cochain, contradicting the odd coefficient. The applications use homogeneity to normalize the nonzero vectors.

Independent integer expansions gave 105 and 345 for the plane and double-kernel tests, 1 for the four-factor Pfaffian test, and 1,125 and 2,205 for the five-factor tests. The nine-factor coefficient at $(4,1,2,3,4,5,5,5,5)$ was 12,641,265. Modulo two, extracting $Z_i^5$ from $(X+Y_i+Z_i)^7$ leaves $X^2+Y_i^2$ in each block, alongside the six dot-product factors.

For triples I found 59 dimension bounds, 19 single-kernel parity bounds and six exceptions. With five rows, an everywhere nonzero Pfaffian column on the parameter sphere would produce an odd nonvanishing map $S^3\to\mathbb R^3$, contradicting Borsuk–Ulam. A zero column supplies the required isotropic hyperplane. With six rows, ordering orthogonal slices transfers each pencil bound to its endpoint indices. This prevents double counting even when the search intervals overlap. Two orthogonal kernel directions give the additional loss from the fifth slice onward.

## The six sharper four-mode bounds

- For $(a,3,5,7)$ every first-mode plane contains a unit direction giving mass at most 14 after contraction. At most one squared singular value of the first flattening can exceed 14.
- The five- and nine-factor tests each produce a common first vector and impose orthogonality only among second vectors. For tails $(3,5,6)$, $(3,6,7)$ and $(5,6,7)$ the selected slice bounds improve from 14, 17 and 27 to 13, 16 and 26 respectively.
- Each $6\times p$ block $A$ acts by $x\mapsto A^\top x$. Each selected pair $A,B$ shares a row or column in the array. Varying one input therefore controls the whole pencil. I verified that the square of the Pfaffian cubic equals the generic skew determinant by exact polynomial expansion. Singularity of $AB^\top-BA^\top$ gives an isotropic subspace $W\subseteq\mathbb R^6$ of dimension at least four. On $W$, `Five.diagonal_rows` gives proportional coordinate functionals in an orthonormal basis of the first map’s range. The first map vanishes in the remaining output coordinates. Thus the pencil inequality limits the combined squared norm to one per output coordinate. The pair contributes at most $p$ on $W$ and $2(6-\dim W)\le4$ on $W^\perp$. Four disjoint pairs and one unused block give $4(p+4)+6$, independently recovering 50 for $p=7$.

## Dependency check

Local imports were acyclic. The triple bounds and XOR witness precede the six improvements, which precede dispatch. My Python translation of dispatch gave 175 quick answers, 25 matching XOR extensions, six special values and precisely the four expected misses.

A minor comment in `FourPfaffian/Cubic.lean` says “first four coordinates” above `common`. The witness $(0,z)$ uses the last four. The theorem only needs a nonzero common solution.
