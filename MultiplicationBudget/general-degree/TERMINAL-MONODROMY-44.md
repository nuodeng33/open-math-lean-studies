# Terminal recovery and the full seven-gate monodromy at 44

Use the centered monic polar map of [CUBIC-LINE (2),(3)](CUBIC-LINE.md) modulo
$E=\langle1,X,X^2,X^4\rangle$. There are 39 output coordinates
$I=(3,5,6,\ldots,42)$ and 39 source coordinates $z_0,\ldots,z_{38}$.
The final pair is $(t,s)=(z_{37},z_{38})$ on $(T,H)$.
Write $V=E+\langle H,T\rangle$ and $Y=FG+sH+tT\bmod E$.
By [FOLD-PLANE-44](FOLD-PLANE-44.md), at a general horizontal
critical value all finite critical preimages give the same $V$ and
the same $F,G$. Section 1 gives an independent check of the terminal
step using the critical curve directly.

Let $m$ be the number of **unlabelled** geometric inverses of a
general target. The following groups are over the complex function
field of the target. The unlabelled group is $S_m$. The fully
ordered and polar groups are both the full wreath product
$$
             D_8\wr S_m=(D_8)^m\rtimes S_m,
             \qquad D_8=(C_2\times C_2)\rtimes C_2
$$
with $D_8$ of order eight. Their actions have degrees $8m$ and
$4m$, respectively. These groups persist geometrically on the
general affine line parallel to **every fixed nonzero direction**
in the 39 coordinates. In particular the common splitting field is
regular over every proper affine-linear projection of those outputs.
The usual distinction between geometric monodromy and real coverage
is essential.

Run [terminal_curve.py](terminal_curve.py) alongside [all_gcd.py](all_gcd.py)
with assertions enabled. The checks use the prime field of order 65537.
See [the replay](fold-plane-replay.txt).

## 1. A terminal test on one critical curve

Fix all source parameters except $s,t$ generally. By [CRITICAL-WALLS §3](CRITICAL-WALLS.md) the critical curve $\mathcal C$ in this plane is absolutely
irreducible of total degree five. For its ordinary fold points write
$k(s,t)$ for a target conormal. We claim
$$
   \{A\in V^2:k(s,t)(AV)=0\text{ generally on }\mathcal C\}
                  =\langle1,F,G\rangle.                          \tag{1}
$$
Here $V^2$ denotes the 17-dimensional linear span of products.
The inclusion from right to left follows by varying the readout
and each terminal shift independently in $V$.

Let $J$ be the reduced square Jacobian. Replace its column
$z_4=H_4$ by any fixed polynomial $P$ of degree at most 36, in
the retained coordinates. The resulting determinant is
$$
             k_4(s,t)P,\qquad k_4=(\operatorname{adj}J)_{4,*}.
$$
Its total degree in $s,t$ is at most **four**. Indeed the three
rows $42,41,39$ eliminate columns $d,e,H_3$ with a constant
nonsingular pivot block by the top equations. The inserted column
has zero in those rows. Among the eight original prefix columns
only four remain after the replacement and elimination. Each is
affine in $s,t$ and all other columns are independent of them.
On $\mathcal C$ the adjugate row is either zero or a conormal.
Thus for any $A$ on the left of (1), $k_4(s,t)(AV)$ vanishes
identically on the plane by the degree-five irreducibility.

It suffices to test three ordinary points of the plane, even away
from the critical curve. Use the vector $a$ returned by
vectors(1763) in all_gcd.py, and add $0,1,4$ respectively to
$z_{37}$. The determinants are $36923,65403,51605$. At each of
these points take the six rows $A\mapsto k_4(AB)$ for the six
basis elements $B$ of $V$, on the 21 pairwise products with
repetition. The resulting matrix has rank 14 modulo the prime.
For the ordered list $T,H,X^4,X^2,X,1$ and lexicographic pairs
the zero-based pivot columns are
$$
                    0,1,2,3,4,5,6,7,8,10,11,12,13,14.
$$
This lower bound holds generally by a nonzero minor. It leaves
dimension at most three in $V^2$, proving (1).

## 2. A single unlabelled fold orbit

The projection of the horizontal critical divisor onto all
nonreadout parameters is dominant. Thus all generic conditions
depending only on these parameters may be imposed simultaneously.
In particular $h\ne0$, the suffix differential in columns
$8,\ldots,38$ is injective, and the generic two-mark recovery of
PENCIL-44 applies. Indeed suffix injectivity holds on a dense open
set by invertibility of the full Jacobian somewhere and is independent
of $s,t$. The marking test uses the pencil modulo $V$.

Take two finite critical preimages of the same general critical
value. By [SEVEN-GENERIC-FIBER](SEVEN-GENERIC-FIBER.md) the only other critical divisor is
contracted. Both preimages are ordinary horizontal folds. Their
restrictions to the critical locus are locally invertible onto
the same smooth wall germ. Keeping the first shape fixed, vary
its readouts on a small arc of $\mathcal C$ and follow the
second critical preimage along that arc. By FOLD-PLANE-44 its
$V$ remains the same. At $h\ne0$ the prefix is recovered from
$V$ as in SHARED-PREFIX. The varying output has derivative in
$V$ modulo $E$. In the second preimage that derivative is already
given by varying its two readouts only. Injectivity on the suffix
therefore keeps all its other parameters fixed. The argument may
be made on the general open set and then continued on the germ.

Consequently the second fixed $F',G'$ satisfy the left side of
(1) on an arc, hence generally by irreducibility. Monicity and
degrees now give
$$
                  F'=F+\lambda G+\mu,\qquad G'=G+\nu .
$$
In $F'G'-FG\in V$ compare rows 40, 24 and 20 in that order.
This forces $\lambda=\nu=\mu=0$.

Here is a small independent test excluding both a third product
position and additional lifts of either position, including
possible degenerate competitors. Use $q_2$ for the square map of
PENCIL-44 §3 in the order $H,L,X^2,X$, and $\mu$ for its symmetric
polarization. The vectors in that note testing a monic $24$
factor of the pencil are the six coordinates of the square
of the input difference. As functions of $r=\ell+z_{24}$ they are
$$
    4q_2(N)+4\kappa q_2(K_0)+4r\mu(N,K_0)
                         +(r^2-4\kappa)q_2(R).
$$
This follows by expanding the pencil and completing the square
with its forced mean. In fact, writing $M=T+M_0$, the mean of the
two inputs modulo constants is $T+M_0+rR/2$. Independence of
the four cross coordinates in $V^2/V$ forces this mean.
Write $(p,a,b,c,d,e)$ for the six coordinates and
$(U,D_0,h)$ for the structure constants in
$$
   q_2(A,B,C,D)=(A^2,2AC,2AD,2BC-UB^2,2BD-D_0B^2,2CD-hB^2).
$$
Put $\delta=D_0a-Ub,\ Z=D_0c-Ud,\ W=bc-ad$. Every square must
satisfy both polynomial identities
$$
          R_1=pZ^2-W\delta=0,\qquad
          R_2=(2pe-ab)\delta+2hpW=0 .
$$
Direct substitution proves necessity even on $p\delta=0$.
The two polynomials have degree at most five since the degree-six
terms vanish by the square identity for $R$. On the polar family
each is divisible by $r^2-4\kappa$ since the two constructed
products occur at $r=\pm 2\sqrt{\kappa}$.

Choose $L=X^4$, $H=X^8+X^6+X^3$, giving $(U,D_0,h)=(1,0,1)$.
Set $M=T,\ R=H+L+X^2,\ N=H+X,\ K_0=L,\ \kappa=1$. The six-vector
becomes
$$
               (r^2,2(r^2-4),8,r^2-8,4r,-r^2),
$$
and
$$
 \begin{aligned}
 R_1&=16(r^2-4)(r^2-4r+8),\\
 R_2&=-16(r^2-4)(r^3-2r^2-8).
 \end{aligned}
$$
The remainder of the last cubic by the last quadratic is $-24$.
After division by the constructed quadratic, the two residuals
homogenized to degree three have no common point even at infinity,
since the second has nonzero cubic term. Also $p=4,\delta=-8$
at both positions. Thus on a nonempty shape open set the resultant
of the homogeneous residuals and the values of $p\delta$ at both
marks are nonzero. The horizontal critical divisor dominates the
shape space, so these are valid general-fold tests, regardless of
the output of the particular example.

Consequently every finite product class of the pencil occurs at
one of the two prescribed positions. The projective position at
infinity has degree 20 and cannot be a monic product of two
twelves. At either finite mark the only possible input differences
are determined by $A=\pm\sqrt p,\ C=a/(2A),\ D=b/(2A)$ and
$B/A=Z/\delta$. Both signs merely exchange the two inputs.
The residual readout is also fixed. Thus there is exactly one
unlabelled critical orbit over the general finite fold wall,
denoted $D_F$.

## 3. The three distinct covers

Let $K$ be the target field, $M$ the field of one unlabelled
inverse, $L$ the polar parameter field and $L_o=L(q)$,
$q^2=\kappa=z_{23}$. The variable $q$ here denotes the ordered
half-spacing parameter of CUBIC-LINE, independent of the final
readout $t$. The primitive-field result [INVERSE-JET](INVERSE-JET.md) gives
$[M:K]=m$ and $[L:M]=4$. Since $\kappa$ is a source indeterminate
in the rational field $L$, $[L_o:L]=2$. In particular $m\ge41$ by the 164-sheet lower
bound for the polar map in CUBIC-LINE §5.

In $L_o$, the two input half-differences are $N+qK_0$ and
$N-qK_0$, where $K_0$ denotes the polar polynomial named $K$ in
CUBIC-LINE. They have independent sign changes $a_+,a_-$. The
position exchange $b$ sends $q$ to $-q$ holding the entire polar
list fixed. These are automorphisms over $M$. The sign changes
commute, and conjugation by $b$ interchanges them. Their eight
distinct elements give the whole degree-eight Galois group over
$M$. In particular $L=L_o^{\langle b\rangle}$.

Over a separable closure of $K$, fix one ordered labelling above
each unlabelled sheet. All eight labellings in that block are then
indexed by the regular right action of $D_8$. Monodromy commutes
with it, so the ordered group is contained in the group of block
permutations and independent regular left translations, namely
$D_8\wr S_m$. The polar points are the four cosets of
$\langle b\rangle$ in each block. This is a faithful action of
$D_8$ because a reflection subgroup has trivial core. The polar
and ordered normal closures thus coincide. Their permutation
representations differ.

## 4. Inertia on the normal closure

One may take the finite normalization of the affine target in
the common normal closure. At a general point of a prime divisor
a small transverse punctured complex disk gives a generator of
inertia up to conjugacy. More explicitly, away from other branch
divisors its finite étale cover over the puncture is a union of
cyclic covers with local parameters satisfying $x=r^e$. Normalizing
across the puncture gives the same indices $e$. We compute on **all**
ordered sheets over the puncture. Their action is faithful, so this
determines inertia even when the original affine coordinates go
to infinity. The underlying affine chart need not be finite over
the disk.

**Finite fold.** CRITICAL-WALLS §4 excludes every ordered escape
at a general point of $D_F$. By §2 and the ordinary fold local
form the action on unlabelled inverses is one transposition, with
all other blocks fixed pointwise in the ordered cover. Indeed the
exchanges act freely at a general lift. The two moving blocks
are exchanged by an involution, conjugate by relabelling to a pure
block swap. The unlabelled, polar and ordered actions have
respectively one, four and eight two-cycles.

**Position collision $D$.** At its generic point the distinguished
polar inverse is analytic with $\kappa$ a simple transverse parameter
by [COLLISION](COLLISION.md). Use a section with the two limiting half-differences
both tending to $N$. All ordered lists obtained from this section
and $q=\sqrt\kappa$ are supplied by the eight exchanges. A meridian
changes the sign of $q$ with the polar list fixed, giving the
reflection $b$ in this block. COLLISION §§2–3 show that any escaping
ordered inverse must converge in this same polar chart after exchanges.
The chart is locally invertible at the boundary point. All remaining
ordered solutions stay in a compact subset of the ordered chart and
are regular by CRITICAL-WALLS. Therefore they are fixed pointwise.
The involution on the active block has no effect on its unlabelled
sheet, one transposition and two fixed points on its four polar
points, and four transpositions on its eight ordered points.

**Single escaping input $D_X$.** Use the analytic boundary chart
of [SIGNATURE §3](SIGNATURE.md) with transverse coordinate $\rho$ (called $\tau$
there) and nonzero spacing $\lambda=2z_{22}$. The two positions
are $-\lambda z_{24}$ and $\lambda(1-z_{24})$. They remain
distinct and single-valued. The second input half-difference is
$N$ and the first is
$$
                         X/\sqrt{\rho}+\sqrt{\rho}\,K_X.
$$
The compensating old term $X^2/\rho$ is single-valued. Thus one
meridian changes only the first sign, giving $a_+$ after choosing
the initial ordering. In particular the square root is essential
even though the continued point is at infinity in the original
coordinates. The boundary recovery and uniqueness in SIGNATURE
§3 and the same finite-competitor result of CRITICAL-WALLS again
exhaust all ordered sheets. Only this block moves. There are two
transpositions on the polar block and four on the ordered block.

In the two escaping cases the compactness and uniqueness statements
apply to complex sequences. To justify exhaustiveness one can
remove small ordered translates of the indicated boundary branch
over the punctured disk. Any further unbounded sequence would
recover, after exchange, a solution inside a removed neighborhood.
A bounded sequence including the inverse spacing in its recorded
data has a finite limiting ordered solution. Its inverse is analytic
through the disk by regularity. Repeated inputs are excluded on
these general divisors by their smaller dimension. These arguments
also distinguish the two escaping divisors. The escaping positions
coalesce on $D$ and remain distinct on $D_X$.

## 5. Group computation

By SEVEN-GENERIC-FIBER §5 the normal subgroup generated by the finite
fold inertia acts transitively on polar sheets. Its image on the
unlabelled sheets is transitive and generated by transpositions.
The transposition graph is therefore connected, and the unlabelled
group is $S_m$. Each of the other two inertia generators is supported
in a single block. Conjugate them into the same block by transitivity.
The two reflections are in distinct conjugacy classes within $D_8$.
One exchanges the positions and the other changes a single input
sign. Any two such representatives generate $D_8$, since their
product has order four. This gives the full kernel $D_8^m$ after
conjugation to all blocks. The resulting group is the full wreath
product. Since the upper bound also holds over the rational function
field over the rationals, the arithmetic group there is the same.

## 6. Every fixed nonzero direction and every proper linear projection

All three divisors $D_F,D,D_X$ are invariant under weighted
dilation. For the two escaping divisors this also follows from
their intrinsic collision and single-input descriptions. Their
irreducible equations may be taken weighted homogeneous.
Every component of the 39-entry conormal is generically nonzero
on each divisor. For $D_F$ this follows from SEVEN-GENERIC-FIBER
(1). For the other two use the regular boundary charts and the
adjugate row of source coordinate 23. At vectors(1764) with
$z_{23}=0$ we obtain

| Chart | Determinant | Product of the 39 adjugate entries |
|---|---:|---:|
| $D$ | 31908 | 22557 |
| $D_X$ | 36759 | 20448 |

The check for $D_X$ uses the Jacobian multiplied by $\lambda^2$.
It differentiates the polynomial numerator $\lambda\Phi$ of
degree at most eleven by twelve exact forward differences, then
applies the quotient rule. The common scaling is a unit at the
specified point. Nonzero minors at these boundary parameters
establish the generic assertion independently of smoothness of
a particular specialized target.

For a fixed nonzero vector $v$ the directional derivative of
each divisor equation is nonzero since its nonzero summands have
distinct weights since the output weights are distinct.
The general parallel line therefore meets every divisor
transversely, avoiding their proper exceptional loci. Over
the algebraic closure of the 38 independent parameters of the
parallel lines the new group is normal in the original group.
It contains all three indicated inertia elements up to conjugacy.
Indeed the corresponding valuations are trivial on the field
of line parameters since each divisor projects dominantly onto
that space. Their inertia acts trivially on the algebraic
constant extension. Equivalently use meridians of the simple
crossings on a general translated line. The normal closures of
these elements generate the full group by §5. Thus the geometric
group remains the same. Spreading out the geometrically integral
normal covering gives the same result for general numerical
complex translates, with the exceptional set allowed to depend
on $v$.

In particular the common splitting field is regular over the
field of coordinates modulo $v$. For a surjective affine-linear
projection to any smaller dimension, choose a nonzero direction
in its kernel and use transitivity of regular extensions. Extra
independent free readout coordinates may be restored. The same
line proof works for a general translate of any fixed nonconstant
polynomial path in the core, by the substitution
$Y=y+\gamma(T)$ as in JOINT-MONODROMY-15 §5. The substitution
is an automorphism after adjoining $T$, and the derivative along
the path remains a nonzero combination of terms of distinct
weights over $\mathbb C(T)$.

Consequently the first conclusion of [ALGEBRAIC-DESCENT](ALGEBRAIC-DESCENT.md) now allows
**all** upper inverse sheets simultaneously, including their
ordered labels, for every indicated affine projection. Any
finite Galois extension of the projected field is linearly
disjoint from the upper splitting field. In particular this
includes the full joint lower splitting field of the three
six-product maps. This proves a restriction on algebraic
descent, without deciding real coverage.

## 7. What changes across a real finite fold

At a general smooth real point of $D_F$ the unique critical
unlabelled block is fixed by conjugation. Its two product positions
and their inputs need not all be real. If they are, choose one
real order. The fold normal form gives exactly two real unlabelled
inverses from that block on one adjacent side and none on the
other. Indeed the ordered lifts are related by a free finite group,
and each is locally an ordinary real fold. Every other block
continues across a small ball by regularity and the absence of
escape. Its real type is locally constant. If the critical block
has no real ordering, it supplies no actual nearby program on either
side, since a sequence of real orderings would have a real limit.

Thus on a general real fold with a real ordering **and no other
regular genuinely real block**, the opposite side contains a
nonempty open subset of $H_7$. Remove the nowhere dense closures
of the nondominant histories and other exceptional images first.
Conversely a genuine regular competitor covers a whole neighborhood
and a gap cannot accumulate there. This distinction is necessary
because the true closure includes all exceptional programs too.
No lack of regular competitors has been proved at any fold here.
An endpoint reached solely through an escape need not be of this
finite kind.
