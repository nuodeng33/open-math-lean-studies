# Curvature and unbounded inverse data at a true gap

Use the original same-degree real problem at $(m,n)=(6,32),(7,44),(8,56)$.
Work on the monic centered coefficient space $B$ of dimension $N=n-1$,
including all its low entries. Let $K$ be the closure of the joint
image of all programs at this budget. Consider a smooth separating
wall of a [typical-cost gap](TYPICAL-COST.md). Locally $K$ is on
one side, with interior on that side and an open gap on the other.
We work on semialgebraic smooth patches transverse to the cubic
direction. If an extra typical cost occurs, there are such patches
by [the cubic-line projection argument](HEAD-CORRECTIONS.md#3-one-fixed-comparison-realizing-the-entire-joint-typical-set).

Write $\psi\ge0$ on the cheap side with $\psi=0$ on the wall,
$k=d\psi\ne0$, $k_3=k(X^3)\ne0$. Use a smooth local defining
function. Put $\mathrm{II}=-D^2\psi$ restricted to the tangent
space. Thus a curve in the wall has $k(Y'')=\mathrm{II}(Y',Y')$.

## 1. Two restrictions on every such wall

A general point $Y$ on the patch is approached by programs of
at least one dominant history. Indeed one may approach from open
sets on the cheap side, avoiding the nowhere dense closures
of the finitely many nondominant histories. For each dominant
history approaching $Y$, normalize the last operands $F,G$
to be monic with zero constants. Write
$$
 Y'=FG+w,\qquad F,G,w\in W,\qquad \dim W=m+1 ,
$$
where $W$ is the space **before** the last gate and $Y'$ is
an approaching output. The degrees of $F,G$ are $a,b$, $a\ge b$.
This normalization is legitimate by the last-edge data of §2.
The following assertions hold after deleting a set of dimension
at most $N-2$ on the wall. They are simultaneous over the
approaching histories, which may use different inverses.

**Bounded last operands.** Suppose $F,G$ have finite limits along
a subsequence, using the same letters for the limits. The earlier
weights may diverge. For limiting spaces $W$ and
$$
 U=\lim\{p\in W_{\rm seq}:\deg p<a,\ p(0)=0\},\qquad
 V=\lim\{p\in W_{\rm seq}:\deg p<b,\ p(0)=0\}
$$
take a further subsequence on the Grassmannians. For $u\in U$,
$v\in V$, $w_1\in W$, the vector $p=uG+Fv+w_1$ is tangent. There
is a single real linear form $\lambda$ on these three lists
such that
$$
                 \mathrm{II}(p,p)=2k(uv)-\lambda(u,v,w_1)^2 .       \tag{1}
$$
In particular if the rectangular pairing $k(uv)$ has rank $r$,
the positive and negative indices of the wall are at least
$r-1$ and $r$, respectively. The same bounds hold on its tangent
directions of degree at most
$\max(\max\deg W_{\rm seq},\ b+\max\deg U_{\rm seq},\
 a+\max\deg V_{\rm seq})$. Always $r\ge2$. Even just the four
changes of the two operands by $X,X^2$ force both signs of
curvature, in directions of degree at most $a+2$.
For limits on a stratum of dimension $N-1$ in §3, $\lambda=0$.

**Unbounded last operands.** If either normalized operand is
unbounded along an approaching sequence, a whole affine plane
through $Y$ is in $K$, and a neighborhood of $Y$ in that plane
is in the wall. Its dimension is at least
$$
 \begin{array}{c|rrr} n&32&44&56\\\hline
       \text{dimension}&10&13&12 .
 \end{array}                                                       \tag{2}
$$
The restriction of $\mathrm{II}$ to that plane vanishes. The
claim does not put the plane in the radical of the full form.
A point can have different sequences. The conclusions then apply
to each relevant type of sequence.

Thus a hypothetical gap boundary at any of the three budgets
cannot simply be taken to be an elliptic cap after removing the
four low directions at 32 and 44, or the three free directions
at 56. In the finite case it has saddle directions. In the
other case it contains flat pieces of positive dimension even
after the indicated removal. These obstructions apply to generic
smooth separating patches. Intersections of patches, singular
strata and unbounded gap components are not thereby excluded.

## 2. Dimension of the incidence used here

Use the [complete boundary lists through seven](SYNTHESIS.md)
and [the eight-product list](EIGHT-FLAGS.md). At each of the
36 histories the last price of [the degree recurrence](BELLMAN.md)
is precisely the number of free entries of the monic operands
below their heads and above constants. With $D$ the positive
pivots of $W$, write $I=\{d\in D:d<a\}$, $J=\{d\in D:d<b\}$.
The last price is $|I|+|J|$. The final edge satisfies
$$
 a+b=n,\qquad \max D<n-1,\qquad b\ge8,\qquad
 \max I+b,\ \max J+a\le n-2 .
$$
In particular there need not be an assumption $\max D=a$.
All these assertions and the counts below are checked directly
by [terminal_walls.py](terminal_walls.py).

Let $\mathcal I$ consist of the tuples
$(W,U,V,F,G,Y')$ for this history, with $U,V$ the two spaces
before taking limits. This is a semialgebraic incidence. The
prefix and its lower subspaces have dimension at most the sum
of the earlier prices. For monic output the additional data
cost at most $|I|+|J|+m+1$. By zero slack this totals $n$.
This counts the operands themselves and the old readout, without
recording extraneous choices of raw coefficients. Centering
reduces the dimension bound to $N$. Indeed the monic incidence
before centering is a product with the translation parameter.
After translating remove the new constants from both operands
and absorb the change in the old readout. This is reversible
by the opposite translation. Degree flags and the spaces of
lower operands with constants removed transform accordingly.

## 3. The finite part, including earlier escapes

Take the closure of $\mathcal I$ with Grassmannian coordinates
for the three spaces and ordinary affine coordinates for the
polynomials. In this finite part $Y-FG\in W$ by closedness of
membership. Every tuple admits the full variations
$$
 (F,G,Y)\longmapsto (F+u,G+v,Y+uG+Fv+uv+w_1) .                      \tag{3}
$$
For actual data this follows from the gate and readout. In the
closure approximate the chosen vectors by vectors of the moving
spaces, for example by orthogonal projection. The same statement
holds for every real multiple of every variation.

There is a smooth semialgebraic stratification of this part
retaining all these directions on each stratum. Indeed use local
frames of $U,V,W$ from finitely many Grassmannian charts. Split
off the projections of $F$ onto $U$, $G$ onto $V$, and the whole
of $Y-FG$ onto $W$. By (3) the part in each chart is the product
of its remaining data with the three full coordinate lists. Take
smooth pieces of the remaining data only and multiply back.
In particular no earlier divergence costs an extra hypothesis.

On each resulting smooth piece $M$, projection to output lands
in $K$. At a point mapping to the wall the function $\psi$
of this projection has a local minimum zero. Its differential
vanishes and its Hessian is positive semidefinite. Stratify the
preimage of the wall inside $M$ into smooth pieces as well.
At every point of a piece of dimension at least $N-1$ this
Hessian has rank at most one. In fact the function is zero on
that piece and $\dim M\le N$, so all tangent vectors to it lie
in the radical. The lower-dimensional pieces project to a set
of dimension at most $N-2$, which we discard. These dimension
arguments only need finite smooth semialgebraic decompositions,
with no transversality assumption on a parameterization.

On (3) the restricted Hessian is
$2k(uv)-\mathrm{II}(p,p)$. A positive semidefinite form of rank
at most one is a square. This proves (1). The form $2k(uv)$
has indices $(r,r)$, and subtracting one square costs at most
one positive direction. Lower bounds on the indices of a pullback
are lower bounds for the original form as well. Both $U,V$
contain $X,X^2$, and the matrix on those two lists is
$$
                  \begin{pmatrix}0&k_3\\ k_3&k_4\end{pmatrix},
$$
since $X^2$ is an old readout. This gives the claimed universal
rank test, independently of the quartic slope.

## 4. A plane in an escaping wall

Compactify the joint affine pair $(F,G)$ projectively and take
the real graph closure with the three Grassmannians retained and
the output affine. The subset at infinity has dimension at most
$N-1$ by the semialgebraic frontier bound. Call its projection
to output $Z_\infty$. It is contained in $K$. Near a general
point on the wall belonging to $Z_\infty$, this projection is
locally contained in the wall. Indeed the closure of
$Z_\infty$ off the wall meets the open wall patch in dimension
at most $N-2$, again by the frontier bound, working locally
in the open neighborhood where the patch is relatively closed.
Discard this smaller set.

Pass to a subsequence where one operand tends to infinity in
norm. If this is $F$, keep $F$ itself fixed in each program and
vary $G$ and the readout. At that program the output plane has
direction $W+FV$. Its dimension is at least
$$
                    m+1+\#\{d\in J:a+d\notin D\}
$$
by distinct leading powers. If it is $G$, use $W+GU$ and the
bound $m+1+\#\{d\in I:b+d\notin D\}$. Take a convergent subsequence
of these direction spaces at fixed dimension. Every vector
in the limit is a limit of actual direction vectors. Adding
such vectors to the outputs leaves the chosen divergent operand
unchanged even if the coefficients in the variations diverge.
Thus the whole limiting plane belongs to $Z_\infty$, proving
(2) and its local wall assertion. This use of a fixed divergent
operand is why a dimension bound on the image of a single
bounded chart would not suffice.

## 5. The horizontal fold, collision and escaping input at 44

More precise bounds hold at general real points of three specific
irreducible hypersurfaces. Here work modulo the four free centered
slots $0,1,2,4$, giving dimension 39. On the horizontal fold image of
[the readout critical divisor](CRITICAL-WALLS.md), the second form
is nondegenerate on its 38-dimensional tangent space. Each index
is at least nine, and one is at least ten. On the
[collision](COLLISION.md) and the [$X$-escape](SIGNATURE.md)
hypersurfaces both indices are at least ten and the second form
is again nondegenerate. These are properties of hypersurfaces,
whether exposed or covered by other programs.

To see the lower bounds, write $Y=FG+w$ as in CUBIC-LINE with
$w$ in the four-product space $V_4=\langle1,X,X^2,X^4,H,T\rangle$.
In all three parameterizations one may move the two readouts on
$T,H$, all six shifts of $F$ by $V_4$, the coefficient of the
degree-20 direction in $F$, and the constant shift of $G$.
These ten directions are independent. Their second variations
are zero or old readouts or a multiple of the degree-20
direction, all killed by the normal. Thus the scalar second
derivative, composed with the fixed normal, contains a totally
isotropic ten-space. On the two boundary charts restrict first
to the 38-dimensional parameter hyperplane of transverse variable
zero. That restriction gives the second form of the wall in
these coordinates. At the horizontal fold use instead all 39
variables. The kernel of the first differential is one-dimensional
and nonisotropic for the scalar second derivative. The tangent
of the critical divisor is its orthogonal complement, by the
adjugate derivative of the determinant. Restriction removes
one sign. Nondegeneracy in the three cases now gives the bounds.

[The packed series calculation](wall_hessians.py) verifies
nondegeneracy. Use the sample of CRITICAL-WALLS §5 at the horizontal
fold and the samples of COLLISION and SIGNATURE on their boundaries.
The source indices are $0,\ldots,38$, deleting index 23 only at
the two boundaries. With normals as in those papers the Hessian
determinants modulo 1009 are respectively $152,346,722$.
The checked horizontal point has nonzero derivative of the
Jacobian determinant in the $H$ readout. It lifts at that simple
root in characteristic zero as in CRITICAL-WALLS. On the boundary
charts these are ordinary nonzero rational minors. The calculations
use powers $X^{i+48j}$ for coefficient index $i$ and order $j$ in
a perturbation, with $i\le44$, so there is no carry. A reciprocal
in the $X$-escape chart uses its series through order two.
[Replay at all budgets](terminal-walls-replay.txt).

The proofs give necessary geometry for a putative open gap.
Neither a fold nor a limiting plane by itself verifies that the
opposite side lacks regular programs from other spaces.
