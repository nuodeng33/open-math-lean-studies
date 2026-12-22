# Structure choice under continuous changes of a computation

**Status.** Classical proofs for continuous semialgebraic systems. The choice of
which intermediate objects constitute an effective computation is part of the
model. The results specify precisely which changes of presentation preserve
all the errors below. No conjecture about polynomial evaluation enters here.

## 1. Two optimizations and a modeling problem

Use a finite dimensional real normed output space $X$, a nonempty compact test
set $K$, and a nonempty family of nonempty attainable sets $S_h$. Put
$B_h=\overline{S_h}$, $L=\overline{\bigcup_h S_h}$ and
$e_h(x)=\operatorname{dist}(x,B_h)$. For $j\ge1$ let

$$
 W_j=\inf_{1\le |T|\le j}\max_{x\in K}\min_{h\in T} e_h(x),
 \qquad W_\infty=\max_{x\in K}\operatorname{dist}(x,L).
$$

Here $T$ is a finite menu chosen before seeing the target. Its member may be
chosen afterwards. All parameters within that member are free. In the notation of
the original question $E_{\rm fixed}=W_1$, $E_{\rm adaptive}=W_\infty$,
$\Gamma=W_1-W_\infty$. Distances and their pointwise infimum are
1-Lipschitz, so the maxima exist. Even for infinitely many strategies
$W_j\downarrow W_\infty$ by a finite subcover of the open sets
$e_h<W_\infty+\epsilon$ on $K$. Attainment of the infimum is separate.
For $K=[0,1]$, $B_i=[0,1-1/i]$ one has $W_1=0$ without a covering member.

For a finite family $W_j\le t$ precisely when the closed
$t$-neighborhoods of at most $j$ members cover $K$. In particular $W_\infty=0<W_1$ iff $K\subset L$
and no closed member $B_h$ contains $K$. Deleting member $h$ breaks an exact cover in
closure iff it has a private target, necessarily with a relatively open
neighborhood missed by all others. The inclusion-maximal distinct $B_h$
suffice for every $W_j$. They need not all have private targets.

An arbitrary strategy split can manufacture an advantage. The single identity
map on the line has zero gap. On the two-point unit sphere a partition at zero
into two half-lines gives gap one. In the other direction the union is always
a single unconstrained strategy if arbitrary pooling is allowed. This rules out
recovering the effect of every such split from the closed attainable set.

## 2. The computation and the allowed changes

Take a nonempty semialgebraic space $P$ of effective intermediate data with its
relative topology and a continuous semialgebraic output map $f:P\to X$.
Let $L=\overline{f(P)}$. A point is open for $f$ if **every** neighborhood
of the point maps onto a relative neighborhood of its value in $L$. Write

$$
 O_f=\{p:f\text{ is open at }p\},\qquad R_f=\operatorname{int}_P O_f.
$$

Equivalently $R_f$ is the largest open part of $P$ on which the map to $L$
is open. This follows by testing open neighborhoods inside that part. In
particular the condition is local in the computation. It makes no choice of
rank minor or sign convention. It allows singular points such as zero for
$t\mapsto t^3$. Relative openness matters when the budget limits the dimension
of $L$.

A continuously adjustable strategy here means that its data can be joined
within $R_f$. This requires the ability to fit nearby attainable targets through
nearby computations throughout a deformation, robustly with respect to the
intermediate data. It does not demand a continuous inverse on a whole output
domain, continuous dependence of the chosen strategy on the target, or a
deformation holding the output fixed. Those would be different questions.

**Theorem 1 (maximal strategies).** There are finitely many connected components
$C$ of $R_f$. They are path connected and open in $P$. Their closed outputs
$B_C=\overline{f(C)}$ cover $L$. For any family of strategies confined to these
continuous changes, even with infinitely many members, the error at every
finite menu size is at least the error for the components. If the family still
has dense union in $L$, its advantage over fixing one member is at least the
component advantage. Both bounds are attained by the components themselves.

**Proof.** The pointwise definition uses only quantifiers over points and
positive radii in auxiliary Euclidean metrics, so both loci are semialgebraic. Semialgebraic spaces are
locally path connected with finitely many components. Apply
[Hardt triviality, Theorem 2.18](https://arxiv.org/pdf/1102.4050#page=10)
to the map onto $f(P)$. Add $L\setminus f(P)$ to the resulting finite partition.
The union of relative interiors of its pieces in $L$ is dense open there.
Indeed each piece is a finite union of locally closed sets, and a locally
closed set away from its interior is nowhere dense. The added piece has
empty interior. Above every interior, the map is a product projection in
topological coordinates, hence its full preimage is contained in $R_f$.
Taking closures commutes with this **finite** union. This accounts for limits
of unbounded parameters as well. Finally every allowed strategy lies in a
component, and even adding outputs from the closure of that component cannot
help it beat using the full component. Enlarge each menu member accordingly.
The adaptive error is unchanged under the stated density condition. $\square$

This proves a sharp lower bound over all complete refinements compatible with
the stated ability to vary computations. It imposes no labels on a connected
open locus. The relative image topology can glue strategies even through
rank-deficient points. One may discard repeated or dominated closed outputs
after forming the components.

**Theorem 2 (presentation invariance).** Let $q:P'\to P$ be a continuous,
open, onto semialgebraic map. Then

$$
 O_{f q}=q^{-1}O_f,\qquad R_{f q}=q^{-1}R_f.
$$

The new finite menu errors can only increase and the adaptive error stays
fixed. All errors and the distinct component outputs agree if each connected
component above each $C$ maps onto $C$. This last condition holds if the
fibers are connected, if $q$ is proper, or if $q$ is a covering map.

**Proof.** Openness of $q$ sends every source neighborhood onto a neighborhood.
For the reverse implication use inverse images of neighborhoods. Openness
also commutes with taking interior of inverse images in the displayed formula.
Components upstairs map into components downstairs. With connected fibers a
separation above a connected base would map to a partition into disjoint
nonempty open sets. In the proper case the restriction above $C$ remains
proper and is closed there, as can also be seen by lifting a convergent
sequence and using compactness over the sequence and its limit. The upstairs
components are relatively open and closed, hence map onto $C$. For a covering
use path lifting. The claims about errors follow by replacing each member
by its image-containing downstairs member and, in the surjective case,
lifting members individually. $\square$

This includes homeomorphic reparameterizations, continuous invertible register
basis changes with continuous inverse, deletion of passive factors in a
product, and quotienting a finite symmetry group that leaves the output
fixed. For the last assertion saturation of open sets is open and the finite
quotient is proper (a finite closed quotient with compact fibers). Examples
include exchanging the two inputs of a commutative product or permuting identical
slots. Composition preserves equality of closed-output families. An output
coordinate change preserves numerical errors when it transports the metric and
test set too.

Open surjectivity alone does not suffice. Project the disjoint union of
$(-\infty,1/2)$ and $(-1/2,\infty)$ to the line, then apply the identity.
On $\{-1,1\}$ the fixed error jumps from zero to $1/2$. Nor is general
dead-code elimination automatically harmless if the extra computation has
branch-dependent domains. A discontinuous choice of representatives can
destroy paths. These tests explain why the topology of **effective** data
and the allowed maps between presentations must be specified.

## 3. Norms and perturbations

**Theorem 3 (which strict advantages survive every norm).** Suppose the
$B_h$ are finitely many closed cones in $X\ne0$ containing zero, invariant
under nonnegative dilations. Test on the unit sphere of each norm. For every
fixed integer $j\ge1$ the following are equivalent.

1. $W_j>W_\infty$ for every norm.
2. The cones jointly cover $X$ and no $j$ cover $X$.

**Proof.** Sufficiency follows by homogeneity, closedness and finiteness.
Suppose the union misses $u\ne0$. In a splitting $X=\mathbb Ru\oplus V$
with any norm on $V$, choose $M>0$ so every $tu+v$ in the union with
$t>0$ satisfies $t\le M\|v\|_V$. Otherwise rescale by $1/t$ and use
closedness at $u$. For the norm $N(tu+v)=|t|+M\|v\|_V$ the unit target $u$
is at distance at least one from every cone, also for $t\le0$.
All errors are exactly one since zero is available. If the union covers
and $j$ suffice, both errors are zero. $\square$

There is an important boundary to the converse. If all the cones are
centrally symmetric and the norm is differentiable off zero, then
$W_\infty<1$ iff the union spans $X$. Indeed a norming derivative at any
unit vector is nonzero on some attainable vector of the appropriate sign
when the union spans. Moving a little along that vector decreases the
distance. Compactness makes the worst error strictly less than one. If
there is a common annihilator, normalize it to dual norm one and take a
unit point where it equals one. The same argument works for any subfamily.
Consequently if the union spans and no $j$ members span, the advantage at
size $j$ is strict for every smooth norm, even for a union of a basis of
lines. The nonsmooth choice in the proof really can be necessary.

For example the two coordinate axes in the plane have a strict gap
$1-1/\sqrt2$ in Euclidean norm and zero gap in maximum norm. For comparable
norms $c\|x\|\le N(x)\le C\|x\|$ all the conic errors change by factors
between $c/C$ and $C/c$, by taking distance divided by target norm.
Thus strictness is stable under sufficiently close norms, even if it fails
for more distant ones. For a strong gap each particular norm has positive
gap. The theorem does not give a uniform positive lower bound as $C/c$ grows.

For general systems, matching the closed outputs in both directions to
Hausdorff distance $\eta$ and the test sets to distance $\delta$ changes
every $W_j$, including the adaptive limit, by at most $\eta+\delta$.
Use the triangle inequality on each member and transfer menus in each
direction. Uniform distance-function error on the two test sets suffices
in place of the global Hausdorff condition. For cones on a fixed unit sphere
one may compare truncations to the radius-two ball since a better approximant
than zero lies there. The gap changes by at most twice the bound.

Coefficient perturbations need not preserve the components even with proper
polynomial maps and bounded inverse images of compact sets uniformly in the
perturbation. Take $P=X=\mathbb R$ and $f_a(t)=t^3-at$ on the test sphere
$\{-1,1\}$. At $a=0$ one strategy suffices. For $0<a<1$ the two strict
turning points leave three open intervals. With
$b=2(a/3)^{3/2}$ the closed outputs are $(-\infty,b]$, $[-b,b]$ and
$[-b,\infty)$. The adaptive error stays zero and the fixed error becomes
$1-b$. In particular even proper surjective polynomial maps on the same
irreducible real source with the same attainable set can have different
intrinsic advantages under this rule.

## 4. Where the complexity lies

For semialgebraic test sets and norms, a finite list of closed semialgebraic
outputs has only finitely many membership patterns at any tolerance. The
minimum menu problem hits each realized pattern. This observation alone offers
no efficient way to list them. The matrix computations in this directory use
a spectral reduction and an ordered path problem. No general complexity
bound for computing components or a continuous selector is implied.
