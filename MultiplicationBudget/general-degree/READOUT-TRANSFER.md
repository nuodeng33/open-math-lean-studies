# A dimension obstruction to carrying real readout directions between budgets

The [typical-cost question](TYPICAL-COST.md) asks about missing
open sets for complete real program images. We test a possible
propagation mechanism using nonlinear changes of target. In this
test the prefixes, spaces, real branches and coefficients may all
change. The hypothesis only asks to transport the direction of
one freely available register, and only to first order.

Use the reduced centered monic spaces and directions of
[READOUT-RIGIDITY](READOUT-RIGIDITY.md). Thus the low coordinates
are $y=(Y_8,Y_6,Y_5,Y_3)$, and $h$ comprises all other active
coordinates. The four free entries $0,1,2,4$ are suppressed.
The active dimensions are $27,39,51$. The charts are A, B, C at
32, the unique dominant history at 44, and history 39 at 56.
We make **no** claim that every 56 program uses history 39.
When the four free entries are fixed, the octic can still be
read out along (1) of READOUT-RIGIDITY by subtracting its four
free entries simultaneously.

## 1. The transfer statement

Let $(n,m)$ be two different degrees in this list. Take any number
of independent real auxiliary parameters $a$. Let
$$
    F(h,y,a)=(H(h,y,a),f(h,y,a))
$$
be a rational change of target with real coefficients having full
target dimension (dominant). The two outputs are respectively
the new high coordinates and the new four low coordinates.
Work where denominators are nonzero. Suppose on a nonempty real
open set there is at least one true input program and one true
output program in the indicated charts such that
$$
       D_yF\,d=(0,\rho d'),\qquad \rho\in\mathbb R .                 \tag{1}
$$
Here $d,d'$ are the octic readout directions at the two programs.
Here we include the case $D_yF\,d=0$ as a collapsed readout.
If only nonzero proportionality is permitted, discard the
rank-zero alternative. There is no identification of their actual
octics. No continuous global choice of the pair is required.
One may even permit a finite choice of the listed histories.
In particular a lift that takes a whole interval of octic
readouts to such an interval satisfies the differential hypothesis.

**Theorem.** Under these assumptions $H$ is independent of $y$ and
$$
                     \operatorname{rank}D_yf\le1 .                 \tag{2}
$$
The rank bound is a rational identity. It also holds locally
for a single-valued analytic branch of an algebraic $F$ under
the degree bounds in §6.

In particular there is **no** such full-dimensional lift
$32\to44$ or $44\to56$ with only twelve auxiliary coordinates.
The same applies to $32\to56$ with only twenty-four. In fact
the necessary number of additional variables on any ascent
is at least the difference of the degrees plus **three**.
This is a lower bound under (1). It is not a price on a
change of program parameters such as [the polar construction](CUBIC-LINE.md).

**Consequence for gaps on descent.** For a rational $F$, on every
general $(h,a)$ admitting a match as above on an open set of
$y$, the entire defined low image lies in **one affine line of
actual cheaper-budget programs**, or it is one actual output.
The statement is about the budget at the receiving degree.
If the matching bases are dense, $F$ takes its entire domain
into the receiving **same-degree closure**. In particular this
cannot send even one point into its open gap.

One sufficient hypothesis for this last conclusion is that (1)
works on the regular attainable inputs of the specified sending
chart outside a proper algebraic exception, with the auxiliaries
free. For the downward directions $44\to32$, $56\to44$ and
$56\to32$, every general base admits such inputs on open low
sets by [the cubic tails](CUBIC-LINE.md). Thus a uniform
direction-preserving transfer of this kind would lose any
hypothetical expensive inputs along with the cheap ones.
This does not rule out a comparison designed exclusively on a
gap or one that need not satisfy the readout condition.

For 32 and 44 the listed charts exhaust general attainable
targets. They also suffice for all general closure tests in
the theorem. The [history bounds](SYNTHESIS.md) allow arbitrary
intermediate degree, cancellation and redundant gates. The
semialgebraic closure of a lower-dimensional history or of a
proper source exclusion in a square chart has empty interior.
For a listed dominant chart, even a limit of source parameters
with unbounded norm cannot give additional data above a general
target. Take the closure of the graph of the chart in projective
source times affine target. The graph is irreducible of target
dimension, and its boundary has smaller dimension. Project this
boundary and discard its proper algebraic closure. This reasoning
also applies with projective directions retained. At 56 apply
it just to the chosen chart. A conclusion about an obstruction
for a transformation is distinct from a gap for the union of
all programs.

## 2. Simultaneous directions and constancy of the high output

Work near a general real point of the given open set. By dominance
we may avoid the exceptional loci in both targets. The finite inverse
sheets are analytic locally. Thus after shrinking the open set a
fixed pair of branches satisfies (1) identically. For example,
take the finitely many closed analytic parallelism conditions,
first retaining only the locally real programs with the required
strict signs. If their union covers an open set, one holds on
an open piece. The same argument deals with the finite menu of
histories. We use this selected pair below.

Take the complex generic point, adjoining independent auxiliary
coordinates. A sending chart has irreducible source and so its
geometric inverse sheets are conjugate over the field of all
input target coordinates and auxiliaries. Equation (1) written
using proportionality minors is algebraic on the selected pair.
Consequently for **every** conjugate sending direction there
is some receiving complex direction satisfying (1), because
the coefficients of $F$ and its derivatives belong to the
base field. This only asserts algebraic equalities. It does
not preserve reality under conjugation. These statements
specialize simultaneously on a general open set by retaining
the finitely many local inverse sheets.

The [direction span](READOUT-RIGIDITY.md#2-the-only-common-quadratic-of-the-directions)
now gives $D_yH=0$. Thus $H=H(h,a)$.
Write $M=D_y f$. If $M$ is nonzero generically, the derivative
in (1) on the selected branch is nonzero generally as well.
Otherwise all sending directions would be in its kernel.
On this open set each sending line goes locally into a fixed
affine receiving line. Indeed along a sending line the
receiving derivative is a scalar times $d'$ with $H$ fixed,
and $D_{y'}d'\,d'=0$ by (1) of READOUT-RIGIDITY. The latter
direction therefore stays fixed. Equivalently,
$$
                 D_y^2f[d,d]\in\mathbb R M d .                     \tag{3}
$$
The complex version holds on all the indicated conjugate sheets.

## 3. Why ranks two and three are impossible

Suppose $M$ has generic rank $j\in\{2,3\}$. Fix the high data
and auxiliaries. The image is locally a $j$-dimensional smooth
submanifold of the four low outputs. For every covector $\lambda$
annihilating its tangent space, the form
$\lambda D_y^2 f$ is the pullback of its second fundamental form
in this normal direction. This follows directly by factoring
$f$ in constant-rank coordinates. Hence its rank is at most $j$.
Equation (3) says it vanishes on every sending direction.
By the quadratic assertion in READOUT-RIGIDITY it is zero,
because the only possible nonzero quadratic has rank four.
This applies at every nearby general point. The image is therefore
open in an affine $j$-plane, as is also seen by writing it as
a graph whose second derivatives all vanish.

On this plane the selected regular receiving branch is tangent
to the plane. If it is an A branch this contradicts
[the cyclic second derivative](READOUT-RIGIDITY.md#3-affine-planes-tangent-to-a-branch).
Otherwise all the receiving directions satisfy the nondegenerate
split equation $g_H=0$ of that note. Thus $g_H(Mz)$ vanishes
at all sending directions. Its rank too is at most $j$, so
the same argument forces it to be zero for every $z$. A totally
null space has dimension at most two. The remaining case is
a totally null two-plane, excluded by the two derivatives in
READOUT-RIGIDITY (6).

## 4. Why rank four is impossible

We first recall the elementary infinitesimal calculation we need.
Suppose a smooth family of local diffeomorphisms $B_s$ of the
low space, with $B_0$ the identity, carries the null quadric of a
constant nondegenerate form $g_0$ to that of a constant form
$g_s$, at the differential level. Constant means independent
of the low point. Then $V=\partial_s B_s|_0$ is a vector
polynomial of degree at most two in that point.

Indeed the pullback of $g_s$ is proportional to $g_0$. This
follows by the irreducible quadric equation, or by the assumed
proportionality when we apply the calculation below. With $G$
the symmetric matrix of $g_0$, differentiation gives
$$
     G D V+(D V)^tG+\dot G=\mu(y)G .
$$
Adding the linear field $\tfrac12G^{-1}\dot G\,y$ leaves the
ordinary equation without $\dot G$. Lower the component index
of this corrected field using $G$. Permute the three indices
in the differentiated equations and add and subtract to get
$$
  2\partial_i\partial_j V_k
   =G_{ik}\partial_j\mu+G_{jk}\partial_i\mu-G_{ij}\partial_k\mu .
$$
Here $V$ denotes the corrected field. Its divergence equals
$2\mu$ in dimension four. Contracting the last identity with
$\partial^k$ gives $2\partial_{ij}\mu=-G_{ij}\Box_G\mu$.
Taking the trace shows $\Box_G\mu=0$, hence all second
derivatives of $\mu$ vanish. Therefore all third derivatives
of the field vanish as claimed.

**Descent.** Suppose $n>m$. The sending chart is seven or eight 39.
Take a smooth change of $(h,a)$ with $H$ fixed. At $s=0$ require
$\dot h=\eta$, independent of $y$. Such changes exist with
$\eta$ spanning a space of dimension at least
$(n-9)-(m-9)=n-m$ at a general point. Indeed even varying $h$
alone one can use a local fiber of the constant-rank map
$h\mapsto H(h,a)$. Under the hypothesis of rank four set
$$
               B_s=f_{h(s),a(s)}^{-1}\circ f_{h(0),a(0)} .
$$
Here the inverse is local in the low coordinates.

Each sending direction at $(h(0),y)$ continues with the point
$(h(s),B_s(y))$. Its projective image in the receiving space
stays in a fixed **finite** set of directions, by §2 and the
fixed receiving target. By continuity that image is constant.
It follows that $D B_s$ takes each initial direction to its
continuation projectively. Pull back $g_{h(s)}$ by this derivative.
It vanishes on the initial directions and is nondegenerate,
so is proportional to $g_{h(0)}$ by the unique quadric assertion.
In particular this conclusion on the sending side works even
if the receiving chart is A.

The infinitesimal calculation shows $V$ has degree at most two.
Differentiating the continued sending direction gives exactly
[the single-branch equation](READOUT-RIGIDITY.md#1-the-deformation-calculation)
$$
               D_h d\,\eta+D_y d\,V=(I-de^t)D_y V\,d .              \tag{4}
$$
It applies to the selected regular branch throughout an open low
neighborhood. Thus $\eta$ is confined to one dimension, the
weighted dilation. This contradicts $n-m\ge12$.

**Ascent.** Now $n<m$. The receiving chart is seven or eight 39.
As in §3 the form $g_H(Mz)$ vanishes on all sending directions.
Rank four excludes A as a sending chart. For any remaining chart
it gives a nonzero multiple of $g_h(z)$, so each $f_{h,a}$ is
conformal between the two constant forms.

Fix $h$ and vary the auxiliary variables alone. Use the
opposite composition
$$
                B_s=f_{h,a(s)}\circ f_{h,a(0)}^{-1}.
$$
This is a conformal change between the receiving forms with
high data $H(h,a(0))$ and $H(h,a(s))$. Moreover it transports
the selected receiving direction by (1), since the sending
point, including its low entries, is held fixed when comparing
the two images. There is no need to continue every receiving
branch. Apply the infinitesimal calculation and (4) to this
one receiving branch, with $\eta=\dot H$. All auxiliary
variations of $H$ span at most one dimension. Yet dominance
requires the rank of $H$ to be $m-9$. The input $h$ contributes
at most $n-9$, giving a contradiction.

## 5. Collapse of the whole low image

It remains to justify the gap consequence. Rank zero makes $F$
independent of $y$, so one match suffices. At rank one take
any regular match with $Md\ne0$ on the open set of §2.
The image of the sending line contains an interval of the
corresponding receiving readout line. By the constant-rank
theorem this is already an open neighborhood in the local
low image after shrinking. The linear equations of that same
affine line composed with $F$ therefore vanish on an open
subset in $y$. For fixed $(h,a)$ rationality extends these
identities to **every** $y$ where the formula is defined,
even across different real components of its domain.
All points of the line are exact real outputs by free readout.

If the matched bases are dense, approximate any base by such
bases while keeping $y$ fixed. At a point where $F$ is defined
its denominators remain nonzero nearby. This proves the closure
claim, including where the generic derivative assumptions fail.
If a rational map has one specified continuous limiting value
along a sequence, the same closed-image conclusion applies
there. No statement of this kind follows from a sole open patch
of matches at a restricted set of high bases.

The bound of three extra auxiliary coordinates on ascent is
sharp as a statement about (1). In the receiving chart, reserve
the octic readout scalar and fill the other $m-6$ active
parameters using the $n-9$ sending high coefficients and exactly
$m-n+3$ auxiliaries. Use $Y_8$ for the reserved scalar.
For the polar charts take the squared spacing from a positive
auxiliary. This defines a dominant map with $D_yF\,d=(0,d')$.
One has an open set of true sending and receiving programs
by the open real chart conditions. These parameter choices
allow real programs on both sides, with no prior dependence
of the receiving program on the cost of the sending target.
If one imposes $\rho=0$ identically, $m-n+4$ auxiliaries are
necessary and sufficient by replacing even $Y_8$ by an
auxiliary. Neither construction carries an open gap among
targets with admissible real auxiliary values.

## 6. Allowing some algebraic branch choices in (2)

The proof of the rank bound needs only the direction span and
quadratic test of §2 for the sending directions algebraically
conjugate **over the chosen formula**. The rest of the proof
then uses that finite list exactly as above. Here are explicit
sufficient bounds on the degree of the extension generated by
all components of $F$ over $\mathbb C(h,y,a)$.

| Sending chart | Degree at most |
|---|---:|
| B, C | 3 |
| Seven | 5 |
| Eight 39 | 6 |

Take a regular analytic branch of the algebraic formula. In
characteristic zero its derivatives lie in the same field
by implicit differentiation of minimal polynomials. If the
selected orbit of directions were contained in another homogeneous
quadric, each conjugate of that orbit would be as well. There
are at most as many such orbits needed to cover all sending
sheets as the indicated extension degree $s$, by taking coset
representatives of the fixing subgroup. Each would thus have a
quadratic test of rank less than nine.

Use the cubic-axis directions in READOUT-RIGIDITY §2. Any
**nine** of the $p=n-3$ directions on the indicated orbit
already impose rank nine on homogeneous quadratics. Here
$p=29,41,53$ is prime. To prove this write
$$
     b=(0,2,3,4,5,6,7,8,10),\qquad
     D(T)=\frac{\det(T_i^{b_j})}{\prod_{i<j}(T_j-T_i)}
                \in\mathbb Z[T_1,\ldots,T_9] .
$$
Alternation gives the indicated divisibility. At all $T_i=1$
the value is $\prod_{i<j}(b_j-b_i)/(j-i)$.
Indeed expand $T_i=1+t c_i$. The lowest possible power in
the determinant uses binomial orders $0,\ldots,8$ once each.
Its coefficient is the Vandermonde in the $c_i$ times the
determinant of the nine binomial polynomials on the $b_j$.
Their leading coefficients give the stated ratio.
For a primitive $p$-th root of unity $\zeta$, reduction modulo
$1-\zeta$ sends each $T_i=\zeta^{s_i}$ to 1 in $\mathbb F_p$,
by evaluating the cyclotomic polynomial at one.
The displayed ratio is nonzero in this field. For distinct
powers the original determinant is therefore nonzero too.
Nonzero column scales from $u,v,w$ preserve this test.

This simultaneous statement persists on a complex open
neighborhood because there are finitely many subsets. Take a
sufficiently general point there. Since $n-3>8s$, one of the
conjugate orbits must have rank at least nine. All these ranks
are the same at the generic point. This proves the quadratic
test, and also the linear span, on the selected orbit.
This argument keeps the data in (1) algebraic even if the
actual branch choices vary. For A the rational assertion
already proved is sufficient here.

Alternatively the rank argument works whenever the retained
directions are still transitive over the extension. For instance
[the full symmetric action at seven](TERMINAL-MONODROMY-44.md)
allows any extension of degree less than the number $M$ of
unlabelled inverse sheets, and any tower of radicals. To see
this, a nontransitive subgroup of $S_M$ preserves a proper
subset and has index at least $M$. A radical tower over this
complex base has solvable normal closure, so the remaining
action contains the alternating group, transitive for $M\ge5$.
The octic direction only uses the unlabelled data, and the
cubic-axis orbit already gives $M\ge41$. The same reasoning
applies to the unlabelled actions of [the three six-product
charts](../degree32/function-field-abc/JOINT-MONODROMY-15/README.md).
For A the two sixteen-axis orbits have disjoint direction
ratios, and for B and C the cubic orbit suffices.
Only this optional extension to larger fields invokes the
earlier monodromy results.

The global rational continuation in §5 need not hold across
different branches of an algebraic formula. The obstruction
concerns (1). It leaves open transformations changing how the
last readouts are used, nonlinear relations that require more
inverse information, and all three implications for nonempty
[full gaps](TYPICAL-COST.md#3-the-exact-logical-content-of-local-convexity).
