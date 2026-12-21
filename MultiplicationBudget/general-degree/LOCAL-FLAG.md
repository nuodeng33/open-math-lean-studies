# A one-step choice at the current prefix

Use the projective locus and initial projections in [PROB-PACK §1](PROB-PACK.md). All
degrees below are **actual degrees at the current prefix**. No degree
flags from an earlier prefix are required. Work in an algebraically
closed ambient field with enough free transcendentals.

At gate $i$ fix any current prefix. Write $V=V_{i-1}$, of dimension
$i+1$ including constants, $D$ for its positive pivots, and
$h(u)=\#\{v\in D:v>u\}$. In the next-step fiber choose a component
projecting onto a maximal-dimensional component of the pair of lines,
and take a generic point there, including its lift to $V_i$.
Take genericity over a field of definition of the prefix and components.
The line-pair dimension is at least $2i-c_i$ by PROB-PACK §1.

Write $a\ge b\ge0$ for the two input degrees after swapping if needed,
and $z$ for the unique new pivot of this generic lift. Define
$$
 N=\#\{v\in D:v<b,\ a+v>z,\ a+v\notin D\},\qquad
 \ell=h(a)+h(b)+N,\qquad e=c_i-\ell .
$$

**Ordinary choice.** One has $\ell\le c_i$. The generic lift may be
used as it stands and charged only $\ell$ in [ENERGY](ENERGY.md). In particular the
ordinary pivots in any selected subfamily obey its overlap inequality
with these actual charges.

**Special choice.** Put $\beta=\min(b,z-a)$. If $\beta>0$, consider
the $m$ positive pivot values of $V$ at most $\beta$. For all but at
most $e$ of them as a first input, all but at most $e$ of them can
be used as the other input at this gate. Any permitted pair lifts to
the full recorded data. In particular, its sum is available as a pivot
from now on. When $m>e$ the exclusions can even be split into budgets
$p,q$ with $p+q\le e$.

## Proof

Lift the two generic lines to actual vectors $f,g$ with independent
free scalar factors. Their joint transcendence degree over the fixed
base is at least $2(i+1)-c_i$. Use the old monic pivot basis and set
$L_u=\dim(V\cap P_u)$ for $u\ge0$. Reduction of $fg$ in decreasing
degrees above $z$ forces the $N$ indicated coordinates of $g$, given
$f$ and the remaining coordinates. Indeed the coefficient at a missing
degree must vanish, with nonzero multiplier on the unknown and no
contribution from lower coordinates. This holds also when $fg\in V$,
since in that case reduction is zero. Thus the joint transcendence
degree is at most $L_a+L_b-N=2(i+1)-\ell$.

For $\beta>0$ split $g$ into the coordinates above $\beta$ and the
remaining $L_\beta$ low coordinates. All $N$ eliminations just described
use only the high list given $f$. If $\operatorname{trdeg}(f)=L_a-d_f$,
the high list has conditional transcendence degree at most
$L_b-L_\beta-N$, so the low list over both has transcendence degree at
least $L_\beta-e+d_f$. In particular $0\le d_f\le e$.

Assume $m>e$, as otherwise the special assertion is vacuous. Fix the
generic $f$ and high list. The affine locus of the low list has dimension
at least $L_\beta-e+d_f$. Its projective closure at infinity gives
second lines in $\mathbb P(V\cap P_\beta)$ of dimension at least
$L_\beta-1-e+d_f$. Indeed for a nonzero high part $g_+$ the map
$[s:w]\mapsto[s g_++w]$ is regular on the compactification, and its
restriction to infinity is $[w]$. If the high part is zero, ordinary
projectivization loses at most one dimension instead. Every line thus
obtained is still permitted with $[f]$, since the projected pair fiber
is closed.

The locus of the first line has dimension at least $L_a-1-d_f$ in
$\mathbb P(V\cap P_a)$. In the closed pair image after restricting the
second line to the low subspace, a component over that first-line locus
has at least the preceding fiber dimension at a generic point. Its first
projection is closed and surjective and the same lower bound holds at
every point of that locus by the fiber dimension theorem. Cutting the
first locus by $\mathbb P(V\cap P_\beta)$ leaves dimension at least
$L_\beta-1-d_f$. The projective pivot argument of PROB-PACK now gives
the two budgets $d_f$ and $e-d_f$. One can also apply the argument to
the joint low-pair image, whose dimension is at least
$2(L_\beta-1)-e$.

## End cases

There are $i$ old positive pivots. When $b=0$ or $z\le a$ one has
$\ell\ge i$ and no special choice is needed. More generally
$$
       \ell\ge\#\{v\in D:v>\min(b,z-a)\}.
$$
For $z-a<b$, each pivot $z-a<v\le b$ is charged either by a missing
sum or by an old pivot $a+v>z$ with a second charge, exactly as in
ENERGY §1. At $v=b$ the missing-sum case is impossible because the
product degree, if above $z$, is old. If $z-a\ge b$, use $h(b)$.

A product in the preceding span may leave a new pivot supplied only
by the projective lift, possibly with $z>a+b$. For $z>a$ and
$z\le2a$ use the unchanged density of ENERGY. For $z>2a$ use density
one on $(\log z-1,\log z]$. Every old pivot whose density can overlap
this interval is greater than $a$ and carries both charges. This includes
the case $a=0$. Thus every ordinary gate either pays at least $i$ as an
exception or participates with a unit mass on $[\log z-2,\log z]$.
The argument imposes no degree or nondegeneracy condition on the lift
chosen at a special gate.
