# How much advantage survives every continuous presentation?

## 1. A minimum over all presentations of the data

Let $P,f,L,K$ be as in [INTRINSIC](INTRINSIC.md). Keep the data $p\in P$
as the meaning of a computation. A presentation is **any** continuous
semialgebraic surjection $q:Q\to P$ from a semialgebraic space with
output $fq$. No local openness, properness or section of $q$ is assumed.
Let $W_j^R(fq)$ use the components of the robustly open locus in that
presentation. These errors may depend on information that $q$ forgets.

There is a second, smaller list of constraints on what a representation
can achieve. Apply **Glaeser refinement** to the inverse fibers
$T_0(y)=f^{-1}(y)$, keeping the base $L$ fixed at every step. In source
notation put
$$
 P_0=P,\qquad P_{i+1}=\{p\in P_i:f|_{P_i}\text{ is open at }p
                     \text{ into }L\},\qquad M=P_{\dim L}.
$$
Indeed $p$ survives the next step precisely when $p\in T_i(y)$ and
$\operatorname{dist}(p,T_i(y'))\to0$ as $y'\to y$ in $L$, with empty-fiber
distance infinite. This is exactly the refinement in
[Sokantika and Thamrongthanyalak (2017), §3 and 3.5, pp. 101–103](https://www.impan.pl/shop/publication/transaction/download/product/111298#page=5).
Their stabilization bound already applies to arbitrary definable fibers,
regardless of convexity. We use only the real semialgebraic case.
No continuous selection theorem is being asserted.

The stable set $M$ is the **largest subset on which the restriction is
open into $L$**. It need not be open in $P$, in contrast with $R_f$.
Indeed any subset with that property survives all steps by induction,
and $M=P_{\dim L+1}$ by the stabilization theorem. In particular
$R_f\subseteq M\subseteq O_f$. Components of $M$ are finite in number
and relatively open in $M$. Their closed outputs cover $L$ by
[INTRINSIC, Theorem 1](INTRINSIC.md). Write $W_j^M(f)$ for the menu
errors using these closed outputs.

**Theorem 1 (simultaneous minimum).** For all positive integers $j$,
$$
       W_j^M(f)=\min_{q:Q\to P} W_j^R(fq)
               =\min_{q:Q\to P} W_j^M(fq).
$$
The same one presentation attains every minimum for every test set
and norm. Its fibers are connected and it admits a continuous section.
The adaptive limit is fixed across all presentations. Thus the strict
advantage $W_j^R(fq)>W_\infty$ survives **every** such presentation
exactly when $W_j^M(f)>W_\infty$.

**Proof.** If $fq$ is open on a subset $U$ of $Q$ as a map into $L$,
then $f$ is open on $q(U)$ into $L$. Pull back each relatively open set
by $q|_U$ and use surjectivity onto $q(U)$. Hence $q(U)\subseteq M$.
In particular every component used by either rule upstairs maps into
a **single** component of $M$. Replacing its closed output by the
corresponding closed output downstairs can only improve a menu.
This proof of the lower bound uses just continuity for $q$ and even
works for arbitrary connected open restrictions upstairs.

For attainment take
$$
        Q=(P\times\{0\})\cup(M\times(0,1]),\qquad q(p,t)=p.
$$
The positive-height part is open in $Q$, and the output there is
a product projection followed by the open restriction of $f$.
For each component $C$ of $M$, the connected set $C\times(0,1]$
therefore lies inside one component of $R_{fq}$. Its closed output
is already $\overline{f(C)}$. The lower-bound argument precludes
any enlargement outside that closed output. The fibers of $q$ are
singletons or intervals, with the zero section available. $\square$

If $M$ is locally closed in $P$, replace $M$ in the construction
of $Q$ by its relative closure. Since $M$ is open in that closure,
the same positive-height sets give the upper bound. Now $q$ is
proper as well. Without this extra condition the first construction
can fail to be proper. [PROPER-CORE](PROPER-CORE.md) removes the
extra condition entirely by varying the fiber heights. Its realizing
map has compact interval fibers, with homotopy equivalences also on
the relevant open restrictions. If $M=R_f$, the identity already attains
the minimum. For arbitrary open surjections the refinement commutes
with inverse image at every step by [INTRINSIC, Theorem 2](INTRINSIC.md)
applied to the restricted maps. Thus the proper open and connected-fiber
open equivalences also preserve $W_j^M$ itself.

One cannot allow arbitrary coarsening of what counts as data. For
example taking $P=L$ with identity output when $L$ is connected
always gives one strategy. Also the numerical errors of an individual
presentation need not equal the minima. Even for identity data on
the line, the proper monotone surjection $q(t)=\operatorname{sgn}(t)
\max(|t|-1,0)$ has connected fibers. The entire preimage of zero fails
pointwise openness, leaving two half-lines of outputs and a positive
gap on the unit sphere.

### Dimension check

Here is the stabilization argument in source coordinates, for
comparison with §3.5 cited above. Set $B_i=f(P_i\setminus P_{i+1})$.
Hardt triviality on the base gives $\dim B_0<\dim L$. If $B_i\ne
\varnothing$, trivialize $P_{i+1}$ over a finite partition of
$Z=\overline{B_i}$, allowing empty fibers. On relative open pieces
of $Z$, any $p\in P_{i+1}$ over them is open for the new map **along**
$Z$. Given a relative neighborhood inherited from $P_i$, lifts for
nearby values off $Z$ are supplied by openness at $p$ in $P_i$,
and all those lifts survive. The two neighborhoods together show
openness into $L$ in $P_{i+1}$. Off $Z$ the same follows immediately.
Thus $B_{i+1}$ is contained in the leftover lower-dimensional subset
of $Z$, so $\dim B_{i+1}<\dim B_i$. An empty $B_i$ is permanent.
This proves $P_{\dim L}=P_{\dim L+1}$.

## 2. The last refinement can change the entire menu question

**Theorem 2 (sharpness for coverage).** For every $d\ge2$ and
arbitrarily prescribed $r\ge2$ there is a proper linear projection
on a closed connected semialgebraic source, onto $\mathbb R^d$,
with the following property. Test on the unit sphere. At every step
$j<d$ of the refinement there is a **single** component of $P_j$
whose closed output contains the sphere. At step $d$ exactly $r$
members are necessary and sufficient. This also holds for $d=1$
with $r=2$. One may use either the stable rule or the robustly open
rule on the original presentation for the final count.

*Step A, a point of the last removal.* Construct a closed set
$S_d\subset\mathbb R^d\times[-1,1]^{a_d}$ with projection to the
first factor. At the origin there is a marked lift $p_d$ removed
for the first time at step $d$. Begin with
$$
 S_1=\{(u,1):u\ge0\}\ \cup\ \{(u,-1):u\le0\}
       \ \cup\ (\{0\}\times[-1,1]),\qquad p_1=(0,0).
$$
Every point over zero fails pointwise openness and all other points
remain. This proves the one-dimensional assertion directly.

For $d\ge2$ put $x\in\mathbb R^{d-1}$, $w\in[-1,1]^{a_{d-1}}$ and
$h(x,w)=\min(1,\operatorname{dist}((x,w),S_{d-1}))$. Take the graphs
$$
 (x,u,w,z),\quad u\ge0,\ z=h(x,w)
 \qquad\text{or}\qquad u\le0,\ z=-h(x,w).
$$
The point $p_d$ at $u=z=0$ uses $(x,w)=p_{d-1}$. The map is proper
by compactness in the forgotten coordinates. At $u\ne0$ the product
projections persist at every step. At $u=0$ exactly the points with
$z=0$ survive the first step. Otherwise a neighborhood misses one
sign, while at a common point one can keep $w$ fixed and use
continuity of $h$ with either sign. At each further step the test at
a surviving boundary point is precisely the openness test on the
boundary problem, since off-boundary lifts stay available nearby.
Thus the part over $u=0$ after $j\ge1$ steps identifies with the
$(j-1)$-st refinement of $S_{d-1}$. The marked point first disappears
at step $d$. Other boundary points can remain. In particular it would
be incorrect to infer disconnection of these two graphs just from
loss of the marked point.

*Step B, forcing all switches through that point.* In the
$(x_1,u)$-plane subdivide the closed upper half-plane into $r-1$
closed sectors of positive angle with disjoint interiors, and take
the lower half-plane as sector $r$. Extend by the other coordinates
to closed cones $D_i$ in the target. Put
$F_i=D_i\cup\{y:\|y\|_2\le1/3\}$. Take $r$ copies of $S_d$ restricted
over $F_i$ respectively. Identify **only** their marked lifts.
An explicit closed embedding preserves the base coordinates and
appends to a point $s$ in copy $i$ the extra vector
$\|s-p_d\|_2 e_i$ in $\mathbb R^r$. This realizes precisely the
identification above. The projection stays proper. Each copy is
connected. Over each of the two half-spaces the graph is a continuous
image of a star-shaped base times the auxiliary cube, and both graphs
meet at the mark.

Near the mark all copies have exactly the same germ of the projection.
At every refinement they therefore give the same test at the mark
as one copy alone. More explicitly, away from the mark one tests in
one copy. At the mark one may take identical neighborhoods in all
copies, whose images agree, and such neighborhoods are cofinal.
Induct on the steps, working over the open ball of radius $1/3$.
Hence the mark survives through step $d-1$ and disappears at step $d$.

Over the interior of $D_i$ the sign of $u$ is strict. The corresponding
open graph times its auxiliary variables is connected and lies in
$R_f$, so it persists. Its closure contains the mark by following a
ray to zero with the marked auxiliary variable fixed. Before the last
step all these sets are in a single component. Their images are dense
in the target. At step $d$ the copies are disjoint and relatively
closed, hence open in the surviving set as well. Every component is
confined to one $F_i$, and there is a unit vector in each sector
missed with positive distance by every other $F_j$. At least $r$
members are necessary. The $r$ connected open graphs just exhibited
suffice in closure, even under the robustly open rule. $\square$

The stabilization bound comes from the cited selection literature.
The extra conclusion is the jump in required menu size at its very
last step, with a connected source and proper projection. This
constructed family tests sharpness. A separate natural model is
needed to establish competition without building sectors by hand.

## 3. What the test distinguishes

The [signed matrix model](SYMMETRIC.md) illustrates an apparent
advantage that can disappear for the larger class of presentations.
The ordinary and stable component rules answer different operational
questions. One may vary all data on an open neighborhood under the
first. The second asks for the least possible error after any
continuous choice of additional data. A nonzero gap for the latter
rules out removal even by changing a singular presentation.
