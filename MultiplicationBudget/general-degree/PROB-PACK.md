# Packing high pivot degrees by specialization and repeated sums

The notation for the field point, gates and coefficient differential is from
[ROBUST-GROWTH](ROBUST-GROWTH.md), §§1–2. We work with the raw input weights.
Write $P_d$ for polynomials of degree at most $d$. All logarithms here
are to base two.

**Proposition.** Consider any sequence of those field points with $n\to\infty$,
output degrees $r=O(n^2)$, and
$$
 E=n^2+4n+1-r=O(n^2/\log n),\qquad
 c_i=2(i+1)-\operatorname{trdeg}_{F_{i-1}}F_i,\qquad \sum_i c_i\le E .
$$
Fix $0<\gamma<1$ and positive constants $C_0,C,\eta$. Suppose that at a cut $p\le
(1-\gamma)n$ there is a probability distribution $\mu$ on the positive
pivots of the prefix space $V_p$ such that
$$
 \max_z\mu(z)\le C_0/n,\qquad
 \max_z\mu^{*L}(z)\le n^{-2-\eta}
           \quad\text{for every integer }L\ge C\log n.              \tag{1}
$$
Then $n$ is bounded. The cut and the distribution may depend on the
point. We only use (1) as an input, as supplied by
[SHIFT-DISPERSION](SHIFT-DISPERSION.md). The proof allows the permitted choices at one gate to depend on every earlier choice.

## 1. Specializations and the cut constraint

Put $k=\lfloor(1-\gamma/2)n\rfloor$. Use an algebraically closed ground field
$\overline{\mathbb Q}$ and its extension $\mathbb C$, embedding the
finitely generated coefficient field into $\mathbb C$. We consider the
following recorded projective data for the original point.

- At each gate record the two input lines $[f_i],[g_i]$ and the space $V_i$
  of dimension $i+2$. Use the finite ambient space of polynomials through
  degree $2^n$.
- Also record $U$, the span of the $l=2(n-k)$ output sensitivities to
  the input slots after cut $k$, in a sufficiently large finite ambient
  space. Write $u=\dim U$ at the given point.

Here a recorded space is a point of the Grassmannian of its specified
dimension. As in RG §2, the unrestricted Jacobian $J$ contains $V_k U$
in its column span. More precisely, the $l(k+2)$ weight variations from
the first $k+2$ registers to these slots have rank at most $u(k+2)$.
The full kernel has dimension at most $E$, since ${\rm im}\,J$ contains
$P_r$. Therefore
$$
       u\ge l-E/(k+2)\gg_\gamma n,\qquad
       \dim((V_k U+P_r)/P_r)\le E .                              \tag{2}
$$
All space products in this page mean linear spans of products.

In the incidence conditions, products are viewed in a large enough common ambient space, for instance through degree $2^{n+1}$ for the two input lines.

Take the irreducible locus of the recorded point over $\overline{\mathbb Q}$,
that is, the closed variety cut out by all polynomial relations over the
ground field at the point. Base change to $\mathbb C$. The locus is
projective, and its projections to any initial segments of the data are
closed and equal to the respective loci. In particular any specialization
of an initial segment in its locus extends to the full list. The inclusions
$V_{i-1}\subset V_i,\ f_i,g_i\in V_{i-1},\ f_i g_i\in V_i$ persist because
they are closed incidence conditions. The second inequality of (2) persists
as a matrix rank bound on products modulo $P_r$, by minors in local bases.
The limiting $U$ retains dimension $u$. It need not be computed from the
specialized input lines. In particular, no independence or normalization of
those specialized lines is needed.

**A choice at one gate.** Given any specialized prefix ending at $i-1$,
write $D$ for its pivot set, including zero. It has $i+1$ elements.
All but at most $c_i$ choices $a\in D$ have the following property.
For each such $a$, all but at most $c_i$ choices $b\in D$ can be used
with it as the two next input degrees. The pair extends to the full list.

To prove this, project to the prefix together with the input lines at $i$,
*before* recording the next $V_i$. Over the original prefix data the relative
dimension of the two lines is at least $2i-c_i$. Indeed the original
prefix data are defined over $F_{i-1}$. Even over that field the two raw
coordinate lists have transcendence degree $2(i+1)-c_i$, and the change
to lines loses at most two scalar factors, since the earlier registers are a
basis. Algebraic extension by $\overline{\mathbb Q}$ does not alter
transcendence degrees. The [dimension inequality for fibers](https://stacks.math.columbia.edu/tag/02FW)
gives dimension at least $2i-c_i$ over every specialized prefix.
Indeed the dimension of the irreducible source is the transcendence degree
of its recorded point over the ground field, and similarly for its image.
Their difference is the relative transcendence degree just bounded. At a
closed point in a fiber the local dimension of the source is its dimension,
so the fiber has at least this difference in dimension. Take a component of this fiber of dimension at least
$2i-c_i$ in $\mathbb P(V_{i-1})^2$. Its first projection is a closed
variety of dimension at least $i-c_i$, and every fiber of that projection
over its image has dimension at least $i-c_i$.

For any nonempty projective subset of $\mathbb P(V_{i-1})$ of dimension
$s$, at least $s+1$ distinct pivot degrees occur. To see this, intersect
with the increasing flag of vectors of bounded degree, at the successive pivots.
At each step the dimension increases by at most one, with the empty set of
dimension $-1$, by the [projective dimension theorem](https://stacks.math.columbia.edu/tag/0B2N) applied to a largest component. Every increase
requires a point newly entering the flag. Apply this fact first to the first
projection and then to the fiber at a chosen first line. This proves the
choice assertion. The intermediate projection to the two lines avoids
counting any extra choices of $V_i$ in a special fiber.

The selected sum $a+b$ is a pivot of $V_i$ because $f_i g_i$ lies in
that space. If it was already a pivot, it is still available. Thus the
construction below may reuse any sums already present among previous pivots.

## 2. Random pools with forbidden pairs

Retain the original prefix through $p$. In the interval $(p,k]$ there are
$\gg_\gamma n$ gates with $c_i\le C_1 n/\log n$, for a sufficiently large
fixed $C_1$, by the sum bound. Use these gates in chronological order.
At all intervening gates take any extension. Every demanded pair of degrees
will be used only when permitted by the preceding choice assertion. Concrete
lifts of permitted pairs can be fixed arbitrarily at each node of the finite
choice tree.

Let $\eta_0=\min(\eta,1)$ and
$$
       d=\lceil\log(4C\log n)\rceil,\qquad
       4C\log n\le 2^d<8C\log n .
$$
We build $d$ pools. Each output in a pool uses one gate and is a sum of
two entries from the preceding pool. In the first pool, both entries are
drawn from $\mu$. Each subsequent proposed pair uses two independent
uniform indices in the preceding pool. We condition on acceptance at the
current gate only. The proposals are a device for choosing specializations.
A rejected proposal does not spend a gate.

Choose a small fixed $0<\xi<1/10$ and a large fixed integer $J$; their
values are specified below. We may suppose $d>J+2$. Write $N_j$ for
the size of pool $j$, starting with
$$
      N_1=\lfloor n/(\log n)^{1/3}\rfloor .
$$
For $2\le j\le J$ take $N_j=\lfloor\xi N_{j-1}\rfloor$, for
$J<j\le d-2$ take $N_j=N_{j-1}$, and in the last two pools take
$N_j=\lfloor N_{j-1}/8\rfloor$. All sizes are
$\asymp_{\xi,J} n/(\log n)^{1/3}$, so the total cost is $o(n)$.

The acceptance conditions are the following.

1. The ordered pair of degrees must be permitted. The probability lost is at
   most $2c_i$ times the largest atom of the source distribution. This is
   $o(1)$ uniformly, because within each pool the entries are distinct.
2. The sum must be distinct from earlier sums **in the same pool**.
3. For each of the two last pools, all the parent indices drawn for that
   pool must be distinct, including the two indices in each pair.

For the first pool the second condition costs at most $N_1 C_0/n=o(1)$.
For the other pools up to $J$ it costs at most $\xi$, by fixing the first
index. In the final two pools the second and third conditions together cost
at most $5N_j/N_{j-1}+1/N_{j-1}$, by a union bound.

In an equal-size step with $N=N_j=N_{j-1}$, at least
$\lfloor N^2/4\rfloor$ ordered pairs avoid any $N$ forbidden sums.
Sort the source values increasingly. Split the $N$-by-$N$ array of
sums into $N$ disjoint increasing chains. The $i$-th chain goes along row
$i$ from column 1 to $N-i+1$, then down that column to row $N$.
Its length is $2N-2i+1$. Summing the excesses of these lengths over $N$
when positive gives the asserted bound. In particular every acceptance
probability is positive for large $n$.

For every specified ordered pair the conditional probability at a gate,
given the entire preceding history, is at most its original proposal
probability multiplied by
$$
             b_j=\begin{cases}
              (1-2\xi)^{-1},&j\le J,\\
              5,&j>J .
             \end{cases}                                         \tag{3}
$$

## 3. Comparing a small set of entries to independent proposals

The reference experiment assigns independent proposals to every gate,
with the source labels specified by $\mu$ at level 1 and independent
uniform parent indices at higher levels. There are no acceptance conditions.
An entry is evaluated recursively as the sum of its two parents.
Shared parent indices use the same reference entry.

Fix $h$ terminal indices. For these indices only, trace their parents
backward, including all recursively demanded indices. At most
$h2^{d-j}$ different nodes of level $j$ are demanded. For any event
defined by this labeled ancestry, its probability in the actual experiment
is bounded by its reference probability times
$$
 \prod_{j=1}^d b_j^{\,h2^{d-j}}
 \ \le\ 2^{h2^d(\log((1-2\xi)^{-1})+2^{-J}\log 5)}
 \ \le\ n^{h\eta_0/16}.                                         \tag{4}
$$
Choose $\xi$ small and $J$ large so that $8C$ times the parenthesis
is below $\eta_0/16$. To justify the comparison, fix a fully labeled
ancestry, including the sampled degrees at its level 1 nodes. This specifies
an ordinary cylinder of proposals on named gates. Its probability is at
most the product of the bounds (3) at those gates, by conditioning in
forward chronological order and integrating over all other gates. Different
complete ancestries for the same terminal indices are disjoint events.
Summing proves (4). This argument does not condition a forward probability
bound on a future choice.

For these selected indices intersect the event with the condition that
at each of the top two levels **the demanded parent indices** are distinct.
This holds automatically in the actual experiment and only uses the
labeled ancestry to which (4) applies. In particular all quarter trees rooted at level $d-2$
among the selected indices have distinct roots. We may fix the two top
levels subject to this property when estimating the reference probability.
The lower proposals are still independent before the parent indices there
are explored.

## 4. Controlling collisions and differences

Explore the lower ancestry one terminal index or one pair of terminal
indices at a time. At each yet unexamined node of level $j>1$, reveal its
two parent indices. A collision is an index already seen at that parent
level, including repetitions within the current exploration. On a collision
reuse the previously demanded node. Level 1 degrees sampled from $\mu$
are independent draws at distinct nodes and do not count as collisions.
With any fixed total number $h$ of selected terminals, there are
$O_h(\log n)$ proposals to reveal, and each parent-index draw has conditional
collision probability $O_h((\log n)^{4/3}/n)$, even given the full ancestry
and values of all earlier explorations. Thus the probability of at least
$j_0$ new collisions during one exploration, for fixed $j_0$, is at most
$n^{-j_0+o(1)}$, by summing over choices of the draw positions.

For a single terminal index with no collision, its value has distribution
$\mu^{*2^d}$, even conditional on all revealed parent indices. Hence the
reference probability that it is at most $r$, with the required two top
levels, is at most
$$
           n^{-1+o(1)}+(r+1)n^{-2-\eta}.
$$
By (4) this tends to zero also in the actual experiment. Markov's inequality
shows that with probability tending to one at least half the last pool is
strictly above $r$.

Now select $H$ ordered pairs with all $2H$ terminal indices distinct,
where $H>16/\eta_0$ is a fixed integer. Reveal the first pair and its
values. Starting at the second pair, require that its difference equal that
of the first. Each new pair has eight distinct quarter roots. If fewer than
four new collisions occur, at least one of these eight quarter trees is
a full binary tree disjoint from all other trees seen so far and from
the other seven in this pair. For precision, assign every newly seen node
to the quarter tree which first demanded it. Mark a current tree whenever
it makes a colliding request, and also mark the tree owning the requested
node if that tree is in the current pair. Each collision marks at most two
current trees. An unmarked tree has no repeated or shared nodes.

Reveal all parent indices in the current exploration before revealing its
fresh level 1 values. The unmarked tree has an independent value with law
$\mu^{*2^{d-2}}$, and it occurs with coefficient $1$ or $-1$ in the
new difference. The probability of the required equality is thus at most
$n^{-2-\eta}$ on these index configurations. Including the case of four
or more new collisions gives the conditional bound
$n^{-2-\eta}+n^{-4+o(1)}\le n^{-2-\eta_0/2}$.
Multiplying over the last $H-1$ pairs and applying (4) bounds the actual
probability for this tuple by
$$
              n^{2H\eta_0/16-(2+\eta_0/2)(H-1)} .
$$
There are at most $n^{2H}$ choices of the tuple. With our choice of $H$,
the union bound tends to zero. Thus there is a specialization in which
a set $A$ of at least $N_d/2$ distinct pivots of $V_k$ exceeds $r$,
and no $H$ disjoint ordered pairs in this set have the same difference.

## 5. The rank contradiction

For any nonzero integer $z$, fewer than $3H$ ordered pairs of elements
of $A$ have difference $z$. Indeed the corresponding directed graph
has indegree and outdegree at most one, so a greedy choice of an edge
removes at most three edges when excluding its two endpoints.

Extend the specialized prefix to the full projective data of §1 and let
$D$ be the $u$ pivots of its $U$. Every degree in $A+D$ occurs in
$V_k U$ and is strictly above $r$. Representatives of distinct degrees
stay independent after projection modulo $P_r$. On the other hand, the
number of collisions between sums is bounded by counting equal differences.
With $s=|A|$ we have
$$
    |A+D|\ \ge\ \frac{(su)^2}{su+3Hu(u-1)}
       \ \gg_{\gamma,\xi,J,H}\ n^2/(\log n)^{2/3}.
$$
This follows by Cauchy–Schwarz applied to the multiplicities of the sums.
It contradicts (2) and $E=O(n^2/\log n)$. This proves the proposition. We only used the specialized flags to count independent high degrees. We did not assume an independent output or a full Jacobian at any specialized point.

## 6. The leading constant

Let $m$ be the multiplication budget in
[MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md).
For each $c<1$, all sufficiently large $m$, and every integer
$r\ge m^2-cm^2/\log m$, there is a nonzero rational polynomial in the
$r+1$ coefficients vanishing on all degree-$r$ outputs.

Indeed, it suffices to consider $0<c<1$. Otherwise take a positive
constant larger than $c$ and less than 1. If the assertion failed for
an unbounded sequence of budgets, RG §1 would give the stated field
points, with $n\le m$ nonredundant gates. Then $r\le n^2+4n+1$,
$n/m\to1$, and
$$
 \limsup (E+n)\log n/n^2
 \le\limsup (m^2+5m+1-r)\log m/n^2\le c.
$$
Choose any $c'\in(c,1)$. The lemma of
[SHIFT-DISPERSION](SHIFT-DISPERSION.md) for $c'$ supplies (1)
with fixed constants and a cut $p=\lfloor(1-\gamma)n\rfloor$.
The proposition gives the contradiction.

Each such rational obstruction precludes real same-degree Euclidean
density, since its zero set is closed and the set of vectors with nonzero
leading coefficient is open and nonempty. Together with
[GENERAL-TAPERED](GENERAL-TAPERED.md) this proves
$$
       \lim_{m\to\infty}
          \frac{(m^2-d(m))\log_2 m}{m^2}=1 .
$$
This argument controls arbitrary intermediate degrees. It does not
require any genericity assumption on individual real fibers.
