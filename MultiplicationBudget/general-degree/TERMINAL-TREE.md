# A terminal tree with larger pools near the root

Use $t=\log_2 n$, $v=\log_2 t$, $K=n/t$, with $s\to\infty$ and
$s\le t/8$. At a current projective prefix suppose there are $g\le2v$
probability laws $\nu_i$ on its positive pivot degrees, $g\ge1$.
Put $H=2^{16}$, $C=10^6$.
Take an exponent parameter $b_*\to\infty$ with $b_*\le t/8$. Assume
$4096(C+1)Hg\le\min(s,b_*)$ and
$$
 \nu_i(F)\le 10^{-3}\quad (|F|\le\lfloor128K\rfloor),\qquad
 \|\nu_i*\nu_i\|_\infty\le (Ks^{0.85})^{-1},\qquad
 \left\|\mathop{*}_{i=1}^g\nu_i^{*H}\right\|_\infty\le n^{-2}2^{-3b_*}.
                                                                    \tag{1}
$$
At subsequent available gates suppose the pair choice of
[PROB-PACK §1](PROB-PACK.md) holds with at most $128K$ exclusions at
each of its two stages. Use arbitrary extensions at intervening gates.
We prove that at most $Ks/4$ available gates suffice for a specialization with
a set $A$ of $\gg Ks^{0.7}$ distinct pivots above $r=O(n^2)$ satisfying
$$
               |A+D|\ge |A|^2/17
              \quad\text{for every integer set }D,\ |D|=|A|.        \tag{2}
$$
In particular if the reverse space has at least $Ks/2$ pivots, a subset
of them of the required size gives high rank $\gg K^2s^{1.4}$.
Its actual pivot degrees can be chosen after the tree has been built.

## 1. Pool sizes

Use a complete binary tree with four identical quarter trees. Put $H$
copies of each source law among the leaves of a quarter tree and pad to
a power of two with more copies of $\nu_1$. Arrange identical laws at
sibling leaves. The full tree has $O(v)$ nodes and height
$\log_2 v+O(1)$ or less. The sum of independent leaf draws in a quarter
tree has maximum atom at most $n^{-2}2^{-3b_*}$ by convolution.

Write
$W=\lceil K(C+s^{0.7})\rceil$. Each internal node is a pool of sums
with one gate per entry. The root has $W$ entries, the pools one edge
below it have $8W$ each, and those two edges below it have $64W$ each.
For depth $j\ge3$ from the root put
$$
                   W_j=\lceil K(C+2^{-j}s^{0.7})\rceil .
$$
There are at most $8Hg$ internal nodes and the height is at most
$\log s+3$ by the assumed bound on g. Summing the sizes gives at most
$$
    273W+8(C+1)HgK+Ks^{0.7}(\log s+3)<Ks/4
$$
for large s. Every size is at least $CK$ and at most $64W$.
In particular, $s=b_*=\delta v$ for fixed $\delta>0$ is allowed when
$g\le 2v/F+1$ and F is a sufficiently large fixed constant.
No implicit constant in the cost depends on F or $\delta$.

Build from leaves toward the root in a fixed order. At each gate propose
two independent draws from the sibling laws at a lowest internal node,
or one independent uniform index in each child pool higher up.
Require the ordered pair of degrees to be permitted and the new value
to be distinct from earlier values in its own pool. At the top two
levels only, meaning the root and the nodes one edge below it, require
also that neither parent index has been used earlier at that same node.
Condition on acceptance at the current gate, without conditioning on
future outcomes. The two child pools always have separate index lists.
We now check that these rules are feasible with probability tending
to one and with the prescribed conditional probability bounds.

## 2. Passing the maximum-atom bound between different pools

For a lowest node the proposed sum has maximum atom at most
$M_0=(Ks^{0.85})^{-1}$. At successive levels toward the root, up to
but excluding the top two levels, set $M_{l+1}=1.02M_l$.
Since the height is at most $\log s+3$,
all these numbers are $O(1/(Ks^{0.81}))$. In particular $64W M_l=o(1)$.

Check that the proposal law at every node below the top two levels has
maximum atom at most its indicated $M_l$. Stop on a failed check.
If the check holds, duplication within the node costs at most $64W M_l$.
At the lowest nodes the exclusions of degrees cost at most $2/1000$
by (1), using the second exclusion conditionally on the first draw.
Higher up the child pools are distinct within themselves, so the
corresponding cost is at most $256/C$. Thus the conditional acceptance
probability exceeds $0.995$ for large n. In particular each accepted
value has conditional atom probabilities at most $1.01M_l$ throughout
the construction of that pool.

To pass to the next level we need a bound for a sum from two different
pools. Fix the earlier completed pool $B$ and consider its sibling $B'$
as it is constructed. Conditional on the history up to this point,
the earlier pool is fixed and the atom bound for accepted entries of
$B'$ holds given the past at each gate. For any integer z, count the
hits of $z-B$ while constructing $B'$. Their conditional probabilities
are at most $1.01|B|M_l$. The probability of exceeding
$1.02|B'||B|M_l$ hits is at most
$$
           \exp(-c|B'|(|B|M_l)^2)=\exp(-n^{1-o(1)})
$$
for an absolute $c>0$, by bounded differences after subtracting the
conditional means. Indeed $|B|M_l\ge C s^{-0.85}$ and both sizes are
$n^{1-o(1)}$. All possible sums here come from at most $O(v)$ original
leaf draws, each with support size at most $n+2$. A union bound over
$(n+2)^{O(v)}$ values and $O(v)$ nodes therefore suffices.
Dividing the hit count by $|B||B'|$ bounds the atom of the independent
uniform sum from these pools, as $B$ has distinct entries. The estimate
is conditional on the preceding history passing its checks. Future
checks are not imposed. Induction gives probability $1-o(1)$ of passing
all checks.

At each of the top two levels the output size $N'$ and child sizes
$N$ satisfy $N'=N/8$. Avoiding previously used indices costs at most
$2N'/N$. Avoiding repeated sums costs at most $N'/N$ by fixing one
parent. The degree exclusions cost at most $256/C$. Thus acceptance is
at least $1/2$ without a maximum-atom check there.

## 3. Comparison of the actual and reference experiments

In the reference experiment every entry draws the original independent
proposals, without any restrictions. A previously requested node and
index always refers to the same entry. For any $b$ fixed distinct terminal
indices, with b at most polynomial in t, the actual probability of success
and any event determined by their labeled ancestries is at most the
reference probability of that event times
$$
                         2^{8Hgb}.                      \tag{3}
$$
In the reference event we can impose the distinct-parent requirements
at the top two levels on just the demanded indices. For a proof, specify
a complete labeled ancestry, including all demanded leaf draws. At
most $8Hgb$ distinct entries are demanded. In forward chronological
order each prescribed proposal has conditional probability at most twice
its reference probability. Integrate over the proposals not specified
and give failed runs probability zero for this comparison. The complete
ancestries are disjoint cylinders. Summing proves (3) without a reverse
conditioning of the forward estimate.

For one terminal entry the reference tree contains a fresh draw from
every leaf because different nodes use different lists. Its probability
of a value at most r is $O(2^{-3b_*})$ by positivity of the values and (1).
By (3), $8Hg\le b_*/512$, Markov's inequality and the success estimate, with probability
$1-o(1)$ at least $W/2$ distinct terminal values exceed r.

## 4. Specified differences and the unknown reverse space

Take $h=\lceil t\rceil$, $m_0=h^2$ disjoint ordered pairs of terminal
indices. Expose at most $h$ differences first and prescribe each
remaining difference as a signed sum of those. Fix the two top levels
in the reference experiment with the required distinct indices.
Explore the $m_0$ pairs in this order. In one new pair there are eight
distinct quarter roots. During all the explorations there are at most
$O(m_0 v)$ demanded entries. At a newly examined entry a request for
a parent index has conditional probability at most
$O(m_0v/(CK))=n^{-1+o(1)}$ to hit an already seen index in that child
pool. Count repeats even within the same exploration. By a union bound
on the positions of four such hits, the conditional probability of four
or more in one pair is at most $n^{-4+o(1)}$.

With fewer than four hits, some quarter tree in the new pair is completely
fresh and unshared. Assign every newly demanded entry to the quarter
tree first requesting it. At a hit mark the requesting tree and, if in
this pair, the tree owning the requested entry. At most six trees can
be marked. Each unmarked tree is intact. Expose the indices before the
fresh leaf draws. A fresh quarter contributes with sign plus or minus
one and has the independent leaf sum law of (1). Thus, even given the
preceding explorations, a prescribed difference has probability at most
$$
              n^{-2}2^{-3b_*}+n^{-4+o(1)}\le n^{-2}2^{-2b_*}.
$$
This uses $b_*\le t/8$. If at most h differences were prescribed
freely, at least $m_0-h\ge m_0/2$ were constrained. Apply (3) with
$b=2m_0$. Its factor is at most $2^{b_*(m_0-h)}$, so reducing the
saving per constrained edge from $2b_*$ to $b_*$ absorbs the full
comparison cost. This proves the hypothesis of
[SUMSET-WITNESSES](SUMSET-WITNESSES.md) with parameter $b_*$.
Taking just one initial
difference and requiring equality to it for all remaining pairs also
shows by the union bound over at most $n^{2m_0}$ lists that no such
matching occurs, with failure probability at most
$2^{2t-b_*(m_0-1)}=o(1)$. The fixed nonzero difference graph on
distinct values has indegree and outdegree at most one, so a greedy
matching gives multiplicity at most $3m_0$ for every nonzero difference.
The witness lemma now gives (2) on a successful realization with the
stated number of high values.
