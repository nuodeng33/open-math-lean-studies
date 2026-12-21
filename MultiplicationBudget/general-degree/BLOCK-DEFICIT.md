# An error of order $m^2(\log\log m)^2/(\log m)^2$ without a degree cap

**Theorem.** For real, same-degree Euclidean approximation in
[MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md),
write $T_m=\log_2 m$. Then
$$
             m^2-d(m)=\frac{m^2}{T_m}
                  +O\!\left(\frac{m^2(\log_2 T_m)^2}{T_m^2}\right).
                                                                    \tag{1}
$$
All intermediate degrees and cancellations are allowed. As elsewhere,
the upper bound on the deficit follows from [GENERAL-TAPERED](GENERAL-TAPERED.md)
and is stronger than the estimate here. All logs in this proof have base two.

The argument prepares distributions of sums **while the prefix is growing**.
Once a distribution is prepared, its values stay available as pivot degrees.
The cost for choosing inputs below a threshold excludes parameter losses
already paid for the degrees of the factors. Ordinary steps keep contributing
to the degree count. We use a final sumset estimate that holds for every
possible set of degrees in the reverse space.

## 1. Choosing the two cuts

Use [ROBUST-GROWTH §1](ROBUST-GROWTH.md) for the point with algebraically
independent output coefficients, its irredundant gate count $n$, target
degree $r$, and raw losses $c_i$. Set
$$
 t=\log n,\quad v=\log t,\quad K=n/t,\quad
 E=n^2+4n+1-r,\quad E_p=\sum_{i=1}^p c_i,\quad a=t-E/K^2.
$$
It suffices to show that $a$ is bounded above by $O(v^2)$.
Suppose instead that $a/v^2\to+\infty$ along a sequence of such points.

As in [QUANTITATIVE §1](QUANTITATIVE.md), take $s=a/16$ and double it
until $a+(E-E_p)/K^2\le16s$, where $p=n-\lfloor sK\rfloor$.
Put $S=sK$ and $k=n-\lfloor S/2\rfloor$. We have
$$
    s/v^2\to\infty,\quad s\le t/8,\quad
    8s\le a+(E-E_p)/K^2\le16s,\quad p\ge 7n/8.                       \tag{2}
$$
Call a gate available if $c_i\le128K$. At least $S/4$ gates in $(p,k]$
are available. In the original first $p$ gates at most $n/128$ are
unavailable, since $\sum c_i\le E\le tK^2$.

Use [PROB-PACK §1](PROB-PACK.md) and the relative cut argument of
[QUANTITATIVE §1](QUANTITATIVE.md). For the recorded reverse space $U$
at $k$, all projective specializations of the data satisfy
$$
             \dim U\ge S/2,\qquad
             \dim((V_k U+P_r)/P_r)\le E-E_p\le16sK^2 .              \tag{3}
$$
In particular, we keep the original numbers $c_i$ and the original
dimension bound even though the specialized spaces need not arise
from a program with independent output.

## 2. Building the distributions before the first cut

In the subsequence of available gates through $p$, of length $N$,
form consecutive blocks of sizes $n_j=\lfloor N/2^j\rfloor$ for
$1\le j\le g$, where $g=\lfloor\log(64N/S)\rfloor$.
There are $O(v)$ blocks, with
$$
   S/64-1\le n_g\le S/32,\qquad
   N-\sum_{j=1}^g n_j\in [N/2^g,N/2^g+g].
$$
The remaining available gates form one last interval used for preparation.
Call $L_j=n_j/K$. Thus $L_j\le t$ and $\min_j L_j/v^2\to\infty$.

Take arbitrary extensions at unavailable gates. In the first block take
ordinary extensions at all its gates, as defined in [LOCAL-FLAG](LOCAL-FLAG.md).
In each further block prepare a distribution from the preceding block by
[BLOCK-TRANSFER](BLOCK-TRANSFER.md). For the $g$-th preparation use the
last interval, taking just the first $\lfloor n_g/2\rfloor$ gates there.
All available gates not used for sampling can be taken ordinary.
The preparation for block $j$ uses between $L_jK/4$ and $L_jK$
available gates, in the interval immediately following that block.

In detail, after block $j$ take the set of new pivots at its ordinary steps.
Remove the largest $\lceil128K\rceil+1$ of these pivots. Let $\mathcal P_j$
be the remaining set of $P_j$ positive integers, and $\mu_j$ its uniform
measure. The removed pivots are still present in the prefix and ensure
the initial degree requirement in BLOCK-TRANSFER. We have
$n_j/2\le P_j\le n_j$ for every $j$ since the preceding preparation in
this block used only $O(Kv)$ sampling steps. The sets $\mathcal P_j$
are disjoint by nesting. The preparation produces a law $\nu_j$ on actual
pivots at its end. This defines the construction in chronological order.
The ordinary choices in a later block and hence $\mathcal P_{j+1}$ can
depend on all the preceding samples.

Let $R$ be the sum of $e_i/K^2$ over the ordinary available steps through
$p$. The preparation intervals are disjoint, so the sum of the corresponding
$R_j$ in the statements of BLOCK-TRANSFER is at most $R$.
Here $R\le t$. We can fix **one** successful realization of each preparation
in sequence, as the lemma holds for every admissible history.
For this fixed list, for each $j$ there is an integer $q_j\ge2^{70}L_jv$
and a probability measure $\sigma_j$ such that
$$
       \nu_j^{*64}\le F_j(\mu_j^{*q_j}*\sigma_j+n^{-4}),\quad
       F_j\ge1,\quad \log\prod_j F_j\le R/16+O(v^2).                  \tag{4}
$$
The inequality is pointwise on the integers. We also have
$\|\nu_j*\nu_j\|_\infty\le1/(K L_j^{0.9})$, and a set of at most
$\lceil128K\rceil$ values has $\nu_j$-mass at most $1/100$.

## 3. Recovering the concentration of all ordinary steps

Write $\mathcal P=\bigcup_j\mathcal P_j$, $P=|\mathcal P|$, and let
$\mu$ be uniform on $\mathcal P$. Write $bK$ for the number of unavailable
gates through $p$. Define $E_*$ as the sum of the actual charges $\ell_i$
at the ordinary steps retained in $\mathcal P$. We have
$$
   P\ge n- S-S/16-bK-O(Kv^2),\qquad
   E_*\le E_p-128bK^2-RK^2.                                         \tag{5}
$$
The omissions consist of unavailable gates, the last interval, sampling
steps and the removed largest pivots of each block. For the second bound
each ordinary step contributes $\ell_i=c_i-e_i$. Even at omitted ordinary
steps we may still subtract $e_i$ since $\ell_i\ge0$.
There is no charge assigned to a specially requested product in $E_*$.

The localized density estimate in [PIVOT-CONCENTRATION](PIVOT-CONCENTRATION.md)
holds with $P,E_*$ in place of its prefix count and loss. Indeed it is
an estimate for arbitrary subfamilies of the retained pivots. Their
ordinary lifts satisfy the overlap and exceptional-gate bounds by
LOCAL-FLAG, even when a product was in the preceding span. This is the
only input concerning pivots needed in the Fourier argument.
By (2), (5) and $s/v^2\to\infty$,
$$
\begin{aligned}
 \frac{P^2}{E_*+P}
 &\ge \frac{2P}{K}-\frac{E_*+P}{K^2}\\
 &\ge t+a+(E-E_p)/K^2-2(1+1/16)s+126b+R-O(v^2)-o(1)\\
 &\ge t+5s+R .
\end{aligned}
$$
The minimum with $2t$ is at least $t+4s+R/2$, since $s\le t/8$ and
$R\le t$. With $q=\lceil 2^{64}tv\rceil$ this gives
$$
                   \|\mu^{*q}\|_\infty\le
                    O(t)n^{-2}2^{-4s-R/2}.                          \tag{6}
$$

To pass from $\mu$ to prescribed block counts, use the multinomial
expansion with probabilities $P_j/P$. Here $P\ge n/2$ for large $n$.
The mean count in block $j$ is at most $2^{66} L_jv$.
By the binomial upper tail and a union bound, with probability at least
$1/2$ all counts are at most $q_j$. There are at most $(q+1)^g$ count
vectors. Some such vector has probability at least $2^{-O(v^2)}$.
All terms in the expansion are nonnegative, and convolving with more
probability measures cannot increase the largest atom. Thus the convolution
of the $\mu_j^{*q_j}$ has largest atom at most $2^{O(v^2)}$ times (6).

Convolving (4) successively gives
$$
                   \left\|\mathop{*}_{j=1}^g\nu_j^{*64}\right\|_\infty
                       \le n^{-2}2^{-3s}.                           \tag{7}
$$
Indeed the accumulated additive error is at most $gn^{-4}\prod_j F_j$:
at each replacement convolve the error with the remaining probability
measures before doing the next replacement. The bound follows from (6),
$R\le t$, $s\le t/8$ and $v^2=o(s)$. The use of a multinomial expansion
refers to the fixed measures. It does not assume independent histories for
the prepared pools.

## 4. A short final tree

After this realization, in the available part of $(p,k]$ put
$$
               W=\left\lfloor2^{-22}K\min(s/v,s^{4/5})\right\rfloor .
$$
Then $W/K\to\infty$, $W^2/(sK^2)\to\infty$, and $W=n^{1-o(1)}$.
Build a complete binary tree with four identical quarter trees. The
leaves of a quarter tree are 64 copies of each law $\nu_j$, padded
to the next power of two using more copies of $\nu_1$. Arrange equal
laws in sibling pairs. There are $O(v)$ leaves overall, at most $512g$.
The sum of independent leaves in one quarter has maximum atom at most
$n^{-2}2^{-3s}$ by (7).

Each internal node is built as a new pool of $W$ sums, except the two
children of the root and the root itself, which have sizes
$\lfloor W/8\rfloor$ and $\lfloor W/64\rfloor$ respectively.
The cost is less than $S/4$, since $g\le2v$ for large $n$.
Build from the bottom up, with the usual permitted-pair condition of
PROB-PACK §1. At a lowest internal node propose independent draws
from the two leaf laws. Higher nodes propose independently uniform
indices from the two child pools. As in PROB-PACK §2, require that sums
in any single pool be distinct. At the top two levels require in addition
that the parent indices used from each child pool be distinct within
that child pool.

The probability of acceptance at a gate is at least $1/5$ for large $n$.

* At the lowest nodes forbidden degrees cost at most $2/100$ and
  duplicate sums cost at most $W/(K L_j^{0.9})=o(1)$, since
  $L_j\ge s/64-o(1)$ and sibling laws are identical.
* Higher up the child pools have distinct values, and the probability
  lost to forbidden degrees is $O(K/W)=o(1)$. For two pools of size $W$,
  possibly with different sets of values, sorting both still gives the
  disjoint increasing chains of PROB-PACK §2. Thus at least
  $\lfloor W^2/4\rfloor$ pairs avoid any $W$ forbidden sums.
* At the two top levels, when the child size is $N$ and the new size
  $N'\le N/8$, the two index exclusions and the sum exclusion together
  cost at most $3N'/N$. The two children have separate lists of indices.

Use the experiment conditioned on acceptance at each gate separately.
For a prescribed list of $b'$ distinct terminal indices, with $b'$ at
most any fixed power of $t$, the probability of a labeled ancestry event
is at most the independent proposal probability times
$$
                           5^{O(b'v)}=2^{o(b's)} .                   \tag{8}
$$
Each terminal has at most $O(v)$ ancestors. This is the same cylinder
comparison as PROB-PACK §3. Fix the indices and bottom draws of one
complete ancestry and bound them in chronological order. Then sum over
the disjoint ancestries. Impose the top distinct-index condition only
on the demanded parent indices in the reference event.

A single terminal in the reference experiment is a sum from disjoint
subtrees. Its chance of being at most $r=O(n^2)$ is $O(2^{-3s})$ by (7).
By (8) and Markov's inequality, at least half the terminal values exceed
$r$ with probability $1-o(1)$ in the actual experiment.

## 5. Many differences, with no choice of the reverse pivots fixed in advance

Take $h=\lceil t\rceil$, $m_0=h^2$, and $m_0$ disjoint ordered pairs
of terminal indices. Expose first at most $h$ of their differences and
prescribe the others as signed sums of these. Fix the demanded top two
levels in the reference experiment with distinct parent indices in each
child pool, and explore the pairs in order.

As in PROB-PACK §4, a new pair has eight different quarter roots.
At most $O(m_0v)$ nodes in total can be demanded in all these explorations.
For a newly requested index within a child pool, the conditional probability
of hitting an already seen index at that node is at most
$O(m_0v/W)=n^{-1+o(1)}$. Thus four or more new collisions in a pair have
probability at most $n^{-4+o(1)}$. With fewer than four, marking the
requesting tree and the owner of every collided node leaves an untouched
quarter tree. Its independent sum, with coefficient $+1$ or $-1$, has
the bound (7). This remains true after fixing the preceding explorations
and all newly requested parent indices. A fresh required difference
therefore costs probability at most
$$
                 n^{-2}2^{-3s}+n^{-4+o(1)}
                     \le n^{-2}2^{-s}.
$$
As $s\le t/8$, there is ample room in this inequality. Combining with
(8) proves the hypothesis of [SUMSET-WITNESSES](SUMSET-WITNESSES.md)
with this $s$ and $m_0$ in place of its number of pairs.

In particular, with probability $1-o(1)$ there cannot be $m_0$ disjoint
ordered pairs all having the same difference. Apply that hypothesis with
one exposed difference and take a union bound over at most $n^{2m_0}$
choices. The resulting bound is $2^{2t-s(m_0-1)+o(m_0s)}$.
The fixed-difference graph on distinct terminal values has indegree and
outdegree at most one for a nonzero difference. Thus its edge count is
at most $3m_0$ by greedy matching.

Choose a realization with at least half of the terminal values above
$r$, this difference multiplicity bound, and the simultaneous conclusion
of SUMSET-WITNESSES. It has a set $A$ of $\gg W$ distinct pivots above
$r$ in the specialized $V_k$. Complete the projective data and take any
$|A|$ pivots $D'$ of the resulting $U$, possible by (3) and the tree size.
There are at least $|A|^2/17$ distinct sums in $A+D'$. All are degrees
strictly above $r$ in $V_k U$ and therefore give independent high
projections. But $W^2/(sK^2)\to\infty$, contradicting (3).

This rules out the assumed sequence. Hence
$E\ge n^2/t-O(n^2v^2/t^2)$ at every independent-output point.
As in QUANTITATIVE §5, at a dense degree such a point exists with $n\le m$.
Use $r\le n^2+4n+1-E$ and monotonicity of $x^2-x^2/\log x$ for large $x$.
This proves (1). The proof gives an error bound, without identifying the
coefficient of the next term.
