# Two terms of the deficit for the unrestricted MF-25 problem

Let $d(m)$ be defined by the [real same-degree Euclidean problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md). The initial registers are $1,X$, linear combinations are free, and at most $m$ nonscalar multiplications are allowed. In the approximation defining $d(m)$ the output has the target degree. There is **no restriction** on intermediate degrees or cancellations.

**Theorem.** Put $T=\log_2 m$. Then
$$
\begin{aligned}
   m^2-d(m)
       &=\frac{m^2}{T+\log_2 T}+O\!\left(\frac{m^2}{T^2}\right)\\
       &=\frac{m^2}{T}-\frac{m^2\log_2 T}{T^2}
                                   +O\!\left(\frac{m^2}{T^2}\right).
\end{aligned}                                                       \tag{1}
$$
Equivalently, $m^2/(m^2-d(m))=\log_2 m+\log_2\log_2 m+O(1)$.
This does not identify the bounded remainder or give a formula at a fixed budget.

The construction in [GENERAL-TAPERED](GENERAL-TAPERED.md), building on
[Hernandez's method](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/hernandez-mf25-2026-12-01/SOLUTION.md),
gives the upper bound on the deficit. Even its auxiliary gates can
remain below or at the output degree for the top-degree target, by
[ENERGY §5](ENERGY.md). We prove the matching lower bound in the
unrestricted model. The proof is classical. All logarithms are to base two.

## Ingredients and proof route

* Start with [ROBUST-GROWTH §1](ROBUST-GROWTH.md), using
  [Khan's independent-output idea](https://github.com/akhan343/Mathematics/blob/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/polynomial-evaluation/mf25.pdf).
  For the specialization use [PROB-PACK §1](PROB-PACK.md) and
  [LOCAL-FLAG](LOCAL-FLAG.md).
* Each ordinary new pivot supplies a unit of mass on the log-degree
  axis. [ENERGY §§1–2](ENERGY.md) and [COST-STABILITY](COST-STABILITY.md)
  relate efficiency in this estimate to the distribution of parameter
  costs in chronological order.
* [ROLLING-POOLS](ROLLING-POOLS.md) constructs a single probability law
  from successive intervals, using [WEIGHTED-FOURIER](WEIGHTED-FOURIER.md)
  and the frequency covering in [PIVOT-CONCENTRATION §3](PIVOT-CONCENTRATION.md).
  At most a bounded number of units in the effective exponent can
  be lost without a compensating gain somewhere else.
* [SUMSET-WITNESSES](SUMSET-WITNESSES.md) will give a contradiction
  simultaneously for every specialization of the reverse space.

We include the final sampling argument for one law below. The earlier
growth, one-half and block estimates are not assumed in proving (1).

## 1. A hypothetical countersequence

At an independent-output point let $n$ be the number of irredundant
products, $r$ the output degree, $V_i$ the successive spaces, and
$P_j$ the space of polynomials of degree at most $j$. Write
$$
 t=\log n,\qquad v=\log t,\qquad K=n/t,\qquad E=n^2+4n+1-r .
$$
The original losses $c_i$ of raw input parameters satisfy
$E_p=\sum_{i\le p} c_i\le E$. We show
$$
                       E/K^2\ge t-v-O(1).                            \tag{2}
$$
Assume to the contrary that on a sequence with $n\to\infty$,
$$
                       a=t-v-E/K^2\longrightarrow+\infty .
$$

Start with $s=a/16$, write $p=n-\lfloor sK\rfloor$ and double $s$
until $a+(E-E_p)/K^2\le16s$. The quantity tested on the left is
nondecreasing in $s$ and is at most $t$. Thus with $S=sK$ and
$k=n-\lfloor S/2\rfloor$,
$$
 s\longrightarrow\infty,\quad s\le t/8,\quad
 8s\le a+(E-E_p)/K^2\le16s,\qquad p\ge7n/8 .                        \tag{3}
$$
Call positions with $c_i\le128K$ available. At least $S/4$ positions
between $p$ (exclusive) and $k$ (inclusive) are available, since the
total loss after $p$ is at most $16sK^2$.

Use the joint projective records of [PROB-PACK §1](PROB-PACK.md)
with cut $k$. In a limiting flag a product can fall in the old space
even though the recorded space gains a new direction. Its new pivot
can then exceed the product degree. We always use the extended
ordinary-gate convention of [LOCAL-FLAG](LOCAL-FLAG.md), in particular
the unit interval when $z_i>2a_i$. Let $U$ be the recorded span of the $l=2(n-k)$ reverse
sensitivities to the input slots of the gates after $k$.
Every specialization of these records satisfies
$$
                 \dim U\ge S/2,\qquad
                 \dim((V_k U+P_r)/P_r)\le16s K^2.                  \tag{4}
$$
Indeed in the original parameter space restrict the first $p$ gates
to the variations of their weights given by field derivations over
$\mathbb Q$. This costs exactly $E_p$ dimensions by ROBUST-GROWTH §1.
The other weights are unrestricted. The Jacobian image still contains
$P_r$ since every output coordinate derivative used to prove this
inclusion is still permitted. Therefore its kernel and its high
projection rank are each at most $E-E_p$. In particular the
$l(k+2)$ unrestricted variations from the first $k+2$ registers to
the later input slots have image $V_k U$ of dimension at least
$l(k+2)-(E-E_p)$. Hence
$\dim U\ge l-(E-E_p)/(k+2)\ge S/2$ for large $n$.
The recorded dimension stays fixed and the rank upper bound persists
by closedness. These two conclusions hold even where the recorded limiting space no
longer agrees with the span computed from the specialized input lines.

## 2. The sources and the cost of sampling

Use the first $p$ gates. Omit the first $D=\lceil128K\rceil+1$
positions from the schedule and extend them arbitrarily. Skip unavailable
gates throughout, extending them arbitrarily as well. There are at most
$n/128$ unavailable gates in all, since $E\le tK^2$.
Write $N$ for the count of remaining available gates.
Set
$$
       g=\lfloor\log(64N/S)\rfloor,\quad
       N_j=\lfloor N/2^j\rfloor,\quad L_j=N_j/K
                         \qquad(1\le j\le g).
$$
Split this subsequence into successive blocks of lengths $N_j$ and one
remainder. The last length $N_g$ belongs to $[S/64-1,S/32]$.
The remainder has between $N/2^g$ and $N/2^g+g$ positions and in
particular at most $S/16$ for large $n$. We have $g=O(\log t)$,
$L_1\le t$, $L_j\ge(3/2)L_{j+1}$ and $L_g\to\infty$.

Make the first block ordinary. Prepare the distribution for each
block in the next block and the last one in the remainder, as in
ROLLING-POOLS. Using only the first $\lfloor N_g/2\rfloor$ positions of
the remainder is enough. Take ordinary choices at all unused available gates.
Actual pivot degrees never disappear. To define source $j$ at the end of its
block, take all ordinary pivots **so far not assigned to any source**,
except for the $D$ highest of these if present. The held-out pivots
are reconsidered at every subsequent block, so at most $D$ are permanently
lost in this way. The source maximum is at most the $D$-th largest current
pivot. Its size $P_j$ satisfies
$$
                    N_j/2\le P_j\le2N_j
$$
for large $n$. Indeed a block contains $O(K L_{j-1}^{1/20})=o(N_j)$
sampling gates from the preceding preparation, and the number of
held-out pivots changes by at most $D$. This verifies the inputs to
ROLLING-POOLS, including the disjointness of the sources. Their total
size is $P\ge n/2$ since $\sum_j O(K L_j^{1/20})=o(n)$.

For $i$ represented in the union $\mathcal P$ of the sources, use its
ordinary charge $\ell_i=c_i-e_i$. Each such gate has $z_i>a_i$ by
LOCAL-FLAG, since its index exceeds $D$ and its loss is at most $128K$.
Put $R=\sum_{\rm ordinary}e_i/K^2$ for ordinary gates in the scheduled
blocks and the remainder, including the held-out pivots. Write $J$ for
the net sampling cost of ROLLING-POOLS (1), and $Z$ for the largest
scale containing a deficient candidate window, or one if none.
Then
$$
 \begin{split}
      \frac{2P}{K}-\frac{\sum_{i\in\mathcal P}\ell_i+2P}{K^2}
       &\ge 2t-2(1+1/16)s-E_p/K^2+R-J-O(1)\\
       &\ge t+v+5s+R-J-O(1).                                      \tag{5}
 \end{split}
$$
We identify source pivots with their gate indices in sums. To see the
first inequality, start with $2p/K-E_p/K^2$. An unavailable gate costs
nothing to discard on this scale because its $c_i$ exceeds $2K$.
The initial $D$ positions and the last $D$ withheld pivots lose only
$O(1)$, and the remainder loses at most $2(S/16)/K$.
Discarding a sampling position loses at most $(2-c_i/K)_+/K$.
For every ordinary position retained one gains $e_i/K^2$.
For an ordinary position omitted in the withheld set or remainder one
can still credit $e_i/K^2$ when paying the full $2/K$ for its omission.
Finally $2P/K^2=o(1)$. The second inequality uses (3).

## 3. A deficient window would pay for itself

Use $T_*$ from WEIGHTED-FOURIER for $\mathcal P$.
Suppose first that $T_*<2t$, and choose a minimizing subset $I$.
Write $b=(P-|I|)/K$, and put $A_I=\bigcup_{i\in I}[\log z_i-2,\log z_i]$.
For any subfamily $Y$ of ordinary gates and a measurable set $A$
containing its density supports, write
$$
 \mathcal R(Y,A;c)=
     \sum_{i\in Y}(c_i+2)-2K|Y|+K^2|A| .
$$
Use the same notation with costs $\ell_i$ in place of $c_i$.
As seen by expanding the square in COST-STABILITY, this quantity is
nonnegative for either choice of costs. With $Q=\mathcal R(I,A_I;\ell)/K^2$,
the minimizing formula and (5) yield
$$
   T_*\ge t+v+5s+R+Q+6b-J-O(1).                                    \tag{6}
$$
Indeed $8t(1-|I|/P)\ge8b$ and the removed $bK$ entries can reduce
the term $2P/K$ by only $2b$.

We claim that along the sequence
$$
                    J=o(s+R+Q+b).                                  \tag{7}
$$
This holds immediately when no window is deficient. Otherwise choose
a deficient window at the largest deficient scale $Z$, which tends to
infinity because $L_g\to\infty$. Suppose on a subsequence that
$$
                        s+R+Q+b\le Z^{3/10}.                        \tag{8}
$$
That window has $N'\gg ZK/(\log Z)^2$ available positions since its
level is $O(\log Z)$. Its threshold $\theta$ is at least $Z^{-1/12}$.
In it, all but $O(K(b+s+Z^{1/20}+1))$ positions belong to $I$.
Indeed the losses are the $bK$ additional omissions, held-out
positions, possibly the remainder, and sampling positions **within
this window**. Those last positions number at most $O(KZ^{1/20})$
since this window belongs to the preparation at scale $Z$.

Here is the localization of the cost estimate. Split the indices in
$I$ at the two ends of the window (in original time). At each cut
take the $D$-th largest positive pivot of the actual current space,
say $M$. There are at least $D$ such pivots by the initial delay.
All subsequent members of $I$ have density support at or above
$\log M$ by LOCAL-FLAG and the monotonicity of that pivot.
For clarity, when $a_i<z_i\le2a_i$ the lower endpoint on the
original degree scale is $z_i^2/(4a_i)\ge z_i-a_i\ge M$.
When $z_i>2a_i$ it is $z_i/2>a_i\ge M$.
Remove from the preceding part any indices whose pivots exceed $M$,
at most $D-1$ at each cut. The three surviving parts have their
density supports in the three respective portions of $A_I$ cut at
the two log thresholds, up to endpoints. These portions partition
$A_I$ up to null sets, even if the two thresholds coincide.

Let $Y$ be the surviving middle part, $A_Y$ the corresponding portion.
Sum the three nonnegative quantities $\mathcal R$ with actual costs
$\ell$. Removing at most $2D$ entries can increase this sum by at most
$4KD$. In the middle part restore the original costs $c_i$, at price
at most $R K^2$. Hence
$$
           \mathcal R(Y,A_Y;c)\le (Q+R+O(1))K^2.                    \tag{9}
$$
Under (8) we have $|Y|\sim N'$ and the omitted fraction of the window
is $O(Z^{-7/10}(\log Z)^2)$. The ratio in COST-STABILITY satisfies
$$
                 \frac{\mathcal R(Y,A_Y;c)}{|Y|K}
                    = O(Z^{-7/10}(\log Z)^2).
$$
By its interval estimate the proportion of original costs in
$(2-\theta,2-\theta/2)$ after division by $K$ is
$\theta/4+O(Z^{-7/40}\sqrt{\log Z})$ in $Y$. This differs from
$\theta/4$ by $o(\theta)$. Replacing $Y$ by the entire window also
changes the proportion by $o(\theta)$. This contradicts deficiency,
which required fewer than $\theta/8$.
Thus (8) cannot hold on a subsequence. Since $J=O(1+Z^{1/20})$
by ROLLING-POOLS, we obtain (7).

For $T_*<2t$ we now have
$$
                    T_*\ge t+v+4s+R/2                              \tag{10}
$$
for large $n$, by (6) and (7). If the minimum defining $T_*$
is clipped at $2t$, we can instead use $T_*=2t$ directly in the next
step. This avoids any assumption on the existence of a minimizing
subset in the unclipped range.

## 4. From one law to many high pivots

The final law $\nu$ has maximum mass at most $10^{-3}$ on each set
of at most $\lceil128K\rceil$ values (by (4) in ROLLING-POOLS),
and $\|\nu*\nu\|_\infty\le1/(K s^{0.85})$ since $L_g\ge s/64-o(1)$.
For $H=2^{16}$,
$$
                        \|\nu^{*H}\|_\infty\le n^{-2}2^{-3s}.         \tag{11}
$$
Indeed combine (10) with (1) in ROLLING-POOLS. The multiplier $t/P$
is at most $2^{v+1}/n$ and the $v$ in (10) pays for this logarithmic
factor. The exponent $o(1)(R+1)$ is absorbed by $R/2$ and the
remaining $s$ bits. In the clipped case $2t$ suffices since
$s\le t/8$ and $R\le E/K^2\le t$. The additive error is negligible
in either case.

After cut $p$ use the available positions up to $k$.
One can apply [TERMINAL-TREE](TERMINAL-TREE.md) with **one** source
and both parameters $b_*=s$. We spell out the simplified argument.
Use a fixed complete binary tree with $4H$ leaves, each bearing law $\nu$.
Each internal node is a pool, each entry costs one gate. Use pool size
$W=\lfloor K s^{0.7}\rfloor$, except that the two children of the root
have size $\lfloor W/8\rfloor$ and the root size $\lfloor W/64\rfloor$.
The total is $O(HW)=o(S)$, within the available count.
At the bottom propose two independent draws from $\nu$. Higher up
propose an independent uniform index in each child. Use the allowed
degrees in PROB-PACK §1 and require distinct sums within each pool.
At the root and its two children also require distinct uses of each
child's indices at that node.

Each acceptance probability is at least $1/5$ for large $n$.
At the bottom, exclusions cost at most $2\cdot10^{-3}$ and duplicates
at most $W/(K s^{0.85})=o(1)$. At equal-size steps the increasing
chains of PROB-PACK §2 leave at least $\lfloor W^2/4\rfloor$ pairs
after excluding repeated sums, and the degree exclusions cost $O(K/W)$.
At each top step the index and sum exclusions cost at most $3/8$
together, with degree exclusions still $O(K/W)$.

Condition on acceptance separately at each gate. By the forward
cylinder comparison of PROB-PACK §3 an event on the ancestry of $b'$
specified terminal indices costs at most $5^{4H b'}=2^{O(b')}$
times its probability under independent proposals. Only the demanded
indices at the top two levels need be distinct in this reference event.
A single terminal value is at most $r=O(n^2)$ with probability
$O(2^{-3s})$ in the reference experiment by (11). With probability
$1-o(1)$ at least half the actual root values exceed $r$.

Take $h=\lceil t\rceil$, $m_0=h^2$ disjoint ordered pairs of root indices.
Expose at most $h$ differences first, prescribing each remaining one
as a signed sum of the exposed differences. Fix the demanded top two
levels in the reference experiment, and explore one pair at a time.
There are eight distinct quarter roots in a new pair and
$O(Hm_0)$ indices in all explorations. At any new parent request the
conditional probability of an index collision in that child pool is at
most $O(Hm_0/W)=n^{-1+o(1)}$. Four or more collisions in one new pair
have probability at most $n^{-4+o(1)}$. With fewer than four, marking
both the requesting quarter and the owner of a collided index leaves
a full untouched quarter, as in PROB-PACK §4. Its $H$ independent
leaves give (11), after revealing the parent indices and the leaf draws in the
other seven quarters. The two root values have not been conditioned on. Hence each prescribed difference costs probability at most
$$
              n^{-2}2^{-3s}+n^{-4+o(1)}\le n^{-2}2^{-2s}.
$$
The comparison factor $2^{O(m_0)}$ is absorbed by the extra $s$ bits
on at least $m_0-h$ differences. This verifies the hypothesis of
[SUMSET-WITNESSES](SUMSET-WITNESSES.md) with saving $s$.
Taking one exposed difference, the same estimate and a union bound
over at most $n^{2m_0}$ index lists preclude $m_0$ disjoint pairs of
equal nonzero difference with probability $1-o(1)$. Greedy matching
then bounds each nonzero difference multiplicity by $3m_0$.

Choose an outcome with these properties and the simultaneous conclusion
of SUMSET-WITNESSES. There is a set $A$ of $\gg W$ distinct pivots of
$V_k$ above $r$. Complete the projective data. By (4) the resulting $U$
has enough pivots to choose a set $D'$ of size $|A|$ among them.
The witness estimate gives $|A+D'|\ge |A|^2/17$. Every such sum is a
degree in $V_kU$ strictly above $r$. The representatives at distinct
degrees stay independent after projection modulo $P_r$. This contradicts
(4) because $W^2/(sK^2)\to\infty$.

## 5. Conclusion for the maximum

This proves (2), or
$$
 r\le n^2-\frac{n^2}{\log n}
       +\frac{n^2\log\log n}{(\log n)^2}
       +O\!\left(\frac{n^2}{(\log n)^2}\right).
$$
For any dense degree with budget $m$ the independent-output argument
provides such a point with $n\le m$. Bounded $n$ or $n<m/2$ is harmless
since $r\le n^2+4n+1$. For $m/2\le n\le m$, the displayed leading
expression is increasing for large $n$ and its error is
$O(m^2/(\log m)^2)$. This gives the upper bound on $d(m)$ in (1).
The exact real construction gives the other direction. In particular
allowing arbitrarily high intermediate degrees improves the maximum
over the degree-capped model by at most $O(m^2/(\log m)^2)$.
