# Preparing many widely distributed pivots at vanishing net cost

The inputs are the independent-output point, raw costs and notation of
[SECOND-TERM](SECOND-TERM.md). We use its proof, [LOCAL-FLAG](LOCAL-FLAG.md),
[ROLLING-POOLS](ROLLING-POOLS.md), [COST-STABILITY](COST-STABILITY.md),
[PROB-PACK](PROB-PACK.md) and [SUMSET-WITNESSES](SUMSET-WITNESSES.md). This version does not
require any original high pivots to survive a change of earlier gates.
Logarithms are to base two.

Assume along a sequence that
$$
 t=\log n,\qquad v=\log t,\qquad K=n/t,\qquad
 E/K^2=t-v+O(1),\qquad E_p=\sum_{i\le p}c_i\le E .
$$
Take $1\ll a=o(v)$ with $a\to\infty$, and any
$f\to\infty,\ f\le a^{1/24}$. Write
$$
 p=n-\lfloor 2aK\rfloor,\qquad k=n-\lfloor aK\rfloor,\qquad
 M=\lceil Kf\rceil,\qquad h=\lceil t\rceil,\quad m_0=h^2 .
$$

**Lemma.** There is a specialization through k with M designated
distinct positive pivot degrees $W\subseteq\deg V_k$. All sampling
positions are at most k and satisfy
$$
                J=\sum_{\rm sampling}(2K-c_i)_+/K^2=o(1).           \tag{1}
$$
At every other position through k, including the head and unavailable
positions, one takes an ordinary lift with $\ell_i\le c_i$ as
in LOCAL-FLAG. The remaining $n-k$ positions are still free to
specialize and can all be taken ordinary. Every pivot in W persists.
The joint record includes the reverse spaces $U_q$ for *all* cuts q.
The first $\lceil128K\rceil+1$ positions may be kept exactly as in
the original point. We can also record the individual lines of all
nonzero sensitivities to the products, as used in
[the tail estimate](REVERSE-TAIL.md).

More precisely, one may first fix a preparation through p, with
$T_*\ge t+v-O(a)$, and then use a random terminal tree. For every
fixed list of $m_0$ disjoint ordered pairs of the M output labels,
expose $m_1\le h$ differences first and prescribe each remaining
difference as a fixed signed sum of these. The probability of the
resulting equalities is bounded by
$$
                2^{O(m_0)}
                  \big(n^{-2}2^{O(a)}\big)^{m_0-m_1}.               \tag{2}
$$
The single-pair factor holds conditionally on preceding explorations
in the independent reference experiment. It need not hold after
conditioning the entire actual experiment. With probability $1-o(1)$
each nonzero difference has multiplicity at most $3m_0$ and
$$
           |A+D'|\ge |A|^2/17
$$
simultaneously for subsets $A\subseteq W$ of size at least
$n/t^{C_0}$ and every integer set $D'$ of the same size, for
any prescribed fixed $C_0>1$. Moreover for each fixed $\delta>0$,
uniformly over all sets D of $\lceil\delta K\rceil$ integers,
$$
                       |W+D|=(1-o(1))M|D|.                         \tag{9}
$$
No lower bound by r on W is asserted.

## 1. Projective data and ordinary charges

Record all the $U_q$ as additional Grassmannian points **after**
the input lines and the entire flag. The joint point's irreducible
projective locus projects onto the same prefix loci as in PROB-PACK
§1, since the projections are closed and contain the original point.
The special choices and the generic next-step ordinary lifts of
LOCAL-FLAG extend to this joint record. For each $p'\le q$ we have
in every completion, with $l_q=2(n-q)$,
$$
  \dim U_q\ge l_q-\frac{E-E_{p'}}{q+2},\qquad
  \dim((V_qU_q+\Pi_r)/\Pi_r)\le E-E_{p'}.                           \tag{3}
$$
Indeed at the original point restrict the first $p'$ raw gates to
the derivation variations of SECOND-TERM §1, leaving the indicated
$l_q(q+2)$ cross variations unrestricted. The kernel and high
projection rank each cost at most $E-E_{p'}$, and the dimension
record and the rank upper bound persist. This argument can be used
for every cut without revealing the $U_q$ during the experiment.

Every ordinary subsequence admits the ENERGY accounting with
$\ell_i$. In applying the bounded-degree form with lower threshold d,
retain $a_i<z_i\le 2a_i$ when $z_i-a_i\ge d$, and also retain
$z_i>2a_i$ when $z_i/2\ge d$, using the unit interval for the
latter. If the latter test fails then $a_i<d$, so that the omitted
gate pays at least $(i-d)_+$ from $h(a_i)$. This includes scalar
inputs and the possible projective lift above the product. All other
omissions pay the same lower bound by LOCAL-FLAG. The overlap and
discard arguments of ENERGY §§2–3 therefore apply. Ordinary choices
at unneeded gates cause no additional prohibitions in subsequent
steps. Sampling a sum already in the old space still makes the
demanded value available.

## 2. Bounds for any slowly growing tail length

First take any $s\to\infty,\ s=o(v)$, and use the cuts
$p_s=n-\lfloor sK\rfloor,\ k_s=n-\lfloor sK/2\rfloor$.
Then eventually
$$
                       E-E_{p_s}\le16sK^2 .                         \tag{4}
$$
Otherwise double s on a violating subsequence until the bound holds.
The stopping value $s'$ is at most $t/8$ since $E\le tK^2$,
and by monotonicity
$8s'<(E-E_{p_{s'}})/K^2\le16s'$.
The proof of SECOND-TERM §§1–4 gives a contradiction. Its only needed
surplus for (5) there is
$$
  t-v-E/K^2+(E-E_{p_{s'}})/K^2-2(1+1/16)s'\ge 5s'
$$
eventually. All later estimates use only that surplus, the upper
tail bound, $s'\to\infty$ and $s'\le t/8$.
Thus (3) at $p_s,k_s$ gives reverse dimension at least $sK/2$
and high rank at most $16sK^2$. At least $sK/4$ positions in
$(p_s,k_s]$ have $c_i\le128K$, called available.

Run SECOND-TERM §2 through $p_s$, using ordinary choices at every
unused position. The omitted first $D=\lceil128K\rceil+1$ gates
are ordinary too. In this initial segment we may keep the actual
gates, using their actual charges as in ENERGY. Split the subsequent available positions into
the same halving blocks, with final length between $sK/64-1$
and $sK/32$ and remainder at most $sK/16$. The sources and
preparations are exactly those of SECOND-TERM §2. In all source
lists, their union and the minimizing subset I, only ordinary gates
with $i>D$ and $c_i\le128K$ are eligible. The retained head and
unavailable gates preserve their flag data but never enter a source.
Fix successful
preparations of ROLLING-POOLS. In particular the number of sampling
gates used in a preparation at scale L is $O(KL^{1/20})$.
Use $R,J_s$ for its cumulative ordinary unused charges and net
sampling cost as there, with R including only the ordinary available
positions after D through $p_s$. Put
$$
 U_0=\sum_{D<i\le p_s,\ c_i>128K}(c_i-2K)/K^2.
$$
Choose the minimizing I in the **unclipped** definition of the exponent
of ROLLING-POOLS, even when it exceeds $2t$, and let $Q,b$ be
as in SECOND-TERM §3. Its accounting (5)–(6) gives
$$
 T_{\rm raw}\ge t+v-3s+R+U_0+Q+6b-J_s-O(1),
 \qquad T_*=\min(2t,T_{\rm raw}).                                 \tag{5}
$$
Here $2p_s/K-E_{p_s}/K^2\ge t+v-2s-O(1)$, and we kept the full
gain from omitting unavailable positions after D.

The deficient-window proof of SECOND-TERM §3 gives
$J_s=o(s+R+Q+b)$. It only uses the minimizing set and the
localization bound there, independently of the value of the minimum.
In detail a largest deficient scale Z rules out
$s+R+Q+b\le Z^{3/10}$ along any subsequence by the two-cut
localization and COST-STABILITY. Then $J_s=O(1+Z^{1/20})$ suffices.
With no deficiency $J_s=O(1)$ already suffices here.

Consequently
$$
               R+U_0+Q+b=O(s),\qquad T_*\ge t+v-O(s).              \tag{6}
$$
If the first bound failed, on a subsequence the sum divided by s
would tend to infinity. Then (5) gives
$T_*\ge\min(2t,t+v+4s+R/2)$.
ROLLING-POOLS (1) would imply
$\|\nu^{*H}\|_\infty\le n^{-2}2^{-3s}$, $H=2^{16}$,
since the factor $t/P\le 2^{v+1}/n$ and the exponent
$o(1)(R+1)$ are paid for, also in the clipped case with $R\le t$.
The ordinary terminal contradiction of SECOND-TERM §4 then fits in
the reserved $sK/4$ available positions. Its high set has size
$\gg Ks^{0.7}$, contradicting (3). This reasoning is valid for
any successful fixed preparation satisfying ROLLING-POOLS, before
spending the reserved positions. In particular the accumulated law
in the actual case satisfies
$$
                    \|\nu^{*H}\|_\infty\le n^{-2}2^{O(s)} .          \tag{7}
$$

## 3. An auxiliary preparation controls the original costs

The strengthening to (1) uses a separate instance of §2 with
$\sigma=a^{1/10}$ in place of s. None of its specialized spaces
will be used in the main experiment. Only a statement about the
unchanged original costs will be transferred.

Fix any constants $c,C>0$. For scales $ca\le L\le t$, consider
arbitrary chronological intervals I' before or at k, starting at
least at $n-CLK$, of length
$$
                       B\ge cLK/(\log L)^2.
$$
Allow also the subsequence of available positions in such an interval,
using the same lower bound on its size. Uniformly in these choices,
the fraction with $c_i/K$ in any interval J' is
$$
                |J'\cap[0,2]|/2+o(L^{-1/12}).                      \tag{8}
$$

To prove this, take the minimizing I of the auxiliary preparation.
As $\sigma=o(a)$, the intervals end before $p_\sigma$.
The initial delay and held-out pivots cost $O(K)$ positions.
The remainder, unavailable positions and extra omissions of I cost
$O(K\sigma)$ in total, by (6). Indeed every unavailable position
after D contributes more than $126/K$ to $U_0$.

In the interval there are only $O(KL^{1/20})$ auxiliary sampling
positions. To see this, any preparation at scale $L'$ meeting
the interval uses a block of the auxiliary available subsequence
whose **end** is at distance $O(LK)$ in positions from $p_\sigma$.
If the block is the remainder, $L'=O(\sigma)$. Otherwise the block
immediately follows the source block at scale $L'$, and the available
length still following this block is $\gg KL'$, by the geometric
block lengths and the remainder lower bound of SECOND-TERM §2.
Thus $L'=O(L)$, and we can sum $O(K(L')^{1/20})$ over all such
scales. An interval extending into the first source block poses
no problem since that block has no sampling.

Localize the auxiliary I at the two time cuts bracketing the interval
as in SECOND-TERM §3. To include intervals that start before the initial
delay, use the cut just after D instead and discard at most D positions.
Split its log support at the two current D-th largest positive pivots.
Subsequent members have lower support endpoint above or at the cut,
since their available ordinary lifts satisfy
$\min(b_i,z_i-a_i)\ge M_{\rm cut}$.
At each cut discard at most $D-1$ earlier pivots above the threshold.
For each of the three remaining pieces use the part of the covering
set $A_I$ in its log interval. The pieces have nonnegative defects
$$
         \mathcal R(Y,A;\ell)
               =\sum_{j\in Y}(\ell_j+2)-2K|Y|+K^2|A|
$$
by ENERGY. Their sum is at most $(Q+O(1))K^2$ since the discarded
entries can add at most $4KD$. For the middle subfamily Y restore
$c_i$ instead of $\ell_i$, adding at most $RK^2$.
It follows by (6) that its defect is $O(\sigma K^2)$.

The omitted proportion is therefore
$O((\sigma+L^{1/20}+1)(\log L)^2/L)=O_c(L^{-9/10}(\log L)^2)$.
In COST-STABILITY the defect divided by $|Y|K$ is
$O_c(L^{-9/10}(\log L)^2)$ as well. Its interval estimate and
restoration of the omitted positions prove (8), since
$L^{-9/40}\sqrt{\log L}=o(L^{-1/12})$.
The proof is simultaneous over the indicated windows, using a single
successful auxiliary preparation.

## 4. Main schedule and vanishing charge

Start the main experiment afresh with $s=2a$ in §2.
For every ROLLING-POOLS candidate window at scale L, the first
position lies within $O(LK)$ original positions of n. In available
positions this follows from the halving schedule and $L\gg a$.
Unavailable positions after D through p number $O(aK)$ by (6),
and the rest after p number at most $2aK$.
Every candidate window has size $\gg LK/(\log L)^2$.
Thus (8) applies with absolute choices of c and C. Its proportion
in $(2-\theta_j,2-\theta_j/2)$ is
$\theta_j/4+o(L^{-1/12})$, with $\theta_j\ge L^{-1/12}$.
Every window is nondeficient. This conclusion uses the original
costs and holds independently of which successful preparations
are retained in the main experiment.

It follows that the main preparation cost tends to zero, not just
that it is bounded. Indeed for $u=\log L$ the sum of its nondeficient
window costs at scale L is bounded in ROLLING-POOLS §2 by
$$
                 O(u L^{-5/96}+u^5 2^{-c' u^{2/5}})
$$
for absolute $c'>0$. Sum over the geometrically separated scales
whose smallest tends to infinity. Fix one successful preparation.
It gives $T_*\ge t+v-O(a)$ and (7) with $s=2a$.
The charging and the choices of gates used no changes to the initial
projective data or the exponent estimate in WEIGHTED-FOURIER.

Apply (8) once more to the consecutive time window $(p,k]$ of
length $aK+O(1)$. Take as eligible positions there just those
with costs divided by K in $(2-a^{-1/12},2-a^{-1/12}/2)$.
There are $\gg Ka^{11/12}$ such positions. The last tree uses
$O(HM)$ of them, costing
$$
                   O(Hf a^{-1/12})=o(1)
$$
in (1). Their timing can be fixed before the tree experiment.
Use ordinary choices throughout the rest, including between
eligible positions and through k. The final $aK+O(1)$ positions
have not been used.

## 5. Terminal labels and the forest bound

Use one tree with $4H$ leaves bearing the accumulated law $\nu$.
Give the root M entries, its two children $8M$ each, and every
other internal node $64M$. These entries each use one eligible
gate. At the bottom propose independent pairs from $\nu$ and
higher up propose a uniform index in each child independently.
Require admissible input degrees and distinct sums within each pool.
At the top two levels also require each child index to be used
at most once there. Condition on acceptance separately at each gate.

From ROLLING-POOLS the law has mass at most $10^{-3}$ on sets
of size $\lceil128K\rceil$ and
$\|\nu*\nu\|_\infty\le1/(K(2a)^{0.85})$ eventually.
The first fact also follows from its empirical bound (4) with
the ceiling. Thus duplicate costs at the bottom are $O(f/a^{0.85})$.
At equal-size higher steps the increasing-chain bound of PROB-PACK §2
retains at least one quarter of all pairs up to rounding after the
sum test, and forbidden degrees cost $O(1/f)$.
At each top step the combined sum and index exclusions cost at most
$3/8$ and the degree exclusions are $O(1/f)$.
All acceptance probabilities are at least $1/5$ for large n.
This part uses the unrestricted choice of PROB-PACK §1.

For the $2m_0$ demanded root indices, the forward cylinder
comparison of PROB-PACK §3 costs at most
$5^{8Hm_0}=2^{O(m_0)}$. Unused ordinary steps are taken
chronologically. Demand distinct indices at the top two levels only
on the indicated ancestry in the independent reference experiment.
Fix those proposals. Explore the pairs in the order of (2).
Each new pair starts with eight distinct quarter roots. There are
$O(Hm_0)$ indices in all explorations, so at a new request the
conditional collision probability is $O(Hm_0/M)=n^{-1+o(1)}$.
The probability of four or more new collisions in that pair is
$n^{-4+o(1)}$. With at most three, marking the requester and
the first owner in the current pair leaves one untouched quarter,
as in PROB-PACK §4. Reveal the indices before the fresh leaf values.
After all other quarters are evaluated, the untouched one contributes
with coefficient $1$ or $-1$ and law $\nu^{*H}$.
Together with (7) this proves (2).

Finally the number of possible endpoints is M, even though the
original program has n gates. Since $a=o(v)$ and $f\le a^{1/24}$,
$$
         n^{-2}2^{O(a)}\le M^{-2}2^{-v}
$$
eventually. In SUMSET-WITNESSES §3 use $4^{m_0}M^{2m_0}$ possible
certificates. The union bound is
$2^{2h\log M-v(m_0-h)+O(m_0)}=o(1)$.
Taking one exposed difference and prescribing every other one to
equal it gives the same conclusion for repetitions. The matching
argument then bounds every nonzero difference multiplicity by
$3m_0$. The deterministic extraction in SUMSET-WITNESSES §2 now
applies simultaneously to all the stated subsets and all D'.
For (9) put $B=|D|=\lceil\delta K\rceil$. If
$|W+D|\le(1-\eta)M B$ for some fixed $\eta>0$, Cauchy's inequality
gives a second moment at least $MB/(1-\eta)$. Run the same
deterministic extraction with the two sizes distinct. For each sign
the sets of D endpoints at different centers intersect in at most
$3m_0$ elements. Thus centers with more than $B^{2/3}$ endpoints
contribute at most $2B^2$ to the second moment for that sign, just
as in SUMSET-WITNESSES §2. Remove both sets of heavy witnesses and
the $MB$ diagonal entries. Thinning at each pair of D endpoints
retains $\gg_\eta MB\gg B^2$ witnesses, where the ratio to $B^2$
tends to infinity. A uniform h-element subset of D selects in
expectation more than $2h^2$ of them for all large n. The expected
number of conflicts in their W endpoints is at most
$$
        3m_0 B^2\big(2B^{5/3}(h/B)^4+8B^{2/3}(h/B)^3\big)=o(1).
$$
The choices of a new mate for a shared W endpoint are counted in D,
so this estimate uses B, not M, throughout. This would give the
very same already excluded forest certificate on h vertices. This
argument is deterministic once the certificates are excluded, hence
uniform in D. The very same event works for every fixed $\delta>0$.
This proves (9) and the lemma.
