# A small-ball estimate from the gate losses

This note supplies the independent-sampling estimate for [the leading constant](PROB-PACK.md).
All logarithms have base two. We use the notation and the overlap inequality of
[ENERGY](ENERGY.md), in particular the new pivots $z_i$, larger input degrees $a_i$,
and raw parameter losses $\sum c_i\le E$ at an independent-output point.

**Lemma.** Fix $0<c<1$ and write $t=\log n$. Suppose
$(E+n)t\le c n^2$. There are constants $\gamma,\eta>0$ and $C_0,C>0$ depending
only on $c$ with the following property for all sufficiently large $n$.
For $p=\lfloor(1-\gamma)n\rfloor$ there is a probability measure $\mu$
supported on the positive pivots of $V_p$ such that
$$
     \max_v\mu(v)\le C_0/n,\qquad
     \max_v \mu^{*L}(v)\le n^{-2-\eta}
                   \quad\text{for all integers }L\ge C\log n.        \tag{1}
$$
Here $\mu^{*L}$ is the law of a sum of $L$ independent samples with law $\mu$.
The constant $\gamma$ may be taken arbitrarily small once $c$ is fixed.

## 1. Many separated groups

Choose $0<\gamma,\delta<1/10$ so small that
$$
                  1-3\gamma>\sqrt{c(1+3\delta)} .
$$
Use an integer $B$ sufficiently large in terms of these two constants, fixed
as $n$ grows. Put
$$
 s=\lfloor n/t\rfloor,\qquad u=\lceil(1+\delta)t/B\rceil .
$$

Take the first $p$ new pivots except those at gates with $z_i\le a_i$.
At each exception $c_i\ge i$ by ENERGY §1. Thus at most $\sqrt{2E}=o(n)$
pivots are omitted. The remaining set $S$ has distinct positive entries.
Each $v=z_i\in S$ carries the nonnegative density of ENERGY §2 with $d=1$.
It has integral one, is bounded by one and is supported in
$[\log v-2,\log v]$. By (4) of ENERGY,
$$
                  \int\left(\sum_{v\in S}\rho_v\right)^2\le E+n .
$$
Thus any subset whose densities are supported in a union of intervals of total
length $D$ has cardinality at most $\sqrt{D(E+n)}$, by Cauchy–Schwarz.

Let $G_0$ consist of the smallest $\lfloor\gamma n\rfloor$ entries in $S$.
After taking a group with maximum $M$, discard the remaining entries at most
$2^B M$, and take the next $s$ entries as the new group. This gives at least
$u$ further groups. Indeed, if the procedure fails, the discarded entries
lie in at most $u$ ranges $(M,2^B M]$, and their densities in intervals
of total length at most $u(B+2)$. Counting complete groups and any partial
last group gives
$$
 |S|\le\lfloor\gamma n\rfloor+us+\sqrt{u(B+2)(E+n)}.
$$
After division by $n$, the last two terms are bounded in the limit by
$(1+\delta)/B+\sqrt{c(1+\delta)(1+2/B)}$. Choose $B$ large enough that
this sum is less than $1-2\gamma$. This contradicts $|S|/n\to1-\gamma$.
Use just $G_0,\ldots,G_u$ and write $M_j=\max G_j$. In particular
$$
                         \min G_j>2^B M_{j-1}\quad(1\le j\le u).       \tag{2}
$$

## 2. Independent fair choices

Assign probability $1/2$ to the uniform distribution on $G_0$ and $1/(2u)$
to the uniform distribution on each $G_j$ with $j\ge1$. The first inequality
in (1) follows since $us$ is a positive constant times $n$, up to rounding.
It suffices to use $L=\lceil Ct\rceil$, since further convolution cannot
increase the maximum atom.

In the first $\lfloor L/2\rfloor$ samples, expose the low or high group
labels. Except with probability $2^{-\lfloor L/2\rfloor}$ there is a
sample from $G_0$. Leave the first such value unexposed, and expose all
other values in this half. The remaining independent uniform low sample
will give a factor $1/|G_0|$ after we localize the sum of the second half
to an interval of length at most $M_0$.

In each trial of the second half draw a label $j$ uniformly in $\{1,\ldots,u\}$,
a high candidate uniformly in $G_j$ and a low candidate uniformly in $G_0$.
Choose one of the two by an independent fair coin. This has exactly law $\mu$.

Let $Q=4^B$. For $C$ a sufficiently large constant, with failure probability
at most $n^{-4}$ fewer than $\lceil\delta u/4\rceil$ labels have fewer
than $Q$ trials. To verify this, write $d=\lceil\delta u/4\rceil$.
Any fixed set of $d$ deficient labels receives fewer than $dQ$ trials
in total. Its binomial count has mean
$\nu=\lceil L/2\rceil d/u\ge C t\delta/8$.
Take $C$ large enough that $dQ\le\nu/2$. The probability is at most
$\exp(-\nu/8)$ by the binomial lower-tail inequality. A union bound
over at most $2^u$ sets gives the assertion upon further increasing $C$.
We also take $C$ large enough for the first-half failure to be at most $n^{-4}$.

Keep the first $Q$ trials of each nondeficient label. Expose all labels,
candidate values and other coins. There are
$g\ge (1-\delta/4)u\ge(1+\delta/2)t/B$ kept labels. All chosen low
candidates in these trials can be added to a fixed offset. The increments
for choosing the high alternative in group $j$ lie in
$$
                       ((2^B-1)M_{j-1},\,M_j].                     \tag{3}
$$
This holds for every outcome of the exposed variables.

## 3. Counting without carrying between groups

Conditional on the candidate values, the high choices for each kept label
can be generated by an independent uniform permutation of its $Q$ trials
and an independent $K_j\sim\operatorname{Bin}(Q,1/2)$. Take the first
$K_j$ trials in that permutation. Each subset of size $k$ has probability
$\Pr(K_j=k)/\binom Qk=2^{-Q}$. Expose the permutations. The only remaining
random variables in these groups are the independent counts.

Partition $0,\ldots,Q$ into successive blocks of $H=2^{B-2}$ integers,
with a possibly shorter last block. Fix one block for each count. Inside
this choice of blocks, at most **one** count vector can give a sum in
any prescribed interval of length $M_0$. In fact if $j$ is the last
differing index, (3) gives a difference greater than $(2^B-1)M_{j-1}$ there.
The total possible difference from earlier indices is at most
$$
                 H\sum_{a<j}M_a\le\frac{H M_{j-1}}{1-2^{-B}} .
$$
The gap exceeds $M_0$ for $B\ge3$.

Write $p_k=2^{-Q}\binom Qk$. Over the blocks the sum of the largest
probabilities is at most $1/H+2\max_k p_k$. For example extend by zeros
to complete the last block. On each block the maximum is at most its
average plus its total variation, and the total variation of the whole
unimodal sequence is at most twice its maximum. Also
$$
     \max_k p_k=\prod_{a=1}^{Q/2}(1-1/(2a))
                    \le (1+Q/2)^{-1/2}.
$$
Thus the probability of hitting an interval of length $M_0$ is at most
$(8\cdot2^{-B})^g$ by summing over all choices of blocks.
Take $B$ large enough that $(1-3/B)(1+\delta/2)>1+\delta/4$.
This bounds the interval probability by $n^{-1-\delta/4}$.

Finally the unexposed low sample is independent and can complete any
fixed sum in at most one way. The atom bound is therefore
$$
          2n^{-4}+\frac{n^{-1-\delta/4}}{\lfloor\gamma n\rfloor}
                          \le n^{-2-\eta}
$$
for all sufficiently large $n$, for example with $\eta=\delta/8$.
No assumption of comparable sizes **within** a group was used.
