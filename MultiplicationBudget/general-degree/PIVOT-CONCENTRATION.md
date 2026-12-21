# Concentration of sums of uniformly sampled pivots

Here all logarithms are to base two, except in natural exponentials.
Use [ENERGY](ENERGY.md) for the new pivot degrees $z_i$, the larger input
degrees $a_i$, and the raw parameter losses $c_i$ at a field point.
For any $n\ge16$, $1\le p\le n$, put
$$
 t=\log n,\qquad E_{\rm pre}=\sum_{i=1}^p c_i,\qquad
 T=\min\left(2t,\frac{p^2}{E_{\rm pre}+p}\right).
$$
Let $\mu$ be uniform on the p distinct new pivots
$\mathcal P=\{z_1,\ldots,z_p\}$.

**Claim.** For each integer $q\ge 2^{64}t\log t$,
$$
                 \|\mu^{*q}\|_\infty\le 2^{52}\,\frac{t}{p}\,2^{-T}.  \tag{1}
$$
The constants are absolute and deliberately loose. In particular, if
$p=\lfloor(1-\delta)n\rfloor$ with $0\le\delta<1$ fixed,
the only dependence on $\delta$ outside T is the displayed factor $t/p$.
If $p\gtrsim n$ and $p^2/(E_{\rm pre}+p)-t-\log t\to+\infty$,
(1) is $o(n^{-2})$.

## 1. Localized energy

Take any subset $I\subseteq\{1,\ldots,p\}$. If all the intervals
$[\log z_i-2,\log z_i]$, $i\in I$, lie in a union of intervals
of total length D, then
$$
                 D+2\ge (|I|-1)_+^2/(E_{\rm pre}+p).                            \tag{2}
$$
Indeed, for $z_i>a_i$ use the individual densities of ENERGY §2,
each of mass one and supported in the indicated interval.
The integral of the square of their sum is at most $\sum_{i:z_i>a_i,i\in I}(1+c_i)$
by its pair estimate. If u of the gates in I have $z_i\le a_i$,
they cost at least $(u-1)_+^2/2$ in total by ENERGY §1.
Apply Cauchy–Schwarz as in its §3. This includes $D=0$, when
there are no retained densities.

## 2. One independent small point

Split the samples in two halves (up to rounding).
Partition $\mathcal P$ in increasing order into blocks of
$h=\lceil p/t\rceil$ points, merging any shorter last block with its
predecessor. Reveal only the block indices in the first half. Let j be
the smallest revealed block index, starting from one, and take L to be
the largest pivot in that block. This j has probability at most
$\exp(-(j-1)\lfloor q/2\rfloor/t)$. Leave one sample in that block
unrevealed and fix all remaining samples in the first half.
The unrevealed sample is uniform within its block. In particular its
point probabilities are at most $1/h\le t/p$. For the total sum to equal
any prescribed value, the independent second-half sum must be in an interval
of length at most L. Conditional on the second half, at most one value of the reserved
sample can complete the sum. We will prove the bound $2^{33+16j-T}$ for this interval
probability. Indeed, with the factor $t/p$ and the displayed bound
for the law of j, the sum over blocks then gives (1), since
$2^{16}\exp(-\lfloor q/2\rfloor/t)<1/2$.

## 3. Frequency packing from good buckets

For the second half of $q'=\lceil q/2\rceil$ samples, use the characteristic function
$\phi(\xi)=\int e^{2\pi i \xi z}\,d\mu(z)$.
For an interval of length L the concentration of $q'$ samples is
$$
                   \le 16 L\int_{|\xi|\le1/(4L)} |\phi(\xi)|^{q'}d\xi .
                                                                         \tag{3}
$$
Indeed the squared sinc $(\sin(\pi x/(4L))/(\pi x/(4L)))^2$
translated to the center is at least $4/\pi^2$ throughout the interval.
Its Fourier transform is triangular, supported on the integration
domain and bounded by $4L$.

Use buckets $2^kL\le z<2^{k+1}L$, $k=0,1,\ldots$, only for
$z>L$, and write $p_k$ for their masses under the full $\mu$.
Use nonempty buckets only. Fix a phase center $\theta\in\mathbb R/\mathbb Z$
and take $\tau=2^{-24}$. Say bucket k is good at $\xi$ if strictly
more than half its points have $\|\xi z-\theta\|_{\mathbb R/\mathbb Z}\le\tau$.
For two frequencies at which k is good there is a common such point.
Consequently their absolute difference cannot lie in
$$
                   [4\tau,1/4]/(2^kL).
$$
Set $J_k=[k-8,k+11]$. For any collection S of buckets, the measure
of frequencies in the domain of (3) at which all buckets in S are good
is at most
$$
                 L^{-1}2^{-|\bigcup_{k\in S}J_k|},                    \tag{4}
$$
where vertical bars on intervals denote length.

To check this, combine consecutive selected indices separated by at most 20
into clusters. A cluster with first and last indices a,b forbids all
absolute differences in $[4\tau\,2^{-b}/L,2^{-a}/(4L)]$, whose
endpoints have ratio $2^{b-a+20}$.
Start with the interval of length $1/(2L)$. For each successive cluster,
divide every current interval into pieces of length at most the larger
forbidden endpoint. The frequencies in each such piece lie within an
interval of length the smaller forbidden endpoint. Take this length exactly,
enlarging if needed. The incoming length is at least the larger forbidden
endpoint by the gap between clusters, also for the first cluster.
Thus the total covering length shrinks by a factor at most
$2^{-(b-a+19)}$, with the one-bit loss paying for rounding the number
of pieces upward. The $J_k$ of this cluster have union of length at most
$b-a+19$. This proves (4), including the empty selection.

## 4. Activating buckets

Use the $2^{24}$ equally spaced phase centers, a $\tau/2$-net. When $\phi(\xi)\ne0$,
take a center within $\tau/2$ of its phase. Since
$1-|\phi(\xi)|$ is the average of one minus cosine about the true phase,
$$
 |\phi(\xi)|^{q'}\le\sum_{\theta\ {\rm in\ the\ net}}
       \prod_k\exp(-c_* q' p_k\,{\bf1}_{k\ {\rm not\ good}}),
 \qquad c_*=(1-\cos(\pi\tau))/2\ge 2^{-48} .
$$
The bound is also valid at a zero of $\phi$.
For each center the product is exactly the probability that all activated
buckets are good, when buckets activate independently with probabilities
$1-\exp(-c_*q'p_k)$. Applying (4) and (3), the desired concentration is
at most $2^{28}$ times the expectation of $2^{-|\bigcup_{\rm active}J_k|}$.

Call k thick if $p_k\ge\alpha/t$, with $\alpha=1/100$. Write $A_0=\bigcup_{\rm thick} J_k$.
Call a remaining bucket remote if $[k-2,k+1]\not\subseteq A_0$.
Every remote bucket adds at least one unit of length outside $A_0$
on this shorter interval, because all endpoints are integers. The shorter
intervals overlap with multiplicity at most three almost everywhere.
Thus the active union has length at least
$$
       |A_0|-19\,\#\{\text{inactive thick}\}
                    +\tfrac13\,\#\{\text{active remote}\}.
$$
Take expectations after exponentiating the negative bound with base two.
At most $t/\alpha$ thick factors appear and their product is at most
$(1+2^{19}\exp(-c_* q'\alpha/t))^{t/\alpha}\le 2$,
since $c_*q'\alpha/t\ge300\log t$ and $t\ge4$. The product for remote buckets is at most
$$
 \exp\left(-(1-2^{-1/3})\sum_{\rm remote}(1-e^{-c_*q'p_k})\right)
 \le 2^{-5t u},\qquad u=\sum_{\rm remote}p_k.
$$
Indeed concavity bounds each summand below by
$(t p_k/\alpha)(1-\exp(-c_*q'\alpha/t))$.
Here $1-2^{-1/3}>1/5$, and the last parenthesis is at least $1/2$.

All pivots in $\mathcal P$ except those at most L and those in remote
buckets have the intervals from (2) contained in $A_0+\log L$.
Their number is at least $p(1-u)-2jh$.
By (2), $T\le2t$ and $T\le p$,
$$
 |A_0|\ge T\left(1-2u-\frac{4jh+2}{p}\right)-2
         \ge T-4tu-16j-4.
$$
Indeed $Th/p\le4$ for $p\ge t$ and $Th/p\le1$ otherwise.
The expected factor from the thick and remote buckets is therefore
at most $2\cdot 2^{-T+16j+4}$, which gives the required
$2^{33+16j-T}$ after (3) and the union over centers.
All the activations are only a device for the integration. The original
samples are independent and identically uniform on $\mathcal P$.
