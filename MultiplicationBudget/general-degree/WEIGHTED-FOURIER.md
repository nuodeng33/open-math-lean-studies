# A single Fourier estimate for geometrically decreasing sources

Let $n\ge16$, $t=\log_2 n$ and $K=n/t$. Let $\mathcal P_i$,
$1\le i\le g$, be pairwise disjoint finite sets of positive integers
with sizes $P_i$, union $\mathcal P$ and $P=\sum_i P_i$. Suppose
$$
  P\ge n/2,\qquad
  L_iK/2\le P_i\le 2 L_iK,\qquad
  L_g\ge2,\qquad L_i\ge(3/2)L_{i+1}\quad(i<g).
$$
Let $\mu_i$ be uniform on $\mathcal P_i$, and set
$\mu'_i=(\mu_i+\mu_1)/2$. For a probability law $\nu$ put
$\phi_\nu(\xi)=\sum_z \nu(z)e^{2\pi i z\xi}$. All logs have base two.
Define
$$
 D(S)=\left|\bigcup_{z\in S}[\log z-2,\log z]\right|,\qquad
 T_*=\min\left(2t,\ \min_{S\subseteq\mathcal P}
               \{D(S)+8t(1-|S|/P)\}\right).
$$

**Lemma.** For arbitrary real $h_i\ge 2^{71}L_i\log L_i$,
$$
      \int_0^1\prod_i|\phi_{\mu'_i}(\xi)|^{h_i}\,d\xi
                \le 2^{62}\frac{t}{P}\,2^{-T_*}.                    \tag{1}
$$
In particular the prefactor has no dependence on the number of sources.
The proof uses the frequency packing of
[PIVOT-CONCENTRATION](PIVOT-CONCENTRATION.md), with a single weighted
probability law for all the buckets.

## 1. Sharing the first source

For arbitrary probability weights $\alpha_i$ let
$\nu=\sum_i\alpha_i\mu_i$. At each frequency we have
$$
   \sum_i\alpha_i|\phi_{\mu'_i}|^2
   \le\frac{1+\operatorname{Re}(\phi_\nu\overline{\phi_{\mu_1}})}2
   \le\frac{1+|\phi_\nu|}2 .
$$
Consequently for every $q\ge1$, by the weighted arithmetic-geometric
mean inequality,
$$
   \prod_i|\phi_{\mu'_i}|^{16q\alpha_i}
       \le ((1+|\phi_\nu|)/2)^{8q}
       \le |\phi_\nu|^{2q}+e^{-q}.                                  \tag{2}
$$
Indeed $(1+x)/2\le x^{1/4}$ on $[1/2,1]$ and $(3/4)^8<e^{-1}$.

Put $C=2^{64}$, $B=\sum_i P_i\log L_i$ and
$$
 \mu=\sum_i (P_i/P)\mu_i,\qquad
 \lambda=\sum_i(P_i\log L_i/B)\mu_i,\qquad
 q_0=\lceil CP/K\rceil,\qquad q_1=\lceil CB/K\rceil.
$$
The exponents used by (2) for these two choices sum at each $i$ to at most
$16(C+1)(P_i/K)(1+\log L_i)\le h_i$. Both products are bounded by
one. Applying (2) successively and using Parseval bounds the left side
of (1) by
$$
 \sum_x(\mu^{*q_0}*\lambda^{*q_1})(x)^2+2e^{-q_0}
       \le \|\mu^{*q_0}*\lambda^{*q_1}\|_\infty+2e^{-q_0}.             \tag{3}
$$
The error is at most $(t/P)2^{-2t}$, since $P/n\ge1/2$ and
$\log P+2t+1\le 8tP/n$.

## 2. A small point from the uniform samples

Sort $\mathcal P$ in increasing order, partition it into successive blocks
of $a=\lceil P/t\rceil$ points and merge any shorter last block into its
predecessor. For the $q_0$ uniform samples expose only their block indices.
The smallest index $j$ has probability at most $\exp(-C(j-1)/2)$,
since $q_0a/P\ge C/2$. Let $M$ be the largest point of this block.
Leave one sample from block $j$ unexposed, fixing the other samples
from the uniform law. The remaining uniform choice has maximal point
probability at most $t/P$ and support in $[1,M]$. To attain a specified
total, the independent sum with law $\lambda^{*q_1}$ must lie in a
specified interval of length $M$, and for any such sum at most one
point completes the total.

We will show that any interval of length $M$ has probability at most
$$
                         2^{29+32j-T_*}                              \tag{4}
$$
under $\lambda^{*q_1}$. Summing over $j$ gives at most
$2^{62}(t/P)2^{-T_*}$ in (3), including its error, since the geometric
ratio $2^{32}e^{-C/2}$ is less than $1/4$.

## 3. One phase net and weighted activation

For $k\ge0$ take the nonempty buckets
$$
 \mathcal B_k=\{z\in\mathcal P:z>M,\ 2^kM\le z<2^{k+1}M\},\qquad
 m_k=|\mathcal B_k|,\qquad m_{ik}=|\mathcal B_k\cap\mathcal P_i|.
$$
Take $\tau=2^{-24}$ and the $2^{24}$ equally spaced phase centers.
For a center $\theta$, a bucket is good at $\xi$ if the points with
$\|\xi z-\theta\|_{\mathbb R/\mathbb Z}\le\tau$ have more than half
the **conditional $\lambda$-mass** in that bucket. For a fixed center,
two frequencies good in the same bucket still have a common point.
Thus the difference exclusion of PIVOT-CONCENTRATION §3 holds unchanged.
In particular with $J_k=[k-8,k+11]$, for any set of bucket indices $U$,
the measure in $|\xi|\le1/(4M)$ where all buckets of $U$ are good
is at most
$$
                         M^{-1}2^{-|\bigcup_{k\in U} J_k|}.
$$

For $\phi_\lambda\ne0$, take a center within $\tau/2$ of its phase
in turns. Every bucket failing the test contributes at least
$c_*\lambda(\mathcal B_k)$ to $1-|\phi_\lambda|$, where
$c_*=(1-\cos(\pi\tau))/2\ge2^{-48}$. Activate the buckets independently
with probabilities $1-e^{-r_k}$, where
$$
     r_k=c_*q_1\lambda(\mathcal B_k)
         \ \ge\ (2^{16}/K)\sum_i m_{ik}\log L_i .                    \tag{5}
$$
Then $|\phi_\lambda|^{q_1}$ is bounded by the sum over centers of the
probability that all activated buckets are good, also at its zeros.
The squared-sinc interval estimate of PIVOT-CONCENTRATION §3 gives
$$
 \Pr(\text{sum in the interval})
  \le16M\int_{|\xi|\le1/(4M)}|\phi_\lambda(\xi)|^{q_1}\,d\xi
  \le2^{28}\,\mathbb E\,2^{-|\bigcup_{\rm active}J_k|}.              \tag{6}
$$

## 4. The weighted bucket sum

Call a bucket thick if $m_k\ge P/(100t)$, and write
$A_0=\bigcup_{\rm thick}J_k$. Call a remaining bucket remote when
$[k-2,k+1]\not\subseteq A_0$. Write $u=\sum_{\rm remote}m_k/P$.
As in PIVOT-CONCENTRATION §4, each active remote bucket contributes
at least one unit outside $A_0$ on its short interval, and these
short intervals have multiplicity at most three almost everywhere.
Each inactive thick bucket loses at most 19 units. Hence
$$
 \mathbb E\,2^{-|\bigcup_{\rm active}J_k|}
 \le 2^{-|A_0|}
    \exp\left(2^{19}\sum_{\rm thick}e^{-r_k}
          -(1-2^{-1/3})\sum_{\rm remote}(1-e^{-r_k})\right).
$$

For a thick bucket, $m_k\ge K/200$. By (5) and Jensen's inequality,
$$
 e^{-r_k}\le\sum_i (m_{ik}/m_k)L_i^{-300}.
$$
In fact $2^{16}/200>300$ and $\log L_i\ge\ln L_i$.
Therefore
$$
 \sum_{\rm thick}e^{-r_k}
     \le\frac{200}{K}\sum_i P_i L_i^{-300}
     \le400\sum_i L_i^{-299}
     \le\frac{400\cdot2^{-299}}{1-(2/3)^{299}}.
$$
The associated exponential factor is less than two. For a remote bucket,
$r_k\ge 2^{15}t m_k/P$ by (5). Since $t m_k/P<1/100$, concavity
gives $1-e^{-r_k}\ge 50t m_k/P$. The remote factor is thus at most
$2^{-8tu}$.

Finally, take $S$ to be all points above $M$ outside the remote
buckets. Its intervals are contained in $A_0+\log M$. At most
$2ja$ points are at most $M$, so
$$
 T_*\le |A_0|+8tu+16tja/P\le |A_0|+8tu+32j .
$$
This proves (4) by (6), and hence (1).
