# Preparing and merging pivot distributions with a bounded loss

This is the sampling lemma for [SECOND-TERM](SECOND-TERM.md). The
Fourier estimate used here is [WEIGHTED-FOURIER](WEIGHTED-FOURIER.md).
The choices of the actual gates use [LOCAL-FLAG](LOCAL-FLAG.md).
All logarithms have base two.

## 1. Inputs and conclusion

Let $n\to\infty$, $t=\log n$, $K=n/t$, $H=2^{16}$,
$D=\lceil128K\rceil+1$. Call the gates with original cost $c_i\le128K$
available. At intervening gates take any extension of the recorded prefix.
At an available gate, LOCAL-FLAG gives an ordinary extension with
charge $\ell_i$ and unused amount $e_i=c_i-\ell_i$. Both numbers
may depend on the entire past. We choose this extension before drawing
the trial coin, and either take it or use one permitted alternative pair
of degrees. Only a gate using the latter action is called a sampling gate.

Consider successive preparations with parameters
$L_1,\ldots,L_g$, where $L_1\le t$, $L_i\ge(3/2)L_{i+1}$,
$L_g\to\infty$. At the beginning of preparation $i$ we have a source
$\mu_i$ uniform on $P_i\in[L_iK/2,2L_iK]$ distinct positive pivots
in the current space. The source sets are disjoint and their total
size $P$ is at least $n/2$. Each new source can be chosen after the
earlier preparations. Its maximum is at most the current $D$-th
largest positive pivot. We have at least $L_iK/4$ available gates for
this preparation, and take ordinary extensions at unused available gates.

For the union $\mathcal P$ of the source sets put
$$
 T_*=\min\left(2t,\min_{I\subseteq\mathcal P}
  \left\{\left|\bigcup_{z\in I}[\log z-2,\log z]\right|
               +8t(1-|I|/P)\right\}\right).
$$
Here vertical bars on the union of real intervals denote length.
Define the two costs
$$
           R=\sum_{\rm ordinary}e_i/K^2,\qquad
           J=\sum_{\rm sampling}(2-c_i/K)_+/K .
$$
We may include any other ordinary gates in $R$. We will specify candidate
windows inside the preparations. If a window contains too few available
gates in a specified cost range it is called deficient. Write $Z$ for
the largest $L_i$ with a deficient window, or $1$ if none.

**Lemma.** The preparations can be made sequentially, producing a
probability law $\nu$ on positive pivots available at the end, such that
$$
 \begin{aligned}
    \|\nu^{*H}\|_\infty
       &\le 2^{o(1)(R+1)}
              \big[2^{62}(t/P)2^{-T_*}+n^{-8}\big],\\
    \nu(A)&\le10^{-3}\quad(|A|\le128K),\qquad
    \|\nu*\nu\|_\infty\le 1/(K L_g^{0.9}),\\
    J &\le O(1+Z^{1/20}).
 \end{aligned}                                                       \tag{1}
$$
The total number of sampling gates in a preparation of size $L$ is
$O(KL^{1/20})$. Estimates are uniform as the smallest scale $L_g$
tends to infinity. The point of the bound on $J$ is that removing a
sampling gate from the ordinary degree count loses two units of normalized
mass but returns its original cost. Large sampling pools are possible at
small net cost by choosing gates with $c_i$ close to $2K$.

## 2. The schedule in one preparation

Suppress the source index and write $L=L_i$ and $u=\log L$.
The starting law is $(\mu_i+\mu_1)/2$, where the first source is reused
throughout. It has maximum atom at most $2/(LK)$.
Let $d$ be the smallest nonnegative integer with
$$
                    H2^d\ge 2^{71} L\log L .
$$
Thus $d=O(u)$, $d\le 3u$ eventually. Make $d$ levels of sums, proposing
at each level two independent entries from the preceding empirical law.
At the first level draw directly from the starting law.
For $i>1$ use a further level, called the merge, proposing an independent
draw from the law at level $d$ and a draw from the accumulated law at the
end of the preceding preparation. The empirical law at the last level
becomes the new accumulated law. For $i=1$ there is no merge.

First take $(d+1)D$ ordinary steps. As in BLOCK-TRANSFER §1, at every
ordinary step the $D$-th largest positive pivot $M$ satisfies
$M\le\beta=\min(b,z-a)$ in LOCAL-FLAG. Indeed the count above $\beta$
is at most $\ell_i\le128K<D$. Thus $z\ge2M$ and every $D$ such steps
at least double that pivot. By induction the earlier accumulated law and
the first source are supported at or below the $D$-th largest pivot at
the start of the preparation. The warm-up ensures that all sums now
requested, including the merge, are at or below the new threshold.
At each subsequent gate the forbidden choices therefore number at most
$e_i$ at either input, the second list permitted to depend on the first.
This also proves the induction assertion for the next preparation.

At level $j$, including the merge when present, allocate the next
$$
 G_j=\lfloor LK/(100j^2)\rfloor\quad\text{available gates},
 \qquad
 W_j=\left\lceil K L^{1/(32\sqrt j)}\right\rceil
 \quad\text{entries}.
$$
All windows and the warm-up fit within $LK/4$ for large $L$.
For the first level let $W_0=LK/2$ (just a lower bound for estimating
atom probabilities). At a merge the earlier accumulated pool has size
at least $W_{j-1}/2$ for all sufficiently large scales. To see this,
write $u'=\log L_{i-1}\ge u$. Put $f(x)=x+\log x+55$ so that
$d=\lceil f(u)\rceil$. The exponent in the earlier size is at least
$u'/(32\sqrt{f(u')+2})$, whereas $\log(W_d/K)$ is at most
$u/(32\sqrt{f(u)})+o(1)$. The former lower bound is increasing in $u'$,
and at $u'=u$ the two bounds differ by $O(1/\sqrt u)$.

Define
$$
 \theta_j=\max\left(L^{-1/12},
               u^4 2^{-j/2}\frac K{W_{j-1}}\right).                 \tag{2}
$$
This tends uniformly to zero because $W_{j-1}/K\ge 2^{c\sqrt u}$
for an absolute $c>0$. In the window use as candidates the gates whose
original costs satisfy
$$
                 2-\theta_j<c_i/K<2-\theta_j/2 .
$$
If fewer than $\theta_j G_j/8$ qualify, call the window deficient
and use all $G_j$ as candidates. In either case the candidate count
$G'_j\ge\theta_j G_j/8$ has $W_j/G'_j=o(1)$.

Conditional on filling the pools, the number of sampling gates is
$\sum_j W_j=O(K L^{1/32}u)=O(K L^{1/20})$. For nondeficient windows
the contribution to $J$ is at most $\sum_j\theta_j W_j/K$. The part
from $L^{-1/12}$ is $O(u L^{-5/96})$. The other part is
$O(u^5 2^{-c' u^{2/5}})$ for an absolute $c'>0$. In fact for $j\ge2$
the ratio $W_j/W_{j-1}$ is at most
$2\cdot 2^{-u/(64j^{3/2})}$, and $j/2+u/(64j^{3/2})\gg u^{2/5}$;
the first ratio is even smaller. These bounds are summable over the
geometric scales. The deficient windows contribute at most
$O(\sum_{L_i\le Z}L_i^{1/20})=O(Z^{1/20})$. This gives the charge
estimate of (1).

## 3. Rejections and the weighted trial count

Use the sampling procedure of [BLOCK-TRANSFER §2](BLOCK-TRANSFER.md).
At each candidate before the quota is reached, independently try with
probability $\alpha=2W_j/G'_j$. A trial reads the next unused independent
proposed pair. Take the sampling action only on a permitted trial.
All other positions use the ordinary lift. Stop on failure to fill or
on failure of an empirical check below. Before each level one can supply
a list of independent proposals long enough for the entire level.

For a successful level put $\epsilon_j=Z_j/W_j$, where $Z_j$ counts
rejected trials. We show that with probability tending to one this
procedure fills the pools and
$$
 \epsilon_j \le
 C\,\frac{j^2 K}{\theta_j L W_{j-1}}\,R_j
       +O(L^{-2}+n^{-1/10}),\qquad
              R_j=\sum_{\rm ordinary\ in\ window} e_i/K^2 .          \tag{3}
$$
The candidate positions are fixed by the original costs. To see why
the *ordinary* costs alone suffice, let $I_i$ be the trial indicator at
a candidate and let $p_i$ be its conditional probability given the past,
equal to $\alpha$ or zero. The values $e_i$ are already known when
drawing the trial coin. The martingale increments $e_i(I_i-p_i)$ have
absolute value at most $128K$. Thus, with failure probability at most
$\exp(-n^{0.7})$ for large $n$,
$$
       \sum I_i e_i\le\alpha\sum e_i+K^2 n^{-1/8},
       \qquad
       \sum_{\rm candidates}e_i\le 2K^2(R_j+n^{-1/8}).
$$
Here $\alpha=o(1)$ and every sampling position has $I_i=1$.
This argument avoids a cost proportional to the number of sampled
positions times the maximum possible $e_i$.

The empirical properties proved in §4 ensure that the conditional
rejection probability at a trial is at most
$C(e_i+K/L^2)/W_{j-1}$. At the merge, the older pool has at least
half this preceding size and comes from a larger scale. The first
level uses the starting atom bound. Subtract the conditional means
from the rejection indicators and allow deviation $W_j/L^3$.
The failure probability is $\exp(-n^{1-o(1)})$ or smaller.
Using $G'_j\ge\theta_j G_j/8$ and the weighted bound proves (3).
In detail the conditional means sum to at most
$$
      \frac{C\alpha}{W_{j-1}}
        \left[2K^2(R_j+n^{-1/8})+G'_j K/L^2\right].
$$
Dividing by $W_j$ gives (3), since $j=O(\log L)$ and
$\theta_j\ge L^{-1/12}$. These bounds apply also to a level that
has not filled. Before filling, the cruder rejection bound
$C(128K+K/L^2)/W_{j-1}=o(1)$ ensures $Z_j/W_j<10^{-4}$ eventually,
using the same martingale estimate. The full list of candidate coins
includes at least $3W_j/2$ trials with exponentially high probability.
Thus the quota is reached on these events.

## 4. Checks on empirical laws, including the merge

For each completed empirical law $\xi$ at level $j$ require
$$
 \begin{aligned}
 \xi(A)&\le 32(|A|+K/L^2)/W_j\quad(|A|\le \lceil128K\rceil),\\
 \|\xi*\xi\|_\infty&\le 2(1.01)^j/(LK),
 \qquad \|\xi\|_\infty\le\lceil t^2\rceil/W_j .
 \end{aligned}                                                       \tag{4}
$$
The starting law has atom at most $2/(LK)$, from the size assumptions
and $L_1\ge L$. For ordinary sum levels the required bound on the
proposal atom follows from the preceding self-convolution bound.
At a merge we prove separately that the proposal atom is at most
$2(1.01)^d/(LK)$.

Here are the estimates for the checks, conditional on the history before
the level. They use only independent proposals with maximum atom at most
$B'/(LK)$, $B'=2(1.01)^{j-1}\le L^{0.05}$ for large $L$.
Use the first $2W_j$ proposals to check small sets. For
$K/L^2\le b\le\lceil128K\rceil+1$, the probability that $16b$
positions use at most $b$ different values is at most
$$
      \binom{2W_j}{16b}2^{16b}
                 \left(\frac{bL^{0.05}}{LK}\right)^{15b}.
$$
Select the positions and up to $b$ first appearances in that selection,
padding the latter to $b$. Expose in order. When the selection is
possible the logarithm divided by $16b$ is at most
$$
   \log(K/b)+(\log L)/32+O(1)
                    -\tfrac{15}{16}(\log(K/b)+0.95\log L),
$$
which tends uniformly to $-\infty$ since $\log(K/b)\le2\log L$.
For smaller sets use $b=\lceil K/L^2\rceil$. Also with high probability
no value occurs more than $b_*=\lceil t^2\rceil$ times, by the equal
positions bound $\binom{2W_j}{b_*}(B'/(LK))^{b_*-1}$. This proves the
first and last requirements in (4) for all accepted sublists.

For the self-convolution use every prefix of length
$T\in[W_j,1.0001 W_j]$. For each possible sum, expose unordered
pairs as proposals arrive. At position $a$ the new count has conditional
mean at most $(a-1)B'/(LK)$ and increment at most $b_*$ when stopped
after excessive multiplicity. A deviation of $10^{-3}T^2/(LK)$
has probability at most $\exp(-n^{1-o(1)})$ by the bounded-difference
inequality. Doubling the count and adding at most $b_*$ diagonal pairs
for the given sum gives the bound $(B'+0.003)/(LK)$ on the empirical
self-convolution. The passage to a retained sublist multiplies it by
at most $(1.0001)^2$, sufficient for (4).
This is the pair count in [BLOCK-TRANSFER §3](BLOCK-TRANSFER.md)
with the current sizes.

To check the merge, let $\zeta$ be the preceding preparation's accumulated
law. It is fixed before the independent proposals $Y_a$ at level $d$
of this preparation are drawn. For any integer $z$,
$\zeta(z-Y_a)$ lies in $[0,b_*/W_{\rm old}]$, where $W_{\rm old}$
is the size of that earlier final pool. Its conditional mean is
at most $2(1.01)^{d-1}/(LK)$ by the proposal atom estimate.
Bounded-variable concentration for the average over each prefix of
length $T$ as above, with tolerance $10^{-3}/(LK)$, gives failure
probability $\exp(-n^{1-o(1)})$ because $T,W_{\rm old}\ge K$.
Multiplying the bound by $1.0001$ to pass to the accepted sublist
gives the claimed merge proposal bound. In particular we did not
infer a bound for two different measures from their individual
self-convolutions alone.

All relevant positions and frequencies can be handled as follows.
Each possible sum in these checks is a sum of at most $O(t\log t)$
source entries from sets already fixed, since $\sum_i L_i=O(t)$ and
each merge uses the earlier accumulated law only once per draw.
Thus the logarithm of the number of possible sums is polynomial in $t$.
All union bounds above, including the one over prefix lengths, are valid
before imposing any later checks. With the notation $M$ for the proposal
sum law and $\widehat M$ for the empirical law of the prefix in use,
we can also require
$$
        |\phi_{\widehat M}(\xi)-\phi_M(\xi)|\le n^{-9/20}             \tag{5}
$$
outside a set of frequencies in $[0,1]$ of measure at most $n^{-12}$.
For each fixed frequency, concentration for the real and imaginary
parts gives failure probability $4\exp(-c W_j n^{-9/10})$ or smaller.
Integrate this probability over frequency and apply Markov, then sum
over all prefix lengths. Here $\phi$ denotes the characteristic function
with the convention of WEIGHTED-FOURIER. All the checks can be imposed
together with conditional failure probability tending to zero, even
after summing over $O((\log t)^2)$ levels. Fix successful realizations
successively. The last empirical law satisfies the two assertions in
(1) concerning small sets and self-convolution, by (4) and the fact
that the smallest $W_j/K$ tends to infinity.

## 5. Transferring all levels inside one integral

Start with $\int_0^1|\phi_\nu|^H$. Work backwards through all preparations,
retaining products of even powers of absolute characteristic functions.
All laws are now fixed. For a retained list law $\xi$ at a level and the
empirical law $\widehat M$ on its proposal prefix we have pointwise
$\xi\le(1+\epsilon_j)\widehat M$ on the integers. When the current
even exponent is $h$, the integral is the probability of zero in
a sum of independent variables, using $h/2$ copies each of this law
and its reflection and analogous copies of the other laws.
By positivity we can replace $\xi$ by $\widehat M$ at a factor
$(1+\epsilon_j)^h$. This comparison is made on the **integral**.

On the good frequencies in (5) where $|\phi_M|\ge n^{-1/4}$, the
$h$-th absolute power for $\widehat M$ is at most
$(1+O(hn^{-1/5}))|\phi_M|^h$. On the other good frequencies it is
bounded by $(2n^{-1/4})^h$, and the exceptional set costs at most
$n^{-12}$. Here every $h$ is even, at least $H$ and polynomial in $t$.
Thus replacing the empirical proposal by $M$ costs the indicated
near-one factor and additive error $O(n^{-12})$. No independence
between different preparations is assumed.

At a merge this replacement leaves exponent $H$ on each of its two
inputs. At a pure sum level it doubles the exponent on the preceding
law. Consequently each source is reached with exponent $H2^d$
for its own depth $d$. The exponent at level $j$ is $H2^{d-j}$
for $j\le d$, and $H$ at a merge. In both cases it is at most
$C L u 2^{-j}$. The total logarithmic cost of rejections within a
preparation, by (2) and (3), is at most
$$
 C\sum_j\frac{j^2 2^{-j/2}}{u^3} R_j+O(u/L+Lu n^{-1/10}).
$$
The constants are absolute. With $u_g=\log L_g$, summing over the
geometric scales gives
$$
 O\!\left(R/u_g^3+u_g/L_g+t\log(t)n^{-1/10}\right)=o(1)(R+1).
$$
Indeed $L_i/L_{i+1}\ge 3/2$ and both geometric sums are controlled by
their respective extreme ends. This also covers arbitrarily slow growth
of $L_g$. All the near-one factors cost $o(1)$ in total.
At the end apply WEIGHTED-FOURIER to the starting laws and their
exponents. The additive errors sum to at most $n^{-8}$ before the
common factor, since only polynomially many levels in $t$ occur and
all cost factors can be taken at least one. The integral bounds the
largest atom of $\nu^{*H}$ by Fourier inversion. This proves (1).
