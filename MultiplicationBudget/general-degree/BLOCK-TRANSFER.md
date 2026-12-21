# Transmitting the distribution of a block of pivots

This is a lemma for the [refined deficit estimate](BLOCK-DEFICIT.md).
All logarithms are to base two. Set
$$
              t=\log n,\qquad v=\log t,\qquad K=n/t .
$$
Use a subsequence of gates with $c_i\le128K$, permitting arbitrary
extensions at intervening gates. An **ordinary** step means taking the
generic lift at the current prefix as in [LOCAL-FLAG](LOCAL-FLAG.md).
Its cost for the overlap inequality is $\ell_i=c_i-e_i$, where the
nonnegative integer $e_i$ is known before choosing that step. A **sampling**
step uses one permitted pair at that gate instead. Both kinds of step
extend to the full projective data.

## Statement

Suppose that $L\le t$, $L/v^2\to\infty$ and that a block of between
$LK/4$ and $LK$ gates of the subsequence is available after a given
prefix. At this prefix let $\mu$ be uniform on some $P$ distinct positive
pivots, $LK/2\le P\le LK$. Suppose at least $\lceil128K\rceil+1$ current
pivots are at least the largest value in the support of $\mu$.
We can choose specializations within the available block and a probability
measure $\nu$ on actual pivots at its end having the following properties.

* At most $O(Kv)$ sampling steps are used. The other gates of the
  subsequence in the block are ordinary.
* Each set of at most $\lceil128K\rceil$ values has $\nu$-mass at most
  $1/100$, and $\|\nu*\nu\|_\infty\le L^{1/10}/(LK)$.
* With $R=\sum_{\rm ordinary}e_i/K^2$ over this block, for some probability
  measure $\sigma$ on the integers and some integer $q\ge 2^{70} L v$,
  the following **pointwise** estimate holds for every integer $x$:
$$
    \nu^{*64}(x)
       \ \le\ 2^{R/16+O(v)}\big(\mu^{*q}*\sigma\big)(x)
                    +n^{-4}2^{R/16+O(v)}.                            \tag{1}
$$

All implicit constants are absolute. The lemma is an existence result,
uniform in the preceding history. It can therefore be applied successively
without treating distributions selected at different times as independent.

## 1. Sizes and stages

Choose $d$ and integers $h_0,\ldots,h_d$ by starting at $64$, iterating
$h\mapsto\lfloor3h/2\rfloor$ until first reaching $2^{70}Lv$, then
reading the list backwards. Thus $h_d=64$, $q=h_0$, and
$h_{j-1}=\lfloor3h_j/2\rfloor$. We have
$$
  q=O(Lv),\quad d\le4\log L\le4v,\quad
  h_j\le C_2 Lv(0.68)^j \quad(1\le j\le d)
$$
for large $n$ and an absolute $C_2$.

Put $D=\lceil128K\rceil+1$.
First use $dD$ ordinary steps. At each such step with at least $D$
old positive pivots, the $D$-th largest one, say $M$, is at most
$\min(b_i,z_i-a_i)$ in the notation of LOCAL-FLAG. Indeed the number
above this minimum is at most $\ell_i\le128K<D$.
Thus $z_i\ge2M$, including when the product itself is redundant at the
special point. Every $D$ such steps at least double the $D$-th largest
pivot, and intervening steps cannot decrease it. After this preparation
every degree used below, a sum of at most $2^d$ original entries, lies
below or at the current $D$-th largest pivot. Each gate therefore admits
all our first choices except at most $e_i$ values and, for any permitted
first value, all second choices except at most $e_i$ values.

For $1\le j\le d$ allocate a successive interval of
$$
    G_j=\left\lfloor\frac{LK}{64j^2}\right\rfloor
     \quad\text{gates and request}\quad
    W_j=\left\lceil A K\max(1,v/j^2)\right\rceil
     \quad\text{samples}.
$$
Here $A$ is a sufficiently large **fixed** absolute constant, chosen
at the end. There is room since $\sum G_j+dD<LK/4$ for large $n$.
The minimum of $G_j/W_j$ tends to infinity, and $\sum_j W_j=O_A(Kv)$.
All unused gates of the block are ordinary. Put $\nu_0=\mu$.
At level $j$ the $W_j$ sampled sums will give an empirical distribution
$\nu_j$, with multiplicity and equal weights on sample indices.

## 2. Keeping the number of rejected proposals small

We maintain the following two properties at every completed level, with
$W_0=P$, $B_0=2$, and $B_j=2(1.01)^j$:
$$
\begin{aligned}
 \nu_j(F)&\le 32\,(|F|+K/L^2)/W_j
       && (|F|\le\lceil128K\rceil),\\
 \|\nu_j*\nu_j\|_\infty&\le B_j/(LK).
\end{aligned}                                                       \tag{2}
$$
Both hold initially. Since $d\le4\log L$, $B_d\le L^{1/10}$ for large $L$.

Fix a level, abbreviate $W=W_j,G=G_j$, and condition on everything up
to its start. Sample an independent list of proposed ordered pairs with
law $\nu_{j-1}\otimes\nu_{j-1}$. Their sums have common law
$M=\nu_{j-1}*\nu_{j-1}$. At each allocated gate before collecting $W$
accepted sums, independently decide with probability $2W/G$ to try the
next unused proposal. If tried and permitted, realize it and keep the
sum. If not tried or not permitted, take the ordinary step. No proposal
is used at more than one gate. Before each trial the ordinary lift,
$e_i$, and a set of permitted choices are fixed from the past.

Let $Z_j$ be the total number of rejected proposals in this interval.
By (2) the conditional probability of rejection given a trial is at most
$64(e_i+K/L^2)/W_{j-1}$. With probability $1-o(1)$,
$$
 \frac{Z_j}{W}
 \le\frac{128}{G W_{j-1}}\sum_{\text{allocated gates}}(e_i+K/L^2)
                         +L^{-3}.                                   \tag{3}
$$
Indeed subtract the conditional expectations from the rejection indicators
and use the bounded-difference martingale inequality with deviation $W/L^3$.
The exponent is at least $W^2/(2G L^6)=n^{1-o(1)}$.
After the quota is reached the indicators are zero.
The estimate $e_i\le128K$ makes (3) at most $10^{-3}$ for $A$ large,
uniformly for $j$, including $j=1$ by the bound on $W_0$.
The number of trials if we ran all independent trial coins has mean
$2W$ and exceeds $3W/2$ except with probability exponentially small in $W$.
These events imply that the quota is reached. All probabilities of failure
below are uniform and tend to zero even when summed over our levels.

Set $\epsilon_j=Z_j/W$. The $W$ accepted values are a sublist of
the first $W+Z_j$ proposed sums. Let $\widehat M$ here denote the
**empirical measure** of those proposals, including rejections.
Pointwise,
$$
                   \nu_j\le(1+\epsilon_j)\widehat M .                \tag{4}
$$
In using concentration for the empirical measure, impose the desired
events simultaneously at **every** prefix length between $W$ and
$\lfloor1.001W\rfloor$. This avoids treating a random stopping time as
an independent sample size.

For later accounting, let $R_j$ be $\sum e_i/K^2$ over ordinary allocated
gates of this level. The other $W$ positions contribute at most $128KW$
to the sum of $e_i$. There is an absolute $C_3$ independent of $A$ such that
$$
 \epsilon_j\le
  \frac{C_3 j^4}{A v L}
          (R_j+128 W_j/K)+\frac{C_3}{L^2}.                           \tag{5}
$$
Indeed $G_j\ge LK/(128j^2)$ and $W_{j-1}\ge AKv/j^2$ for large $n$,
also for $j=1$. We have $W_{j-1}\ge K$. This proves (5) by (3).

## 3. Verification of the two empirical properties

For the first property in (2) consider the first $2W$ proposals.
For any integer $K/L^2\le b\le\lceil128K\rceil+1$, the probability that
$16b$ positions use at most $b$ distinct values is at most
$$
             \binom{2W}{16b}2^{16b}
                      \left(\frac{b B_{j-1}}{LK}\right)^{15b}.
$$
Choose the positions, mark and if necessary pad the first appearances
inside the selection, and expose the rest in order. If $16b>2W$ the
event is empty. Otherwise the logarithm of the bound divided by $16b$
is at most
$$
 \log(K/b)+\tfrac12\log L+O_A(1)
       -\tfrac{15}{16}\big(\log(K/b)+0.9\log L\big).
$$
Here $W\le 2AK\sqrt L$ for large $n$. As $\log(K/b)\le2\log L$, this
is less than $-0.1\log L$ eventually. A union bound over $b$ works
since $K/L^2=n^{1-o(1)}$. For smaller sets use $b=\lceil K/L^2\rceil$.
This proves the first bound for every accepted sublist of length $W$.

For the second, the same empirical pair-count argument as in
[QUANTITATIVE §3](QUANTITATIVE.md) applies to the independent proposals.
Here are details for the changed normalization.
The probability of any proposed value is at most $B_{j-1}/(LK)$.
Among $2W$ positions, $b_*=\lceil t^2\rceil$ or more repetitions of one
value have probability at most
$\binom{2W}{b_*}(B_{j-1}/(LK))^{b_*-1}$ by fixing the first value.
This tends to zero faster than any inverse power of $n$, because
$W B_{j-1}/(LK)=O_A(v/L^{0.9})=o(1)$.

For each proposed prefix of length $T$ in the range of (4), count the
unordered pairs with a given sum, stopping after any multiplicity exceeds
$b_*$. At position $i$ the increment has conditional mean at most
$(i-1)B_{j-1}/(LK)$ and lies between zero and $b_*$.
A martingale deviation of $10^{-3}T^2/(LK)$ has probability
$\exp(-n^{1-o(1)})$ or smaller. The number of possible sums is at most
$n^{2^{j+1}}$, since each entry adds $2^j$ values in the initial support.
Its logarithm is polynomial in $t$. Thus a union bound covers all sums
and prefix lengths. Doubling the count and adding at most $b_*$ diagonal
pairs for each sum gives
$$
      \|\widehat M*\widehat M\|_\infty
          \le (B_{j-1}+0.003)/(LK).
$$
By (4) the left side of the second bound in (2) is at most
$(1.001)^2(B_{j-1}+0.003)/(LK)\le B_j/(LK)$.

## 4. An interpolation estimate for large convolution powers

For an integer probability law $P$ write
$\phi_P(\xi)=\sum_x P(x)e^{2\pi i x\xi}$ on $[0,1]$.
With probability $1-o(1)$, at every proposal prefix length considered
in (4),
$$
       |\phi_{\widehat M}-\phi_M|\le n^{-9/20}
$$
outside a set of frequencies of measure at most $n^{-12}$.
For a fixed frequency this follows by the bounded-variable tail inequality
for the real and imaginary parts with exceptional probability at most
$4\exp(-c W n^{-9/10})$. Integrate over frequency, apply Markov's inequality
and sum over the possible prefix lengths. No bound on the magnitudes of
the sampled integers is needed.

Let $h=h_j\ge64$ and $k_i=i\lfloor h/32\rfloor$ for $0\le i\le8$.
There are absolute bounded real coefficients $b_i$ such that for
polynomials $P$ in one variable of degree at most eight,
$$
                          P(h)=\sum_{i=0}^8 b_i P(k_i).
$$
Indeed the Lagrange weights at $h$ are bounded since
$\lfloor h/32\rfloor\ge h/64$. For $a=\phi_M$ and $b=\phi_{\widehat M}$
this gives
$$
      b^h=\sum_{i=0}^8 b_i b^{k_i}a^{h-k_i}+\mathcal R .
$$
The terms of degrees $0,\ldots,8$ in $b-a$ cancel on subtraction,
since $\binom{k}{j}$ is polynomial in $k$ of degree $j$.
At good frequencies the sum of the terms of order nine and higher
is at most $C(h n^{-9/20})^9=o(n^{-4})$, since $h=O(t v)$.
On exceptional frequencies the remainder is bounded by an absolute
constant. Its Fourier coefficients are therefore bounded by $n^{-4}$
in absolute value for large $n$.

Apply Fourier inversion and use absolute values of the bounded weights
on the resulting **nonnegative measures**. Each term
$\widehat M^{*k_i} * M^{*(h-k_i)}$ contains at least
$2(h-k_i)\ge\lfloor3h/2\rfloor=h_{j-1}$ copies of $\nu_{j-1}$.
Combining any remaining factors into probability measures and using (4)
gives a probability measure $\sigma_j$ and an absolute constant $C_4\ge1$
such that pointwise
$$
  \nu_j^{*h_j}
     \le C_4(1+\epsilon_j)^{h_j}
                \left(\nu_{j-1}^{*h_{j-1}}*\sigma_j+n^{-4}\right).
                                                                    \tag{6}
$$
Here and below an added constant denotes a pointwise error. It is preserved
by convolution with a probability measure. The bounded interpolation weights
are important. Directly bounding the first few binomial coefficients
by powers of $h$ would incur an extra logarithmic cost at each level.

## 5. Iteration

All success events hold together with probability $1-o(1)$ by the preceding
conditional bounds. Fix a realization where they hold.
From (5), $h_j\le C_2 Lv(0.68)^j$, $W_j/K\le 2A\max(1,v/j^2)$
and convergence of $\sum j^4(0.68)^j$, we obtain
$$
   \sum_{j=1}^d h_j\log(1+\epsilon_j)
        \le \frac{C_5}{A}\sum_j R_j+O(v)
$$
for an absolute $C_5$ independent of $A$. Choose $A$ large enough for
all previous requirements and $C_5/A\le 1/16$. The product of the
factors $C_4$ costs $O(d)=O(v)$ further bits. Iterating (6) gives (1),
absorbing the factor $d$ on the additive error in the $O(v)$.
The two remaining assertions for $\nu=\nu_d$ follow from (2), the choice
of $A$, and the size sum in §1.
