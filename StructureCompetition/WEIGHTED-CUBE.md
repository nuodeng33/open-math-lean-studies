# Weighted Hamming menus and deterministic decoding

Let $s\ge1$, $\mathcal C_s=\{-1,1\}^s$, and let $T$ be a nonempty
subset of $\mathcal C_s$. Write $\Delta_s$ for the probability simplex
on $s$ coordinates. The loss is
$$
 D(T)=\max_{\sigma\in\mathcal C_s,\ w\in\Delta_s}
           \min_{\tau\in T}\sum_{i=1}^s w_i\,{\bf1}_{\sigma_i\ne\tau_i}.
$$
For $0<D<1/2$ let $K_s(D)$ be the least $|T|$ with $D(T)\le D$.
The estimates below give
$$
 s(1-H_2(D))+\tfrac12\log_2 s-O_D(1)
 \ \le\ \log_2 K_s(D)\ \le\
 s(1-H_2(D))+\tfrac32\log_2 s+O_D(1),                             \tag{1}
$$
where $H_2$ is binary entropy in bits. The exponent is classical
through random access codes. The proof keeps the decoding words at
vertices and gives explicit finite bounds. It does not determine the
optimal logarithmic correction.

## 1. Exact realization by polynomial maps

Use the $s$-fold product in [ANGULAR §6](ANGULAR.md) on
$\mathbb R^{2s}$. Test on the unit sphere for the norm that takes
the $\ell_t$ sum of Euclidean block norms, $1\le t<\infty$, with
the same error norm. Let $a>0$ be the single-block fixed error
computed there. Retain the two maximal arcs per block and index their
products by the word $\tau$ of choices. For any nonempty menu $T$
of such words its worst error is exactly
$
                              a\,D(T)^{1/t}.                       \tag{P}
$

Indeed the distance to a product is the $\ell_t$ sum of the separate
distances. Each target can be assigned one covering letter per block.
Let $\sigma$ list those letters, and let $w_i$ be the $t$-th power of
the block norm. The loss compared with a word $\tau$, raised to power
$t$, is at most $a^t$ times the mass of the disagreements. Conversely,
given any $\sigma,w$, in each block take a unit target maximizing
distance to the opposite letter, scaled by $w_i^{1/t}$. It belongs
to its assigned letter and realizes that upper bound for every
$\tau$ simultaneously. Zero-weight blocks require no direction.
Thus (P) holds. Every other component is dominated by one of these
products, so optimizing over $T$ gives exactly the optimal component
error, including the minimum over continuous presentations. This is
a link between a degree-six polynomial map of a connected source and
a finite geometric approximation problem.

### Three equivalent formulations of the finite problem

For a fixed input $\sigma$, allow a probability distribution on
$T$, depending on $\sigma$. To recover bit $i$, the decoder returns
the $i$-th coordinate of the selected word. This is a classical
random access code with a randomized encoder and a **deterministic**
decoder. No randomness is shared. Any deterministic collection of
bit decoders defines one word per message. Repeated words can be
removed by adding their encoding probabilities. Thus $K_s(D)$ is
exactly the minimum number of messages with worst-case bit error at
most $D$ under this restriction. The minimum fixed number of bits
is $\lceil\log_2 K_s(D)\rceil$.

Indeed for each fixed $\sigma$, finite minimax gives
$$
 D(T)=\max_\sigma\min_{\lambda\in\Delta(T)}
            \max_i\sum_{\tau\in T}\lambda_\tau{\bf1}_{\sigma_i\ne\tau_i}.
                                                                    \tag{2}
$$
The weights in the original game are the adversary's mixed strategy
over indices. The distribution in (2) can be different for each
input word. In the original game the response to the weights can
still be a single word.

Writing $z_i=w_i\sigma_i$ ranges over the entire $\ell_1$ unit sphere.
Consequently
$$
   D(T)=\tfrac12\left(1-
           \min_{\|z\|_1=1}\max_{\tau\in T}\langle z,\tau\rangle\right).
$$
For $0\le D\le1/2$ support-function comparison gives
$$
      D(T)\le D
       \quad\Longleftrightarrow\quad
     (1-2D)[-1,1]^s\ \subseteq\ \operatorname{conv}T .               \tag{3}
$$
In fact (2) also makes $D(T)$ half the directed Hausdorff distance
from the cube vertices to their selected convex hull in maximum norm.
At $D(T)\le D\le1/2$, (3) lets one realize **exactly** the error
$D$ on each bit of each input by choosing a convex decomposition of
$(1-2D)\sigma$. This statement allows arbitrary real probabilities.

### How long can the optimal error stay constant?

For $s\ge2$, one word gives $D=1$. Two opposite words give
$D=1/2$. Any menu of size at most $s$ has $D\ge1/2$, since its
convex hull cannot contain a positive multiple of the cube.
For $s\ge3$ there is strict improvement with exactly $s+1$ words.
Take $-\mathbf1$ and $\mathbf1-2e_i$ for $1\le i\le s$. The latter
are affinely independent in the hyperplane of coordinate sum $s-2$.
Their sum is $(s-2)\mathbf1$, so zero is in the interior of the
resulting simplex. In dimension two any three vertices of the square
have the center on their boundary, so all four are necessary for
strict improvement past $1/2$. For every $s$, zero error requires
all $2^s$ words by testing uniform weights.

## 2. Finite bounds

Set $r=\lfloor Ds\rfloor$, $B=\binom sr$ and
$V=\sum_{j=0}^r\binom sj$. Uniform weights require an ordinary
Hamming cover of radius $r$, so $K_s(D)\ge 2^s/V$.
When $r=0$ this is exact. Otherwise define
$$
 \delta=\frac r{32s},\qquad
 J=\left\lceil\frac8\delta\log\frac8\delta\right\rceil,\qquad
 M=Js
$$
with natural logarithm in $J$. Then
$$
       \frac{2^s}{V}\ \le K_s(D)\ \le\
       \min\left\{2^s,\left\lceil\frac{2M\,2^s}{B}\right\rceil\right\}.
                                                                    \tag{4}
$$
Here the constants were chosen for a short proof.

### 2.1. Depth of one uniform shell

Let $S$ be a uniformly random $r$-subset of $[s]$. For any nonzero
real vector $a$ with $\sum_i a_i=0$, put $X=\sum_{i\in S}a_i$.
We claim
$$
                 \Pr(X>0)\ge\delta,\qquad\Pr(X<0)\ge\delta.         \tag{5}
$$
Write $p_j$ for the probability that a particular $j$-subset
is included in $S$, with $p_j=0$ for $j>r$. Put $A_j=\sum_i a_i^j$.
Expanding by the number of distinct indices gives
$$
 \begin{aligned}
 \mathbb E X^2&=(p_1-p_2)A_2,\\
 \mathbb E X^4&=(p_1-7p_2+12p_3-6p_4)A_4
                     +3(p_2-2p_3+p_4)A_2^2 .
 \end{aligned}
$$
In the fourth power the five multiplicity types $4,31,22,211,1111$
contribute before inclusion probabilities, respectively,
$A_4,-4A_4,3(A_2^2-A_4),12A_4-6A_2^2,3A_2^2-6A_4$.
These identities use $\sum_i a_i=0$ and hold also when some types
are absent.

Since $r\le s/2$, one has $p_2\le p_1/2$, $p_3\le p_2/2$ and
$p_4\le p_3$. Thus
$$
       \mathbb E X^2\ge p_1 A_2/2,\qquad
       \mathbb E X^4\le(p_1-p_2)A_2^2+3p_2 A_2^2\le2p_1 A_2^2 .
$$
For the first term of the upper estimate, the coefficient of $A_4$
is at most $p_1-p_2\ge0$ and $A_4\le A_2^2$.
By interpolation between moments one and four,
$\mathbb E|X|\ge(\mathbb E X^2)^{3/2}/(\mathbb E X^4)^{1/2}$.
Since $\mathbb E X=0$, Cauchy–Schwarz on the positive part gives
$$
    \Pr(X>0)\ge\frac{(\mathbb E|X|)^2}{4\mathbb E X^2}
           \ge\frac{(\mathbb E X^2)^2}{4\mathbb E X^4}
           \ge p_1/32 .
$$
Use $-a$ as well. This proves (5).

### 2.2. A simultaneous test on the shell

For independent $r$-subsets $S_1,\ldots,S_M$, the probability that
$(r/s)\mathbf1$ is outside the convex hull of the incidence vectors
is at most
$$
           \binom{M+2s}{s-1}(1-\delta)^{M-s+1}<e^{-10s}.            \tag{6}
$$
Indeed failure gives a strictly separating functional, whose
coefficient mean can be subtracted since every vector has sum $r$.
The compact polytope
$$
   \left\{a:\sum_i a_i=0,\quad |a_i|\le1,\quad
                          \sum_{i\in S_j}a_i\le0\ (1\le j\le M)\right\}
$$
then has a nonzero point and hence a nonzero vertex. This vertex
is uniquely determined by the zero-sum equation and $s-1$ further
independent active constraints selected from the $M+2s$ inequalities.
For each proposed selection, condition only on the samples named
by that selection. Ignore it if it does not determine a unique
nonzero vector. Each remaining sample satisfies its required
inequality with probability at most $1-\delta$ by (5), independently.
The union bound proves the first inequality, without a general-position
assumption.

For the numerical bound set $L=\log(8/\delta)>2$.
The binomial factor is at most
$\binom{(J+2)s}{s}\le(e(J+2))^s$. Also
$\log(J+2)\le L+\log(2L)\le2L$ and
$\delta(J-1)\ge8L-1$. The logarithm of the bound divided by $s$
is at most $2-6L<-10$.

### 2.3. One collection of words for all inputs

Draw $N=\lceil2M\,2^s/B\rceil$ independent uniform words.
For each fixed input $\sigma$, the number $Z$ at ordinary distance
$r$ is binomial with mean at least $2M$. Consequently
$$
       \Pr(Z<M)\le e^M\mathbb E e^{-Z}
           \le\exp(M-2M(1-e^{-1}))<e^{-M/4}.
$$
Conditional on the hit indicators and $Z\ge M$, the error sets
of the first $M$ hits are independent uniform $r$-subsets.
By (6), except with probability $e^{-10s}$, an encoding
distribution on these hits has every bit error exactly $r/s$.
Taking the union bound over all $2^s$ inputs gives failure
probability at most $2^s(e^{-10s}+e^{-M/4})<1$. Thus a common
collection exists. Remove duplicates, and use $r/s\le D$.
This proves (4).

For fixed $0<D<1/2$ and growing $s$, $J=O_D(1)$ and
$B\le V\le B/(1-r/(s-r+1))$. Stirling's formula gives
$B=\Theta_D(s^{-1/2}2^{s H_2(D)})$. This proves (1).
The upper bound in particular comes from balancing bit errors on
the **exact shell**. Merely finding one close word for each input
would handle only uniform weights.

## 3. Relation to previous results

* [Ambainis, Nayak, Ta-Shma and Vazirani, *Dense Quantum Coding and
  Quantum Finite Automata*, Theorems 5.1 and 5.2](https://people.eecs.berkeley.edu/~vazirani/pubs/qc.pdf#page=10)
  give the entropy exponent and a classical construction with
  logarithmic overhead. Their construction uses randomization at
  encoding and reads a coordinate of the decoder word, so it
  applies to the deterministic-decoder restriction here. The
  [end of their proof](https://people.eecs.berkeley.edu/~vazirani/pubs/qc.pdf#page=11)
  gives an overhead of $7\log_2 s$ before integer rounding.
  The entropy exponent itself is therefore not a new consequence
  of the polynomial examples.
* [Kondo et al., Lemma 15 and its geometric interpretation](https://arxiv.org/pdf/2604.21274#page=14)
  describe the inscribed-cube problem for worst-case classical
  random access. Their [equation (186), Conjecture 20 and
  Proposition 21](https://arxiv.org/pdf/2604.21274#page=16)
  identify the vertex restriction with deterministic decoding
  when the message alphabet has size $2^k$. In a general classical
  random access code with randomized decoding, one message may
  determine a point of the **solid** cube. Nothing here equates
  the finite optimum for that larger class with the vertex optimum.
* The single-shell sign estimate (5) is related to the problem of
  counting nonnegative subset sums, for example
  [Alon, Huang and Sudakov](https://people.math.ethz.ch/~sudakovb/nonnegative-k-sums.pdf).
  We used a coarse two-sided bound valid for the needed range of
  subset sizes. The link between half-space depth and random convex
  hulls is classical. See e.g.
  [Hayakawa, Lyons and Oberhauser](https://arxiv.org/abs/2101.04250).
  The elementary vertex test above supplies the exponential failure
  probability used for all inputs at once.

The explicit upper estimate here improves the displayed logarithmic
overhead of the cited classical construction. No claim that this is
the best known finite bound, or that either logarithmic coefficient
in (1) is optimal, is needed.
