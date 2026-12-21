# A uniform error bound for the unrestricted deficit

Let $t_m=\log_2 m$. In the real same-degree model, with no cap on any
intermediate degree,
$$
       m^2-d(m)=\frac{m^2}{t_m}
             +O\!\left(\frac{m^2\sqrt{\log_2 t_m}}{t_m^{3/2}}\right).
                                                                    \tag{1}
$$
The upper bound on the deficit is already stronger in
[GENERAL-TAPERED](GENERAL-TAPERED.md). We prove the lower bound here.
All logarithms below have base two, except in natural exponentials.

Our ingredients are the independent-output point in
[ROBUST-GROWTH](ROBUST-GROWTH.md) §1, the projective choice principle and
ancestry comparison in [PROB-PACK](PROB-PACK.md), and the Fourier estimate
in [PIVOT-CONCENTRATION](PIVOT-CONCENTRATION.md). We use a variable cut
and allow repeated entries in intermediate pools. Repetitions are controlled
by two estimates on the empirical distributions. This avoids paying a fixed
loss at every node of a tree with order $\log n\log\log n$ leaves.

## 1. Localizing the available parameter loss

For an independent output of degree $r$ with $n$ irredundant gates, put
$$
 t=\log n,\quad K=n/t,\quad E=n^2+4n+1-r,\quad
 E_p=\sum_{i\le p}c_i,\qquad a=t-E/K^2 .
$$
In particular $0\le E_p\le E$. We prove $a=O(\sqrt{t\log t})$ from above.
Suppose there is a sequence along which $a/\sqrt{t\log t}\to+\infty$.
Thus $a>0$ and $E<tK^2$.

For a positive real $s$ put $p=n-\lfloor sK\rfloor$ and
$B_s=(E-E_p)/K^2$. Start with $s=a/16$ and double until
$a+B_s\le16s$. This stops with
$$
  s\le t/8,\quad 8s\le a+B_s\le16s,\qquad
  s/\sqrt{t\log t}\longrightarrow\infty .                            \tag{2}
$$
Indeed $B_s$ is nondecreasing and $a+B_s\le t$.
Write $S=sK$, $k=n-\lfloor S/2\rfloor$. We have $p\ge7n/8$,
and $(p,k]$ contains at least $S/4$ gates with $c_i\le128K$ for large $n$,
since the total loss there is at most $16sK^2$.

Use the uniform distribution $\mu$ on the first $p$ new pivots. Since
$x^2/y\ge2x-y$ for $y>0$,
$$
 \frac{p^2}{E_p+p}\ge\frac{2p}{K}-\frac{E_p+p}{K^2}
        \ge t+a+B_s-2s-o(1)\ge t+6s-o(1).
$$
We have $2t\ge t+8s$. By the Fourier estimate, for $q_0=\lceil2^{64}t\log t\rceil$
and all integers $q\ge q_0$,
$$
                 \|\mu^{*q}\|_\infty\le n^{-2}2^{-5s} .             \tag{3}
$$
The factor $2^{52}t$ in that estimate is absorbed since $\log t=o(s)$.

We also need a relative form of the cut constraint. In raw parameter space
restrict the directions of the first $p$ gates to the derivatives of
their weights under derivations of the coefficient field over $\mathbb Q$.
This costs exactly $E_p$ dimensions by the relative derivative fact in
ROBUST-GROWTH. Leave all later weights unrestricted. The resulting
Jacobian image still contains $P_r$, since the derivatives of the
independent output coefficients are realized inside this restriction.
The kernel and the rank after projection modulo $P_r$ are each at most
$E-E_p$. All cross variations from $V_k$ into the $l=2(n-k)$ later input
slots are still present. Thus the space $U$ of the $l$ sensitivities satisfies
$$
       u=\dim U\ge l-\frac{E-E_p}{k+2}\ge S/2,\qquad
       \dim((V_k U+P_r)/P_r)\le 16s K^2.                            \tag{4}
$$
Here $l\sim S$ and $(E-E_p)/(k+2)=O(S/t)$. As in PROB-PACK §1,
we record $U$ as a Grassmannian point. The dimension and the second
inequality of (4) hold under the projective specializations that follow.

## 2. Pool sizes and acceptance

Let $d=\lceil\log(4q_0)\rceil=O(\log t)$. Use the available gates with
$c_i\le128K$ in order after the original prefix through $p$. One accepted
pair of parent degrees gives one entry in the new pool. The previous
pivot set is always preserved. An entry can equal an earlier pivot.
Define
$$
 N_j=\left\lfloor\frac{S}{100 j^2}\right\rfloor\quad (1\le j<d-2),
 \qquad N_{d-2}=\lfloor S/100\rfloor,\quad
 N_{d-1}=\lfloor N_{d-2}/8\rfloor,\quad N_d=\lfloor N_{d-1}/8\rfloor .
$$
The sum is less than $S/4$. Each size lies between $n^{1-o(1)}$ and
$S/100$, and $N_d\gg S$.

Propose two independent samples from $\mu$ at level one, and two independent
uniform indices into the previous pool thereafter. Require the ordered
pair of degrees to be permitted at the gate, as in PROB-PACK §1.
**Allow repeated values** up to and including level $d-2$.
At each of levels $d-1,d$, also require all parent indices used at the
level to be distinct, and the new value to differ from previous values
at that same level. Condition at the current gate on these requirements.

We stop on failure of the following checks after each level $1\le j<d$.
Write $\nu_j$ for its empirical probability distribution, giving equal
mass to entries with multiplicity. Put $M_0=n/p\le8/7$ and define
$$
 Z=\begin{cases}
       1,&s\le t^{3/4},\\
       \log t,&s>t^{3/4}.
    \end{cases}
$$
Use an absolute constant $A$, chosen sufficiently large. The checks are
* every set of at most $h=\lceil128K\rceil$ values contains at most
  $A K Z$ entries of this pool, counting repetitions,
* $\|\nu_j*\nu_j\|_\infty\le M_j/n$.

Here are deterministic bounds used to choose $M_j$.
For the first $d-2$ levels let
$$
 b_j=(1-C_1 Z j^2/s)^{-1},
$$
where, for example, $C_1=1000A$.
For the two last levels let $b_{d-1}=b_d=4$.
For $j<d$ take $M_j=b_jM_{j-1}+1/t$.
Indeed $Zd^2/s=o(1)$ and $\sum_{j\le d-2} Zj^2/s=o(1)$, so
$M_j\le2$ through level $d-2$ and $M_{d-1}\le9$ for large $n$.

Conditional on any history passing the earlier checks, the probability
of a proposal having forbidden degrees is at most $2AKZ/N_{j-1}$ for
$j\ge2$, or $2h/p$ for $j=1$. This uses the first check separately for
the first degree and the possible exclusions given each first degree.
For $j\le d-2$ it is at most $C_1 Z j^2/s$. At either last level, excluding
parent indices already used and a repeated index inside a pair costs at most
$4N_j/N_{j-1}+1/N_{j-1}\le1/2+o(1)$. The probability of duplicating a sum
already in the current pool is at most $N_jM_{j-1}/n\le9/800$.
Thus **each** accepted proposal has conditional probability at most
$b_j$ times its original proposal probability. In particular any prescribed
output value at a gate in level $j$ has conditional probability at most
$b_j M_{j-1}/n\le 40/n$. At the first level use
$\|\mu*\mu\|_\infty\le1/p$.

## 3. Why the empirical checks succeed

All bounds here are uniform conditional on any history through the preceding
level that has passed the checks. Put $N=N_j$ with $j<d$.
If $L=\lceil A K Z\rceil$ entries use at most $h$ values, choose their
positions and at most $h$ positions for the first occurrences among those selected, padding
to $h$ if needed. Every other position in this selection must hit one
of at most $h$ already specified values. Thus for $L\le N$ the probability
is at most
$$
             \binom NL 2^L(40h/n)^{L-h}.                             \tag{5}
$$
If $L>N$ there is nothing to check. Take, for instance, $A=4096$.
The logarithm in (5) divided by $L$ is at most
$$
         \log(s/Z)+O(1)-(1-h/L)\log t.
$$
For $s\le t^{3/4}$ we have $h/L<1/16$ for large $n$.
For $s>t^{3/4}$ we have $h/L=O(1/\log t)$ and $\log(s/Z)\le
\log t-\log\log t$. In both cases the bound tends to $-\infty$.

For the other check consider the $N$ draws $Y_1,\ldots,Y_N$ in the pool.
With probability $1-o(1/d)$ no value occurs more than $b=\lceil t^2\rceil$
times. Indeed selecting any $b$ equal positions gives the bound
$\binom Nb(40/n)^{b-1}$ by exposing the first value.
For fixed integer $z$ count unordered pairs with sum $z$ as draws arrive.
The new count at position $i$ is
$\#\{v<i:Y_v=z-Y_i\}$. Its conditional mean is at most
$(i-1)b_jM_{j-1}/n$, by §2. Stop adding increments once a preceding
value has occurred more than $b$ times. The increments now lie in $[0,b]$
and the conditional mean bound still holds.

By the bounded-difference martingale inequality applied after subtracting
the conditional means, the probability that the stopped count exceeds
$$
           \frac{N(N-1)}2\,\frac{b_jM_{j-1}}n +\frac{N^2}{4nt}
$$
is at most $\exp(-N^3/(32n^2t^2 b^2))$.
This is $\exp(-n^{1-o(1)})$. There are at most $p^{2^{j+1}}$
possible sums, since a value is always a sum of $2^j$ original entries.
The logarithm of this number is $O(t^2\log t)$, so a union bound suffices.
When there is no stop, doubling the unordered count and including the diagonal
requires at most $b$ extra pairs at a given sum, since all their values
must equal $z/2$. Hence
$$
       \|\nu_j*\nu_j\|_\infty
          \le b_jM_{j-1}/n+1/(2nt)+b/N^2\le M_j/n ,
$$
since $N=n^{1-o(1)}$. Summing the conditional failure probabilities
over $O(\log t)$ levels, all checks pass with probability $1-o(1)$.

## 4. The comparison on selected ancestries

Use the independent proposal experiment of PROB-PACK §3 with the
present pool sizes, including the possibility of shared nodes.
In the actual experiment restrict to successful runs. For any event
on the labeled ancestry of $h'$ prescribed terminal indices, the actual
probability of success and the event is at most its reference probability
times
$$
        \prod_{j=1}^d b_j^{h'2^{d-j}}=2^{o(h's)}.                   \tag{6}
$$
As before, specify the demanded proposals and integrate all unspecified
draws in chronological order. Failure is an absorbing state. Stopping on failure can only decrease
the mass of a specified ancestry. The exponent in (6) is
$$
 O\!\left(h'\left[1+\frac{t\log t\,Z}{s}
                            \sum_{j\ge1} j^2 2^{-j}\right]\right)
 =o(h's)
$$
by (2) when $Z=1$, and by $s>t^{3/4}$ when $Z=\log t$.
The top two levels cost only a constant per terminal index.

We give the details when the number of indices grows with $n$. In the
reference experiment require distinct parent indices among demanded
nodes of the last two levels, an automatic property on actual runs.
Fix these two levels first. For up to $O(t)$ terminal indices the
remaining graph has at most $O(t^2\log t)$ nodes. In a new exploration
of one pair, each parent request above the bottom pool has probability
$n^{-1+o(1)}$ or smaller to hit a previously seen index at that level.
This holds conditional on the earlier explorations and their values.
Four or more new collisions therefore have probability at most
$n^{-4+o(1)}$. With fewer collisions, at least one of the eight
quarter trees is untouched, by the marking argument in PROB-PACK §4.
Its independent sum has at least $q_0$ leaves. Thus a prescribed difference
of the two terminal values has conditional probability at most
$$
            n^{-2}2^{-5s}+n^{-4+o(1)}\le n^{-2}2^{-4s},              \tag{7}
$$
since $s\le t/8$. Here unexamined nodes draw fresh parent indices,
and at level one they draw independent values from $\mu$. Coincidences
between the numerical values of independent draws require no exclusion.

For one terminal index the probability of a low value, intersected
with success in the actual experiment, is at most
$$
           2^{o(s)}[n^{-1+o(1)}+(r+1)n^{-2}2^{-5s}]=o(1)
$$
by (6), distinguishing any collision from no collision. Hence with probability
$1-o(1)$ the construction succeeds and at least half the terminal values
exceed $r$. To bound differences take $H=\lceil4t/s\rceil$ and prescribe
$H$ disjoint ordered pairs of terminal indices with equal differences.
Reveal the first difference and apply (7) to each further pair.
By (6) the union bound over at most $n^{2H}$ lists is
$$
     n^{2H} 2^{o(Hs)}(n^{-2}2^{-4s})^{H-1}
           =2^{2t-4s(H-1)+o(Hs)}=o(1).
$$
Therefore a specialization exists with $w\gg S$ distinct final pivots
above $r$ and multiplicity at most $3H$ for every nonzero difference.

## 5. Contradiction and return to the original budget

Combine the $w$ high pivots with the $u$ pivots of $U$.
The number of distinct sums, all strictly above $r$, is at least
$$
          \frac{(wu)^2}{wu+3Hu(u-1)}
                   \gg S^2/H \gg s^3K^2/t .
$$
This uses $u\ge S/2$ and $w\asymp S$. Each distinct sum contributes a
different degree in the high projection. Since $s^2/t\to\infty$,
this contradicts (4). We have shown for every independent output
$$
     E\ \ge\ \frac{n^2}{\log n}
            -O\left(\frac{n^2\sqrt{\log\log n}}{(\log n)^{3/2}}\right).
$$
At a dense target there is no nonzero rational relation, hence such
an output exists for some $n\le m$. If $n<m/2$ then $r\le n^2+4n+1$
already suffices. Otherwise use the preceding bound, the fact that
$x^2-x^2/\log x$ is increasing for large $x$, and $\log n\asymp\log m$.
This gives (1) with the other direction supplied by the construction.
