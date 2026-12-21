# Stability of the ordinary costs at flat logarithmic density

Use the actual charges and pivots of [LOCAL-FLAG](LOCAL-FLAG.md), with
the pair accounting of [ENERGY](ENERGY.md). The result applies to an
arbitrary subsequence in the order of the program. Intermediate sampling
choices are allowed. All logarithms have base two.

## Statement

Take a nonempty family of $N$ ordinary gates with $z_i>a_i$ and use
any costs $c_i\ge\ell_i$. Write
$$
 y_i=\log z_i,\qquad x_i=\min(1,\log(z_i/a_i)),\qquad
 \rho_i=\tfrac12({\bf1}_{(y_i-2+x_i,y_i]}+{\bf1}_{(y_i-x_i,y_i]}).
$$
Use $x_i=1$ for $a_i=0$. In particular, lifts with $z_i>2a_i$ are
included. Let $F=\sum_i\rho_i$, let $A$ be any measurable set containing
its support up to null sets and let $K\ge1$. Set
$$
 R=\sum_i c_i+2N-\int F^2+\int_A(F-K)^2,\qquad
 \sigma=R/(NK).
$$

**Stability theorem.** For $\sigma\le1$, the empirical distribution of
$c_i/K$ has Wasserstein distance of order one at most $C\sqrt{\sigma}$
from the uniform distribution on $[0,2]$. In particular, for every
interval $J$, open, closed or half-open,
$$
 \left|\frac1N\#\{i:c_i/K\in J\}-\frac{|J\cap[0,2]|}{2}\right|
                  \le C'\sigma^{1/4}.                               \tag{1}
$$
The constants are absolute. The hypotheses only use the charges of
the selected gates, including their costs for old pivots outside the
family. No bound on gaps of the support is required.

For example, $N\sim LK$, $K\to\infty$, $\sum c_i-\int F^2=o(LK^2)$
and $\int_A(F-K)^2=o(LK^2)$ suffice. Then for every fixed
$0<\delta<2$ the proportion in $(2-\delta,2-\delta/2)$ is
$\delta/4+o(1)$. If previously omitted gates form a proportion $o(1)$,
including them changes interval proportions by $o(1)$. When
$c_i\le128K$ and $L\to\infty$, ordinary gates with $z_i\le a_i$
can be omitted at this cost since they have original index at most
$128K$ by LOCAL-FLAG.

## 1. Gate slack and local counts

At gate $i$ write $a=a_i,b=b_i,z=z_i$. To each old pivot $w$
attach its density $\rho_w$ if selected, and zero otherwise.
In formulas with old pivots as subscripts we identify a gate with its
pivot. Write
$$
 E_{ij}=\int\rho_i\rho_j,\qquad
 S_i=c_i-2\sum_{j<i} E_{ij},\qquad S=\sum_i S_i.
$$
The old pivots are partitioned into singletons and pairs
$(v,w)$ with $v\le b$, $w=a+v>z$ as in ENERGY §1.
A singleton $w>a$ pays two, and a singleton with positive overlap
pays at least one. Each pair pays two. For each part $P$, write
$d_i(P)$ for its charges minus $2\sum_{w\in P}E_{iw}$. By ENERGY §2
and the end cases of LOCAL-FLAG, all $d_i(P)\ge0$ and
$\sum_P d_i(P)\le S_i$. For $z>2a$ there are no pairs, and any
old pivot with positive overlap pays two. This last case does not
require that the degree of the new pivot be the product degree.

As $\int\rho_i^2\le1$, we have
$$
 S+N+\int_A(F-K)^2\le R,\qquad |A|\le3N/K,\qquad \int F^2\le3NK.       \tag{2}
$$
The last two bounds follow by expanding $\int_A(F-K)^2\le NK$.
Let $Q_i$ count selected gates with $|y_j-y_i|\le2$, including $i$.
For arbitrary $0\le h_i\le1$,
$$
 \sum_i h_iQ_i\le 6K\sum_i h_i+O(NK\sqrt{\sigma}).                    \tag{3}
$$
Indeed $Q_i\le\int_{y_i-4}^{y_i+2} F$. Integrate the constant $K$
on $A$ and estimate the remaining term by Cauchy–Schwarz. The
multiplier $\sum_i h_i{\bf1}_{[y_i-4,y_i+2]}(s)$ is at most
$\int_{s-4}^{s+4} F(u)\,du$, whose $L^2$ norm is at most $8\|F\|_2$.

## 2. Almost all profiles are close to one of the two end shapes

Put $h_i=\min(x_i,1-x_i)$. We prove
$$
                \sum_i h_i=O(N\sqrt{\sigma}).                        \tag{4}
$$
Use intervals $I_i=(y_i-h_i/32,y_i]$. Consider two gates $j<i$
whose intervals intersect. Restrict attention to either of the
following two cases.

* Both are wide at the top, meaning $x_i,x_j\ge1/2$.
* Both have $x_i,x_j\in[u,2u)$ for the same dyadic $u\le1/4$.

In either case $w=z_j>a_i$ since
$|y_j-y_i|\le\max(h_i,h_j)/32<x_i$. If $w$ has a partner $v$,
then $w>z$, $v=w-a\le a$, $z\le2a$, and $B=z^2/(4a)$ satisfies
$B\ge z-a$ and $B\ge z/4$. Consequently
$$
 2E_{iv}\le(\log(v/B))_+\le\log(1+4(w/z-1))
                    \le4\log(w/z).
$$
The first inequality uses $\rho_i\le1/2$ below $\log a$.
For $H=\max(1-x_i,1-x_j)$, the part $P$ containing $w$ thus has
$$
 \begin{aligned}
 d_i(P)&\ge2-2E_{ij}-4|y_j-y_i|\\
       &\ge (2-x_i-x_j)/2-4|y_j-y_i|\ge3H/8.
 \end{aligned}                                                       \tag{5}
$$
Here $2E_{ij}\le\int\rho_i^2+\int\rho_j^2$ and
$\int\rho_i^2=(1+x_i)/2$. For a fixed $i$, different such $j$ use
different parts because $z_j>a_i$.

For the first group, $\int(\sum{\bf1}_{I_i})^2\le N+S$, since
twice any intersection length is at most $H/16$ and is covered by (5).
For a dyadic group, the integral is at most $u(N+S)$, since each
length is at most $u/16$ and $H\ge1/2$. These intervals are inside
$A$ up to null sets. Cauchy–Schwarz using (2) now gives (4) by
summing the geometric series in $\sqrt u$. In particular (3) yields
$$
                      \sum_i h_i Q_i=O(NK\sqrt{\sigma}).             \tag{6}
$$

## 3. Flatness in the time order

For two selected gates, define the asymmetric discrepancy
$$
 D_{ij}=\int \rho_i|\rho_j-E_{ij}|
                \le2\min(E_{ij},1-E_{ij}).
$$
It vanishes for zero overlap. Throughout this section, when summing
over old pivots we only count a part if it contains a selected old
pivot with positive overlap. There are at most $Q_i$ such parts.

**Later gate with $x_i\ge1/2$.** We have
$$
          \sum_{j<i}\min(E_{ij},1-E_{ij})\le S_i+2h_i Q_i.          \tag{7}
$$
Indeed if $z_j\le a_i$, the overlap is at most $1-x_i=h_i$ by
the length of the lower half-height piece. For $z_j>a_i$, two
charges are available and $2(1-E_{ij})\le d_i(P)+2h_i$, using
the same bound for a possible partner. Thus (7) controls
$\sum_{j<i}D_{ij}$. It also controls $\sum_{j<i,\ x_j<1/2}D_{ji}$:
for those pairs $E_{ij}\le(1+x_j)/2\le3/4$, so
$D_{ji}\le 6\min(E_{ij},1-E_{ij})$.

**Later gate with $x_i<1/2$.** In this case we have the reverse estimate
$$
                      \sum_{j<i} D_{ji}\le 64(S_i+2h_i Q_i).         \tag{8}
$$
For any selected old pivot $w$,
$$
 D_{wi}\le2\int\rho_w|\rho_i-1/2|\le1-2E_{iw}+2x_i.
$$
This proves the required bound on a singleton with positive overlap,
or on a pair $(v,w)$ with $E_{iv}=0$. On a pair with $E_{iv}>0$,
we have $v>B=z^2/(4a)$, so
$$
       w/z>2^{-x_i}+2^{x_i}/4\ge 3/(2\sqrt2)>2^{1/16}.
$$
If selected, $w$ has at least $1/32$ of its mass above $y_i$,
since its density is at least $1/2$ on its last unit interval.
Thus $2E_{iw}\le 1-1/32+x_i$, valid also for an unselected $w$.
As $2E_{iv}\le1$, we have $d_i(P)+x_i\ge1/32$, which pays for both
discrepancies in (8). This is where paired cancellations at a gate
with a very short top interval are controlled.

Write $F_{<i}=\sum_{j<i}\rho_j$ and $F_{>i}=\sum_{j>i}\rho_j$.
Equations (6)–(8) give
$$
 \sum_{x_i\ge1/2}\sum_{j<i}D_{ij}
       +\sum_{x_i<1/2}\sum_{j>i}D_{ij}=O(NK\sqrt{\sigma}).
$$
The inner sums bound the mean absolute deviations, under density
$\rho_i$, of $F_{<i}$ in the first case and $F_{>i}$ in the second.
In the second case use $F_{<i}=F-F_{>i}-\rho_i$.
The total additional deviation is at most
$2\int_A F|F-K|+2N=O(NK\sqrt{\sigma})$ by (2).
Since $c_i=2\int\rho_i F_{<i}+S_i$, this proves
$$
                \sum_i\int\rho_i|2F_{<i}-c_i|=O(NK\sqrt{\sigma}).    \tag{9}
$$

## 4. A uniform coupling

Choose $i$ uniformly, draw $s$ with density $\rho_i$, and independently
take $V$ uniform on $[0,1]$. Then
$$
                   U=\frac{F_{<i}(s)+V\rho_i(s)}{F(s)}
$$
is uniform on $[0,1]$ even conditionally on $s$. Indeed conditional on
$s$ the weights are $\rho_i(s)/F(s)$, precisely the lengths of the
consecutive intervals filled by $U$. Equation (9) and (2) give
$$
 \mathbb E|c_i/K-2U|
 \le \frac{\sum_i\int\rho_i|2F_{<i}-c_i|}{NK}
             +\frac{2}{K}+\frac{2}{NK}\int_A F|F-K|
 =O(\sqrt{\sigma}).
$$
For (1) move each endpoint by $\sigma^{1/4}$ and use Markov's
inequality for the coupling error. This also handles endpoint atoms.
