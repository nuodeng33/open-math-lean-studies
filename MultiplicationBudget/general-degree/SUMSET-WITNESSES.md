# A uniform large sumset by sampling witnesses

This note addresses the terminal cut in the refined error estimate.
All logarithms are to base two. Write $t=\log n$ and let $s\to\infty$.
The number $s$ can grow much more slowly than any positive power of $t$.

## 1. Statement with the probability hypothesis isolated

At most $n$ designated terminal indices produce random integers $Y_a$ on a
successful run. The following hypothesis is needed only at $h=\lceil t\rceil$,
$r=h^2$. Take $r$ disjoint ordered pairs of terminal indices,
where disjoint means that all $2r$ indices are distinct.
Expose first at most $r_0\le h$ of their differences. Prescribe every
remaining difference as a fixed signed sum of the exposed differences.
A sufficient hypothesis is that the probability of success and these
equalities together is bounded, uniformly for the prescribed pattern, by
$$
          (n^{-2}2^{-s})^{r-r_0}\,2^{o(rs)}.                       \tag{1}
$$
In fact, only the signed sums given by paths of a spanning forest will
be used. A reference ancestry experiment permitting a bound
$n^{-2}2^{-s}$ for each fresh pair **given all preceding explorations**
and a total comparison factor $2^{o(rs)}$ suffices. There is no need for
the same conditional estimate in the actual experiment after conditioning
on success.

With probability $1-o(1)$, the following implication holds simultaneously.
On success let $A$ be **any** set of distinct terminal values with
$|A|=N\ge n/t^{O(1)}$ and nonzero difference multiplicities at most
$M=t^{O(1)}$. For every set $D$ of $N$ distinct integers,
$$
                      |A+D|\ge N^2/17.                            \tag{2}
$$
Here the implicit powers in the two hypotheses can be any fixed constants.
No a priori bound on the magnitudes or number of potential choices of $D$
is used. In particular if the available $A,D$ both have size at least
$cW$, $W=sn/t$, take subsets of size $\lfloor cW\rfloor$. This gives
$|A+D|\gg_c W^2$. When $A$ is above the target degree and $D$ consists of
nonnegative pivot degrees of the cut space, the same bound holds for
the rank of the product after dropping low coefficients.

## 2. From a small sumset to many disjoint witnesses

Take deterministic sets $A,D$ satisfying the size and multiplicity
conditions. For an integer $x$ put
$$
    D_x=\{d\in D:x-d\in A\},\quad T_x=|D_x|,\quad Q=\sum_x T_x^2.
$$
Then $\sum_xT_x=N^2$, and $|D_x\cap D_y|\le M$ for $x\ne y$:
the two corresponding elements of $A$ differ by $x-y$.
If $|A+D|<N^2/17$, then $Q>17N^2$ by Cauchy.

Call a sum heavy when $T_x>N^{2/3}$. If there are $k$ such sums with
total weight $L$, Cauchy on the $N$ elements of $D$ gives
$$
          L^2\le N(L+M k^2)\le NL+M N^{-1/3}L^2 .
$$
Since $M N^{-1/3}=o(1)$, $L\le2N$ and these sums contribute at most
$2N^2$ to $Q$.

Use a second family
$$
       D_y^-=\{d\in D:y+d\in A\},\qquad T_y^-=|D_y^-|.
$$
The same pairwise intersection bound holds and the same proof shows
$\sum_{T_y^->N^{2/3}}(T_y^-)^2\le 2N^2$.

For each remaining sum $x$, and any two distinct $d<e$ in $D_x$, take
the witness $(a,d),(b,e)$ where $a=x-d,\ b=x-e$. Thus
$a-b=e-d\ne0$. Also $a-e=b-d=y$. Discard the witness if
$T_y^->N^{2/3}$. The ordered off-diagonal equalities giving any one
such $y$ are at most $(T_y^-)^2$. Consequently there are still at least
$(Q-5N^2)/2$ witnesses, accounting for at most $2N^2$ each from the
two families of heavy centers and $N^2$ for the diagonal before dividing
by two.
For a fixed unordered pair $\{d,e\}$, greedily retain witnesses whose
$A$ endpoints are disjoint. The directed edges $a\to b$ of a fixed
nonzero difference have indegree and outdegree at most one. Each chosen
edge therefore excludes at most three edges including itself.
After these separate thinnings, the collection $\mathcal W$ has
$$
                      |\mathcal W|>2N^2,
                 \qquad |\mathcal W|\le M N^2.                    \tag{3}
$$

Take a uniform $h$-element subset $D'$ of $D$. The expected number of
retained witnesses with both $D$ endpoints in $D'$ exceeds
$2h(h-1)$ by (3). We can also remove all collisions of their $A$
endpoints at negligible expected cost. To see this, fix a witness with
endpoints $(a,d),(b,e)$.

* If a second witness shares an $A$ endpoint and their $D$ endpoints
  are disjoint, there are at most $2N\cdot N^{2/3}$ choices.
  Indeed after choosing the shared $A$ endpoint and its new $D$ mate,
  the sum is determined. It is light, leaving at most $N^{2/3}$ choices
  for the other mate in that sum.
* If just one $D$ endpoint is shared, there are at most $8N^{2/3}$
  choices. Fix a shared $A$ label $a_0$ and a shared $D$ label $d_0$.
  If the new witness pairs these together, its sum $a_0+d_0$ is fixed
  and light. Otherwise its crossed difference $a_0-d_0$ is fixed
  and light in the second family. Each case permits at most $N^{2/3}$
  completions. This is the reason to remove heavy centers of both signs.
* If both $D$ endpoints are shared, the earlier thinning already
  prevents a shared $A$ endpoint.

For any $j$ prescribed elements of $D$, the probability they all belong
to $D'$ is at most $(h/N)^j$. By (3) the expected number of pairs of
selected witnesses sharing an $A$ endpoint is at most
$$
    M N^2\left(2N^{5/3}(h/N)^4+8N^{2/3}(h/N)^3\right)=o(1).
$$
Deleting at most one witness per colliding pair leaves in expectation
more than $h^2$ witnesses for large $n$. There must therefore exist
a set $D'$ with $r=h^2$ witnesses using $2r$ different elements of $A$.
This deterministic extraction does not sample the experiment that produces
$A$.

## 3. Counting the certificate without specifying the other set

Number the elements of $D'$ increasingly as $d_1,\ldots,d_h$.
Specify the **multiset** of $r$ unordered index pairs $i<j$ used by the
witnesses, and sort it in one fixed order. The number of possibilities
is
$$
                  \binom{\binom h2+r-1}{r}\le 4^r.
$$
For each position specify two ordered terminal indices, distinct across
all positions. There are at most $n^{2r}$ assignments. Their values must
obey the edge relations $Y_a-Y_b=d_j-d_i$. This counting does not require
enumerating the actual $d_i$ or the choice of a subset of terminal values.

Take any spanning forest of the resulting multigraph, with $r_0<h$
edges. The difference associated to each other edge is prescribed as
a signed sum of the differences on the unique path in the forest.
This works also for parallel edges. Reorder the prescribed terminal pairs
to expose the forest first and apply (1). The probability of any certificate
on a successful run is at most
$$
 \begin{aligned}
 4^r n^{2r}(n^{-2}2^{-s})^{r-h}2^{o(rs)}
    &\le 2^{2r+2ht-s(r-h)+o(rs)}\\
    &=o(1).
 \end{aligned}
$$
Indeed $h=\lceil t\rceil$, $r=h^2$, and $s\to\infty$.
This proves the simultaneous implication (2). If success and existence
of the required terminal subset hold with probability bounded away from
zero, a specialization with (2) follows.

## 4. Smaller certificates if needed

With (1) assumed at the revised size, the same proof allows any
$h\to\infty$ bounded by a fixed power of $t$
with $hs/t\to\infty$, taking $r=h^2$. One can instead take
$h=\lceil C t/s\rceil$ with $C>2$ fixed when $t/s\to\infty$.
The last union bound then has a negative exponent of order $rs$.
The large-$T$ cutoff and the endpoint count remain valid for all these
choices.
