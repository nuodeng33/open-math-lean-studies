# A one-way comparison and all primitives of a lower output

Let $n=44$ or $56$ and $k=n-32$. The binomial indices are descending as in [FINITE-GAP-CYCLES](FINITE-GAP-CYCLES.md). Put
$$
          \mathcal D=\frac{32!}{n!}\partial_X^k .
$$
In binomial coordinates this is precisely truncation through row 32. We use $K_a$ for the full real same-degree closures, $H_a$ for their monic open gaps and $B_a=\overline{H_a}$ in the monic chart. Let $K_{32}^*$ be the union of the closed regular images of the three dominant six-product histories, allowing leading normalization and translation. The supplementary images need not be contained in this union. By [SYNTHESIS](SYNTHESIS.md) their closures form a lower-dimensional set.

A map below is a fixed affine map of monic coefficients, extended linearly using the leading coordinate. The normalized head means
$$
             y_1=x_1,\qquad y_2=x_2+h,\qquad y_3=x_3+3h x_1.        \tag{1}
$$

## 1. The forced member of any finite list

Assume there is a centered monic $Y\in H_n$ with $x_2x_3\ne0$. It suffices that one such orbit is transported. Suppose that for every $b\in\mathbb R$, $s>0$, some member $D$ of a fixed finite list with (1) takes $T_b\delta_s^n Y$ into $B_{32}$. The constants $h$ can differ and no restrictions apply below the head. Then some member of the list has the form
$$
              D=P(\partial_X)\mathcal D\pmod{\Pi_2},\qquad
           P(\xi)=1+\sum_{j=2,4,\ldots,28} c_j\xi^j .              \tag{2}
$$
In particular this conclusion holds for any finite list carrying the monic open gap into the next closed gap, if the sending gap is nonempty. For the orbit claim it is enough to use any infinite set of centers and, at each such center, a sequence of positive scales tending to zero.

Indeed put $D^{[b]}=T_{-b}^{32}DT_b^n$, $p_j(b)=D^{[b]}_{j0}$, $q_j(b)=D^{[b]}_{j2}$. At the chosen center and along a subsequence use one member of the list. If either column has a nonzero odd entry at $5\le j\le29$, the output rescaling of [FINITE-GAP-CYCLES §3](FINITE-GAP-CYCLES.md) gives one of the impossible profiles of [PAIRED-ODD](PAIRED-ODD.md). In detail let $j_0,j_2$ be their first such indices, omitting absent columns. For
$$
                  M=\max(3/(j_0-3),\,1/(j_2-3))
$$
the output after dilation by $s^M$ has all even active entries tending to zero and nonzero third entry tending to zero. Its other odd ratios to the third entry tend to a single nonzero axis or a nonzero pair of the type $(\ell+2,3\ell)$, since before the final dilation the odd entries are $p_j(b)+s^2x_2 q_j(b)+O(s^3)$. This contradiction proves vanishing of both odd columns. Finiteness then gives a member for which those polynomials vanish identically.

The binomial translation identity holds also between **different degrees**. Indeed
$$
                D^{[b]}_{ji}=\sum_{v=0}^{\min(i,j)}
                  \binom jv\frac{p_{j-v}^{(i-v)}(b)}{(i-v)!}.
$$
Use the coefficient of $t^i$ in $T_{-b}^{32}D T_{b+t}^n e_0$ to see this. At $i=2$ and odd $3\le j\le29$, vanishing of the odd entries also at rows 1 and 3 by (1) gives $j\,p_{j-1}'=0$. Thus the even entries through 28 are constant. The full formula at $b=0$ proves (2) with $c_j=p_j(0)/j!$. In particular no low coefficient of the sender with index $i>29$ can influence any row through 29. The proof is specific to the **receiving** six-product angular tests.

There is a useful distinction in the quantifiers. At every fixed $Y$ with $x_2x_3\ne0$ and every center outside one finite exceptional set, all successful choices at sufficiently small scales have form (2). A finite list is still allowed to switch to a different kind of operator at large scales. This step by itself does not force the derivative comparison for an arbitrary adaptive finite list.

## 2. Exact criterion for a single map

For the actual cones the following assertions are equivalent.

1. There is a normalized map (1) sending $H_n$ into $B_{32}$.
2. $\mathcal D B_n\subseteq B_{32}$.
3. Every polynomial in $\mathcal D^{-1}(K_{32}^*)$ belongs to $K_n$.
4. There is a bounded, possibly infinite, adaptive list sending $H_n$ into $B_{32}$, in which every monic map through row 29 is triangular with unit diagonal in binomial coordinates.

The real content of assertion 3 is the full affine fiber. With
$$
       \mathcal I X^i=\frac{\binom n{32-i}}{\binom{32}{32-i}}
                                   X^{i+k},\qquad 0\le i\le32 ,
$$
it requires $\mathcal I x+R\in K_n$ for **every** $R\in\Pi_{k-1}$ and every $x\in K_{32}^*$. One may equivalently test all regular real six-product outputs of the three dominant histories. This use of the dominant regular closure is exact for the closed-gap comparison. Assertion 3 does not assert that a lower target supplied only by an exceptional history has the same property.

To prove the equivalence, if $H_n$ is empty all claims hold. Otherwise assertion 1 implies (2) by §1 and therefore implies assertion 4. In assertion 4, for each fixed $Y\in H_n$ choose a successful $D_s$ at $\delta_s^nY$ for $s\to+\infty$. Then
$$
                  \delta_{1/s}^{32}D_s\delta_s^nY\in B_{32}.
$$
Modulo $\Pi_2$ the left side tends to $\mathcal D Y$, since each strict triangular entry from column $i<j$ is multiplied by $s^{i-j}$ and the list is bounded. Delete the three free entries before passing to the limit in the closed gap. This proves assertion 2 by continuity, including all of $B_n$. It suffices here to bound the entries in just the first 29 rows. The implication from 2 to 1 is immediate.

In the monic chart
$$
            B_{32}=\Pi_{32}^{\rm monic}
                      \setminus \operatorname{int}K_{32}^* .
$$
Indeed the supplementary closures have empty interior, so the closures of the complements of $K_{32}$ and $K_{32}^*$ agree. In particular the regular outputs lie outside $B_{32}$. Assertion 2 forces every primitive of a regular monic lower output to belong to $K_n$. Approximate any monic member of $K_{32}^*$ by such outputs and keep its specified remainder fixed. This proves assertion 3 for monic inputs. Nonzero leading coefficients follow by homogeneity. Leading coefficient zero gives a receiving polynomial of degree at most $n-1$, already in $K_n$ by [BOUNDARY-AXES](BOUNDARY-AXES.md). Conversely assertion 3 sends $H_n$ under $\mathcal D$ into the complement of $K_{32}^*$, hence into $B_{32}$. This completes the proof.

For a **specified** map of type (2), put $P_t(\xi)=P(t\xi)$. It carries $H_n$ into $B_{32}$ if and only if
$$
          \mathcal I(P_t(\partial_X)^{-1}x)+R\in K_n
  \quad(t\ge0,\ x\in K_{32}^*,\ R\in\Pi_{k-1}).                    \tag{3}
$$
The inverse is a truncated polynomial in differentiation, since the constant term is one. This follows by the same density argument applied to the surjective maps $P_t(\partial_X)\mathcal D$. For $t>0$ these are dilation conjugates of the original map modulo the three free entries. The case $t=0$ follows by closure. Taking $t=1$ gives the converse. Adding a freely adjustable centered quartic term of order 28 in $P$ does not change the test, by [GAP-RIGIDITY](GAP-RIGIDITY.md).

## 3. Additional restrictions on the even Appell terms

Assume $H_n\ne\varnothing$, and suppose a map (2) carries $H_n$ into $B_{32}$. Then all the following hold.

* $P(\partial_X) X^{32}\in B_{32}$. Indeed $X^n\in B_n$ by contracting any centered gap point, and transport extends by closure. Consequently a single nonzero active term in $P-1$ is impossible by [ALL-LINES](ALL-LINES.md). The term of order 28 is free.
* If there is any active term, an entire nonempty open subset of the **actual** lower gap has every primitive in $\operatorname{int}K_n$. In fact [GAP-RIGIDITY](GAP-RIGIDITY.md) applied to $P(\partial_X)$ implies it cannot send $B_{32}$ into itself. The lower gap is nonempty since $H_n$ is nonempty. By continuity there is an open set $U\subset H_{32}$ with $P(\partial_X)U\subset\operatorname{int}K_{32}^*$. The inverse image $\mathcal D^{-1}(U)$ in the monic chart is open and belongs to $K_n$ by (3). The same conclusion holds for all free input changes of this family. In particular if $\mathcal D(H_n)$ is dense in $H_{32}$ in the sense $H_{32}\subset\overline{\mathcal D(H_n)}$, only the term of order 28 can survive.
* Arbitrarily large powers cannot all be used if $P$ has an active term. More precisely, only finitely many integers $m>0$ can have $P(\partial_X)^m\mathcal D$ sending $H_n$ into $B_{32}$. Let $a\le26$ be the least active order of $P-1$, with coefficient $c\ne0$. Apply a putative sequence of such powers to $X^n\in B_n$. Conjugate by the lower dilation $\delta_{m^{-1/a}}$ and let $m\to\infty$. This puts $\exp(c\partial_X^a)X^{32}$ in $B_{32}$ by a finite polynomial limit, contrary to the regular even profiles of [GAP-RIGIDITY §§5–6](GAP-RIGIDITY.md).
* No nonconstant straight segment of active coefficients can start at the derivative inside the admissible set. In fact if $P=1+t Q$ with a fixed active part $Q\ne0$, the allowed nonzero values of $t$ must be bounded away from both zero and infinity. In the first case conjugate by the dilation $|t|^{-1/j}$ for the greatest active order $j$ present in $Q$. This leaves just one active term in the limit. The centered quartic, which may diverge, can be deleted first. In the second case use the least such order. Both contradict [ALL-LINES](ALL-LINES.md). More generally the maximum of $|c_j|^{1/j}$ over active orders in any admissible nontrivial $P$ must be achieved to within a fixed positive factor by at least two orders. Otherwise normalization by this maximum gives one of the same excluded axes. No new list of centers is needed.

## 4. A linear comparison of the full errors

Assertions 1–4 imply
$$
       \mathcal E_n\ \le\
           \frac{\binom n{29}}{\binom{32}{29}}\,\mathcal E_{32}^*
               \ \le\ C_n\mathcal E_{32},                         \tag{4}
$$
where $\mathcal E_{32}^*$ is the unit-sphere worst error for $K_{32}^*$. The first factor can be reduced from the norm of the full right inverse because the lower quadratic readouts are independent.

Indeed let $Y$ have coefficient norm one. Then $\|\mathcal D Y\|\le1$ by binomial truncation in ordinary Euclidean coordinates. Choose a nearest $x\in K_{32}^*$ and reset its entries at degrees $0,1,2$ to those of $\mathcal D Y$. This operation preserves $K_{32}^*$ and cannot increase distance. Assertion 3 gives
$$
                  Y+\mathcal I(x-\mathcal D Y)\in K_n .
$$
On the retained rows the largest inverse multiplier is $\binom n{29}/\binom{32}{29}$, proving the first inequality.

For the second inequality, the remaining images are contained in the zero set of a fixed nonzero polynomial. Every ball has a subball of a fixed positive relative radius avoiding that zero set, by normalizing the polynomial maximum on the half ball and bounding the gradient on the unit ball by equivalence of norms. Apply this to the ball of radius $\operatorname{dist}(p,K_{32}^*)/2$ about a unit vector $p$ as in [FINITE-GAP-RESOLUTION §5](FINITE-GAP-RESOLUTION.md). Its subball misses the entire $K_{32}$ and has center of norm at most two. Homogeneity gives the asserted comparison with a constant independent of the errors.

A genuine comparison by a fixed normalized coefficient map would thus need to prove the inclusion of all primitives in assertion 3. One inexpensive representative in each fiber leaves this requirement open. In degree 44, [TRIANGULAR-HEAD §3](TRIANGULAR-HEAD.md) excludes a generic construction preserving the same four-product space. [DOUBLE-POLE-44](DOUBLE-POLE-44.md) gives common real lower data at which all four global marking changes occur while the derivative stays fixed. These issues concern proofs of sufficiency. We have not proved the inclusion for all lower targets.
