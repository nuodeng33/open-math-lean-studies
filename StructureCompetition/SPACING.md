# From an interval cost to an optimal distribution of choices

This elementary partition lemma is used for the two different spectral
costs in this directory. It keeps control of the integer grid and of
the two ends. No smoothness of the limiting marginal cost is needed.

A menu of $r\le k$ increasing positions in $[0,1]$ determines $r+1$
intervals, including possibly empty left and right intervals. Positions
are on a grid of mesh $o(1/k)$, including the two boundary points.
The cost is the maximum of the interval costs. Costs may depend on the
problem size, on $k$ and on whether the interval is at an end. Denote
optimal cost by $V_k$, in whatever scaling is used. Let $k\to\infty$.

**Lemma.** Suppose the following hold.

1. Bounded costs of menus imply $\max k|J|=O(1)$ over their intervals
   $J$. At least one sequence of menus has bounded costs.
2. For each threshold $c>c_0$, there is a positive continuous
   $G_c(x)$, increasing in $c$ and jointly continuous. For intervals
   with bounded scaled lengths, cost $\le c$ implies
   $k|J|\le G_c(x)+o(1)$, for any $x\in J$, uniformly. Conversely,
   $k|J|\le G_c(x)-\epsilon$ for a fixed $\epsilon>0$ implies
   cost $\le c$ for large indices. The same rules hold at the two
   ends.
3. $I(c)=\int_0^1 G_c(x)^{-1}\,dx$ is strictly decreasing with limits
   $>1$ and $<1$ at $c_0$ from above and at infinity respectively.

Then $V_k\to c_*$, where $I(c_*)=1$. Every sequence with costs
tending to $c_*$ has $r/k\to1$. The empirical distribution of its
positions converges uniformly in cumulative distribution to the
probability density $1/G_{c_*}(x)$.

**Proof.** For a lower bound, if a subsequence has cost $\le c$
with $c_0<c<c_*$, every interval contributes at most
$(1+o(1))/k$ to $I(c)$ by uniform continuity. Summing gives
$I(c)\le1$, a contradiction. For $c>c_*$ use the $k$ interior
division points of $k+1$ intervals of equal mass for the density
$1/G_c$. The scaled lengths are uniformly
$I(c)G_c(x)+o(1)$, bounded above and below by positive constants.
Round those points to grid neighbors. The cost bound follows from
$I(c)<1$, the uniform positive lower bound for $G_c$ and the
mesh assumption. For the last assertion fix $c>c_*$ and bound
the mass on any prefix ending at the $j$-th menu point by
$j(1+o(1))/k$. Similarly bound the suffix by
$(r-j+1)(1+o(1))/k$. Now let $c$ decrease to $c_*$ and use uniform
convergence of the densities. Applying the sum estimate to the whole
interval gives $r/k\to1$. The two prefix bounds then give the assertion
at the menu points, and monotonicity controls the intervening values.
$\square$

An equivalent sequence test for condition 2 is to take arbitrary
intervals with left endpoints tending to $x$ and scaled lengths
tending to $G<\infty$. If their costs tend to a continuous function
$L(G,x)$ whose $\le c$ and $<c$ tests are respectively $G\le G_c(x)$
and $G<G_c(x)$, compactness gives both required estimates. This
form permits a region of zero limiting cost below a positive
threshold length.
