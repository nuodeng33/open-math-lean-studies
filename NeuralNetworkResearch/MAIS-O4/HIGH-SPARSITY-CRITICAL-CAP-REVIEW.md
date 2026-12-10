# Independent review of the high-sparsity critical cap

The classical argument establishes $c^*(m,n,1-q)=1$ for each fixed $n\ge2$ and $n<m\le2n$ at all sufficiently small positive $q$. It also gives the explicit sufficient range $0<q\le10^{-29}m^{-14}$ when $m=n+1$. I checked the localization, the strict comparison at positive $q$, and the constants in the explicit range. [Proof under review](HIGH-SPARSITY-CRITICAL-CAP.md)

## Localization and equality

The $d=m-n$ unit antipodal pairs have total trial loss $dq^2/3$. The two separated own-singleton samples force every squared column norm to tend to one and every bias to zero. Cross-singleton errors force the limiting Gram matrix to be $I-H$ with $H\ge0$ entrywise. Keeping exact two-active events bounds the limiting scaled loss below by $\sum_{i<j}h_{ij}^2(2-h_{ij})/3$. The factor $S^{m-2}$ tends to one.

The nullity of $I-H$ is at least $d$. Each connected component contributes at most one Perron eigenvector at eigenvalue one. In a singular component the weighted Cauchy–Schwarz factor is at most one by the secant inequality and $I-H\succeq0$. Equality forces a positive edge of weight one. That edge exhausts the component's cost, so equality in the total trial bound gives exactly $d$ unit edges with all other vertices isolated.

## Strict comparison at positive sparsity

For a uniform own input and a fixed partner offset, the intercept risk is $C^1$ and piecewise $C^2$. The global curvature bound of $-3$ and the local bound of $19/10$ give the full row's core risk a lower curvature of $7q/4$ after averaging. Independence gives nuisance variance $v\sum_j g_{ij}^2$. Summed across rows, the mean-intercept projection saves at least $(7/4)qvU$, where $U$ sums squared Gram entries over unordered interblock edges.

The joint-active derivative at the antipodal limit is $-1/6$. The $14\eta$ bound on its variation keeps the derivative above $-1/5$. The projection estimate bounds the sum of pair deficits by $(9/8)U$. The factor counts an interpair edge with weight $1/2$ from each end and a pair-to-single edge once. Restoring antipodality therefore costs at most $(9/20)q^2U$, strictly below the saved loss when $0<q\le1/100$ and $U>0$. If $U=0$, the same deficit bound forces exact antipodality.

## Explicit range and scope

For $m=n+1$, I checked the two-point bounds with $\delta=\epsilon^2/(5000m^5)$, the passage from the raw pair-event comparison to $F(H/\rho(H))\le1+200m^3\delta$, and the secant slack estimate. The resulting nonpair magnitudes are at most $\max(8\delta,2\sqrt{1000m^5\delta})\le\epsilon$. The stated bound on $q$ implies $q\le\delta^2/9$.

Compact attainment at each cap turns the block classification into strict suboptimality at every $c<1$. The block argument gives the endpoint value $(m-n)F_2(S)$ in terms of the one-axis pair infimum. The explicit balanced value $B_2(S)$ applies on the intersection with the earlier O49 pair regime. At $m=2n$ the new argument establishes global block optimality among arbitrary tied weights, extending the previous column-one-sparse result. The earlier three-feature O4 limit gives $c^*\to1$, while the strict comparison here gives equality at fixed positive $q$ in the stated ranges. [Attainment and cap identity](ATTAINMENT-AND-PLANAR-JUMPS.md) · [Three-feature asymptotic](THREE-FEATURE-HIGH-SPARSITY.md) · [O49 pair theorem](../MAIS-O49/BALANCED-PAIR.md)
