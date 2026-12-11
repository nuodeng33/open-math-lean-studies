# Outer localization at the dense pentagon cap

A competitive all-five-column model at the dense pentagon cap must satisfy
$$
D<0.0013555441,\qquad 0.005<\rho<0.050 .
$$
Here $D$ is the deficit of the summed row efficiencies from rank two and $\rho$ is the anisotropy of the trace-two planar frame. The lower bound on $\rho$ is the near-tight exclusion. The upper bound sharpens the earlier $0.1$ localization using the circular geometry of the efficiencies. The intervening anisotropic region remains open. [Inner and initial compact bounds](DENSE-PENTAGON-CAP.md)

## 1. One-percent efficiency caps

For every efficiency bin $[i/100,(i+1)/100]$ with $0\le i<93$, bound the optimized independent row excess gain $\Delta(p)$ by a certified integer multiple of $10^{-9}$. The verifier reuses the four-partner gain envelope for positive normalized intercept. Negative intercepts do not give excess gain for $p<0.93$, and the low own-slope analytic bound covers the omitted $t<0.1$ endpoint. Each proposed cap is verified on the two-variable box of own slope and intercept. The numerical profile only proposes the caps.

The sum of the five bin lower endpoints is at most two. By the earlier third-largest efficiency bound, at most two rows can have bin index above 60. With these two restrictions the maximum permissible sum of caps is $0.000419567$, by integer dynamic programming with capacity 200. A competitive model needs
$$
\sum_i\Delta_i-D/12>0.000272,
$$
so $D<0.0017708041$ at this stage.

For the normalized regular pentagon the spectral identity and tight harmonic bound imply
$$
D\ge \frac{\rho^2(A-B\rho)}{1+\rho},
\qquad A=(3-\sqrt5)/2,\quad B=\sqrt5-1 .
$$
On $[0,0.1]$ this lower bound increases, since its derivative has the sign of $2A+(A-3B)\rho-2B\rho^2$ for $\rho>0$. The verifier checks the sign using $2A-0.32B>0$. Substitution of $\rho=0.083$ now excludes $\rho\ge0.083$ in the competitor domain.

## 2. Circular efficiency constraints

For row $i$, write $v_i=1+\rho t_i$ for its normalized frame response, so $l_i=p_i v_i$. The efficiency identity gives
$$
1-p_i=\sum_{j\ne i}\rho_{ij}^2 p_j\,v_j/v_i.
$$
Since $\rho<0.083$, the adjacent and nonadjacent coefficients on the right exceed $0.553$ and $0.080$, respectively, by the ratio bound $v_j/v_i\ge(1-\rho)/(1+\rho)$. This yields five necessary linear inequalities
$$
p_i+0.553(p_{i-1}+p_{i+1})+0.080(p_{i-2}+p_{i+2})\le1.
$$
For adjacent $i,j$ the reciprocal off-coefficient product is $h^2$, where $h=\cos(\pi/5)$. Their two squared ratios are bounded above by $(1-p_i)/p_i$ and $(1-p_j)/p_j$. As $h^4>0.428$,
$$
(1-p_i)(1-p_j)\ge0.428p_i p_j .
$$

Place a largest efficiency at index zero by rotation and order its two adjacent efficiencies by reflection. These orderings carry over to the bin indices. The verifier starts with every index between 0 and 92 and intersects each search box with the five linear upper bounds and the total budget. It discards a box if the adjacent product comparison already fails at its lower indices, or if three indices exceed 60. The sum of the maxima of the row caps over the remaining index intervals gives an upper bound. Bisection of the remaining integer boxes terminates with maximum $0.000384962$. This gives $D<0.0013555441$. The increasing spectral lower bound excludes $\rho\ge0.071$.

## 3. Reconstructing the spectral direction from efficiencies

There is a further pruning step that uses the efficiencies directly as coordinates. Write
$$
v_i=(\cos 2\theta_i,\sin 2\theta_i),\quad
u=\rho(\cos2\phi,\sin2\phi),\quad
b=\sum_i p_i v_i,\quad A=2I-\sum_i p_i v_i v_i^\top,\qquad
\ell_i=p_i(1+u\cdot v_i).
$$
The first Fourier harmonic of the normalized lengths is $2u$. Consequently
$$
Au=b,\qquad D=2-\sum_i p_i=b^\top u=u^\top A u,\qquad \sum_i \ell_i=2.
$$
Here the first identity follows by substituting the $\ell_i$ into their first harmonic, and the second follows by summing their lengths. In the compact domain with $\rho<0.071$ the smallest eigenvalue of $A$ is greater than $0.22$. Indeed $\sum_i|p_i-\ell_i|\le2\rho$, and therefore
$$
\left|\sum_i p_i e^{4\mathrm i\theta_i}\right|
\le(\sqrt5-1)(1+2\rho)+2\rho .
$$
The smaller eigenvalue of $\sum_i p_i v_i v_i^\top$ is half its trace minus half the modulus in this formula. Since $A$ differs from the orthogonal rotation of this matrix by $D I$, the same bound gives the claimed lower bound on its smaller eigenvalue.

The verifier covers the stratum $0.060\le\rho\le0.071$ by efficiency boxes. In each box it intersects the coordinates with the total budget, order, adjacent product and linear response constraints from Section 2. It then encloses $u=A^{-1}b$ using the explicit two-by-two inverse and the positive determinant bound. It intersects the deficiency intervals from $2-\sum_i p_i$, $b^\top u$, and $0.22|u|^2\le D\le2|u|^2$. It also uses the normalized length sum to intersect the lengths and efficiencies again. Empty intersections exclude the geometry; otherwise the same row caps and deficiency bound give a loss test. The check visits 2,135 boxes and excludes every leaf by geometry or gain budget. In particular every remaining competitive model has $\rho<0.060$.

## 4. Actual off-coefficient profiles in the next stratum

For $0.055\le\rho\le0.060$ apply the same efficiency-box contractions. If the circular budget does not already exclude a box, compute enclosures for all four actual normalized off coefficients in each row from its recovered lengths. The independent row gain envelope then uses those four ranges instead of the universal equalized row. The profile calculation retains the upper moment from squared-coefficient equalization within these ranges and also uses the centered mean-value bound from the near-tight proof.

The intercept subdivision can discard some intervals using the stationary equation. Consider the extended row gain $F=C^2/H$ for $\beta\ge0$, where $C=C_0+M/2$, $H=H_0-M$, and $M=\mathbb E[(-\beta-N)_+^3]/3$. An actual row gain is no larger than this extension. For every extra row-profile check we either keep the universal bound or consider lengths $l_i>0.09$. In the latter case $p_i>0.09/(1+0.071)$, so the coefficient of the equal-four moment is below $5/3$ and $M<1/3\le H_0$. Thus the extension is smooth with positive denominator. Beyond the clipping endpoint the gain is affine and gives no excess. An interior maximum has
$$
\Phi=C'H-CH'/2=0,\qquad C'=(1-J_2)/2,\qquad H'/2=\beta+1/2+J_2/2 ,
$$
where $J_2=\mathbb E[(-\beta-N)_+^2]$ and the primes denote intercept derivatives. The verifier uses the full actual off-coefficient intervals to enclose $\Phi$. It discards an interval for which $\Phi$ excludes zero only when its entire intercept range is strictly interior. Intervals containing either endpoint are kept. It accepts each proposed row cap by an outward interval check, and excludes the efficiency box only when their sum falls below the required gain.

This next stratum is exhausted in 7,131 boxes. Of the excluded leaves, 2,015 are ruled out by geometry, 1,214 by the row budget, and 337 by the actual off-coefficient profiles. Hence $\rho<0.055$.

## 5. Exact elimination of a dependent efficiency

For the next stratum fix the first four efficiencies and write $x=p_5$, $v=v_5$. Put $P_0=\sum_{i<5}p_i$, $A_0=2I-\sum_{i<5}p_i v_i v_i^\top$, and $b_0=\sum_{i<5}p_i v_i$. Define
$$
D_0=b_0^\top A_0^{-1}b_0,\qquad
s=v^\top A_0^{-1}b_0,\qquad t=v^\top A_0^{-1}v,\qquad
\kappa=2-P_0-D_0 .
$$
At a feasible point $A_0$ is positive definite, since $A_0=A+xvv^\top$. The rank-one inverse formula for $A=A_0-xvv^\top$ and the equation $D+P_0+x=2$ give
$$
D(x)+P_0+x-2=-\kappa+\frac{x(1+s)^2}{1-xt},\qquad
x=\frac{\kappa}{(1+s)^2+\kappa t}.
$$

The verifier obtains upper and lower bounds on $x$ from the all-lower and all-upper corners of the other four efficiencies. To justify each direction, write $F(p)=D(p)+\sum_i p_i-2$ with $D(p)=b^\top A^{-1}b$ on the positive definite domain. Its coordinate derivatives are $(1+v_i^\top u)^2\ge0$. With $x$ kept at a feasible value, replacing the other efficiencies by their lower endpoints preserves positive definiteness and gives $F\le0$. Substitution in the displayed rational equation gives an upper bound on $x$. At the upper endpoints, $F\ge0$ whenever the matrix stays positive definite. If the updated matrix loses positive definiteness but $A_0$ at that corner is positive definite, then $xt\ge1$, which already makes $x$ at least the displayed root for $\kappa\ge0$. For $\kappa<0$ a lower bound of zero suffices. The verifier skips a corner when its inverse or denominator is not justified.

Intersecting with the two endpoint enclosures leaves only the first four efficiencies to subdivide. With the same actual off-coefficient tests, 11,379 boxes exhaust the stratum $0.050\le\rho\le0.055$. At the leaves, 2,497 are excluded by geometry, 1,799 by the row budget and 1,394 by the actual off-coefficient profiles. This proves $\rho<0.050$ for any remaining competitive pentagon.

## 6. Replay

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_pentagon_outer_localization.cjs
~~~

The replay checks 20,611 profile cells, 735 circular budget boxes and the three full anisotropy strata. It imports the existing row envelope and the interval moment helpers from the separate dense-pentagon verifier. Its inner exclusion and default replay remain unchanged.
