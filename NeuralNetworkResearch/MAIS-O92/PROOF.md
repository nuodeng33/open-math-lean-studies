# O92 — active, finite, mixed, non-learning endpoints

> The [softplus audit](SOFTPLUS-SADDLES.md) shows that the finite uniform mixed endpoints of this ReLU construction cannot attract positive Gaussian mass for softplus. Almost-sure alignment for softplus remains open.

Source: [MAIS-O92](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O92.md), successor of O60. AI-assisted candidate partial theorem, 2026-12-10. We use the single-ReLU, zero-decay, mean full-table cross-entropy of O60/O92, odd prime p>=5. This phenomenon belongs to the original broad definition of "memorizes" (nonpure normalized limit), but its function does not memorize even one entry. It is not a fourth disjoint category under the literal problem.

## Theorem

For every fixed Gaussian scale tau>0, there is C_tau in (0,1) independent of p such that, conditional on initial activity, a set of initializations of probability at least C_tau^p has the following properties: all gates stay strictly positive forever; parameters converge to a finite nonzero limit; the normalized limit is mixed in at least two Fourier classes; the final predictor is uniform, with loss log p.

## Proof

Let u,v,w be the three length-p vectors. Let z=w-mean(w)1 and r=max(z)-min(z). Use an open box of initializations: for every a,
$$|u_a-[3/2+(\cos(2\pi a/p)+\cos(4\pi a/p))/8]|<1/32,$$
for every b, 1<v_b<2, and for every c, |w_c|<1/32. Then u,v start in (1,2), r(0)<1/16. On the open full-activity chamber h_ab=u_a+v_b>0, correct labels are uniform in each input index and the centered correct-label term sums to zero. In particular the mean of w is conserved and
$$\dot z_c=-p^{-2}\sum_{a,b} h_{ab}[\pi_c(h_{ab}z)-1/p],$$
where pi denotes softmax. Also
$$\dot u_a=-p^{-2}\sum_b z\cdot\pi(h_{ab}z),\quad
\dot v_b=-p^{-2}\sum_a z\cdot\pi(h_{ab}z).$$
For centered z, z dot pi(h z)=int_0^h Var_{pi(s z)}(z) ds, lying between 0 and h r^2/4 by the range-variance inequality. Thus u,v are nonincreasing.

Bootstrap on u,v>=1/2, where 1<=h<=4. At any maximizing index c and minimizing index d of z, the softmax difference is at least h r exp(-h r)/p (mean value bound on exponentials). The same expression holds with tied extrema; the range is absolutely continuous and its derivative almost everywhere satisfies
$$\dot r\le-r/(3p)$$
because r is nonincreasing, h>=1, hr<1/4 and exp(-1)>1/3. Therefore r(t)<=r(0) exp(-t/(3p)). Also each input coordinate moves by at most
$$\int_0^\infty r(t)^2/p\,dt\le (3/2)r(0)^2<3/512.$$
This is less than the initial margin to 1/2; no exit occurs. Hence the trajectory is a unique smooth solution for all time. The input coordinates converge (bounded monotone); centered w tends to zero; the conserved mean yields finite convergence of w. The limit is nonzero because every input coordinate is at least 1/2.

The reference u pattern has orthogonal nontrivial Fourier projections in classes 1 and 2 of norm sqrt(p)/(8 sqrt(2)) each, using p>=5. At the limit u differs from the reference by coordinatewise at most 1/32+3/512, strictly less than 1/(8 sqrt(2)). Orthogonal projection is norm-nonincreasing, so both projections stay nonzero. Centering and common normalization cannot change this fact. Thus the normalized limit is not pure in any single frequency. Since z tends to zero and h stays bounded, centered logits vanish and the model predicts the uniform distribution, not a memorized table entry.

## Explicit probability bound

For a N(0,tau^2) variable Z, let alpha_tau be the infimum over a in [5/4,7/4] of P(|Z-a|<1/32), beta_tau=P(1<Z<2), gamma_tau=P(|Z|<1/32). These are strictly positive; alpha is positive by continuity and compactness. By independent coordinates the displayed box has probability at least (alpha_tau beta_tau gamma_tau)^p. It is contained in the initial-activity event, so conditioning can only increase its mass. This is the claimed exponential lower bound C_tau^p. It does not determine the overall outcome probabilities or establish whether alignment has positive probability.

The proof also makes clear why calling every finite mixed endpoint "memorization" conflates distinct dynamical behavior. The positive-basin result and its probability bound are classical, with no external validation or Lean claim yet.
