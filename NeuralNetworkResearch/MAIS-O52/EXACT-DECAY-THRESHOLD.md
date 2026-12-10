# A5 — sharp width-independent ReLU weight-decay threshold

> The subsequent [extremizer and critical-rate proof](EXTREMIZERS.md) characterizes all equality cases, gives strictness for groups without an index-two subgroup, and proves a sharp critical power on sign-character groups.

AI-assisted candidate theorem, 2026-12-10. Strengthens O52 and connects O5/O55/O57. Same mean full-table cross-entropy and ordinary Euclidean penalty as [MAIS-A5](https://github.com/Math-for-AI-Safety/MAIS/tree/main/agendas/A5). Let G be a nontrivial finite group, g=|G|, width m>=1, lambda>0. All flow claims use the Clarke convention of A5.

## 1. Exact variational threshold, independent of width

Write F for the logits, F_c for their per-input centered version, C(theta)=g^(-2) sum_{a,b} F_c(a,b,ab), and E_lambda=CE+lambda||theta||^2. Define Lambda(G) as the maximum of C(theta)/||theta||^2 over nonzero **single-neuron** parameters. It is attained on the compact unit sphere by continuity. Since C is additive across neurons and the squared norm is additive, the identical maximum holds at every width (put a single maximizing neuron in an otherwise zero network).

Lambda>0: take u(e)=v(e)=1, all other coordinates -1, w=e_e-1/g. Then only gate (e,e) has positive value, giving C>0.

For one neuron with weights u,v,w, let w_c=w-mean(w)1 and
r_c=(g^(-2) sum_{ab=c} ReLU(u_a+v_b)) centered over c.
Then C=<w,r>. Optimizing the scale and direction of w gives
$$
\Lambda(G)=\frac12\max_{\|u\|^2+\|v\|^2>0}\frac{\|r\|}{\sqrt{\|u\|^2+\|v\|^2}}.
$$
This is an exact finite-dimensional variational characterization, not an asserted evaluation for every group.

For all theta, log-sum-exp Jensen gives CE>=log g-C, strictly if F_c is not zero. Therefore E_lambda>=log g+(lambda-Lambda)||theta||^2. At lambda>=Lambda zero is the unique global minimizer: at equality, nonzero F_c gives the strict Jensen inequality, and zero F_c gives positive penalty. If 0<lambda<Lambda choose a unit parameter vector with C>lambda. ReLU network homogeneity gives F(s theta)=s^2 F(theta) for s>=0. Taylor expansion at zero logits gives E_lambda(s theta)=log g+s^2(lambda-C(theta))+O(s^4)<log g for small positive s. Continuity and coercivity imply a nonzero global minimizer.

## 2. Global flow, including the critical boundary

At differentiability points degree-two homogeneity gives theta dot grad E_lambda=2[grad ell(F) dot F+lambda||theta||^2], where ell is cross-entropy on logits. This radial identity extends to every Clarke subgradient by continuity of its right side and the definition of the Clarke hull. Convexity gives grad ell(F) dot F>=ell(F)-ell(0)>=-C(theta).
Thus every complete Clarke trajectory satisfies
$$
\frac{d}{dt}\|\theta\|^2\le -4(\lambda-\Lambda)\|\theta\|^2.
$$
When lambda>Lambda, Gronwall yields the exact sufficient rate exp(-2(lambda-Lambda)t) for the norm. At lambda=Lambda the radial expression is strictly positive at each nonzero theta, by the same strict Jensen/zero-centered-logit dichotomy used above. It is continuous, so its positive minimum on a compact annulus excludes a positive limiting norm. Hence every complete trajectory converges to zero also at equality; no exponential rate at equality is asserted.

## 3. Improved universal upper bound and sharp sign-character case

The additive part of ReLU(s)=(s+|s|)/2 contributes zero to C by the group-table bijections. Subtract |u_a+mean(v)| within each fixed-a sum, whose pairing with w_c(ab) vanishes. The Lipschitz property of absolute value and Cauchy-Schwarz give
$$
|C_j|\le \frac{\|w_c\|\|v_c\|}{2g}
\quad\text{and}\quad
|C_j|\le \frac{\|w_c\|\|u_c\|}{2g}.
$$
Since min(||u_c||,||v_c||)<=sqrt((||u||^2+||v||^2)/2), AM-GM gives
$$
\Lambda(G)\le\frac1{4\sqrt2\,g}.
$$
This improves the earlier sufficient bound in PROOF.md by a factor of two.

If G has a nontrivial real sign character chi:G->{-1,+1}, take u=v=chi, w=sqrt(2)chi. Exactly one fourth of pairs have both signs positive; there the gate equals 2 and chi(ab)=1. All other gates are zero. Thus C=sqrt(2)/2 and the parameter norm squared is 4g, attaining the upper bound. In particular
$$
\boxed{\Lambda(S_3)=1/(24\sqrt2),\qquad\Lambda(S_5)=1/(480\sqrt2).}
$$

## 4. Explicit lower bound for odd cyclic groups

For odd p>=3, k=(p-1)/2, choose A={0,...,k-1} in C_p and u=v=2 1_A-1. The gate equals 2 1_A(a)1_A(b). Let n_c count ordered pairs in A^2 with sum c. There is no wraparound. The triangular counts have sum k^2 and sum of squares (2k^3+k)/3. Therefore
$$
\sum_c(n_c-k^2/p)^2
=(2k^3+k)/3-k^4/p
=\frac{(p^2-1)(p^2+3)}{48p}.
$$
Since r_c=2(n_c-k^2/p)/p^2 and ||u||^2+||v||^2=2p, Section 1 yields
$$
\boxed{\frac{\sqrt{(p^2-1)(p^2+3)}}{4\sqrt6\,p^3}
\le \Lambda(C_p)\le\frac1{4\sqrt2\,p}.}
$$
Thus Lambda(C_p) is of order 1/p. For O52 with fixed positive lambda_0 and growing odd primes, parameter collapse is inevitable, uniformly in width and initial scale. The relative spectral count N_delta is still open: collapse of logit magnitude alone cannot determine it.

## 5. A5 selection below the exact threshold

For any 0<lambda<Lambda(G), Section 1 supplies an open initial ball with E_lambda<log g-eta for some eta>0. It has positive Gaussian probability for every tau>0. The stratifiable chain rule, coercivity and nonsmooth Kurdyka-Lojasiewicz finite-length argument of [O57](../MAIS-O57/PROOF.md) apply to every selected trajectory. On this ball, energy monotonicity gives C>=eta and ||theta||^2<=log g/lambda. Every limit has nonzero centered logits, since the correlation remains positive. The character expansion of the correct-product indicator, as in O57, gives a uniform positive lower bound for at least one relative spectral weight: for instance eta sqrt(2) lambda/(log(g) sum_{rho nontrivial} d_rho). For almost every sufficiently small epsilon, bounded convergence on this event gives a nonempty key set with strictly positive liminf probability. The open all-inactive chamber always gives an empty key set with positive probability, for every tau and lambda>0. Thus the two-set conclusion of O57 holds throughout the entire subcritical decay interval, and the analogous O5 selection law, **if it exists**, cannot be a point mass there. This includes S_5 width 128 and every lambda in (0,1/(480 sqrt(2))). The proof does not give a full law at zero limits or two distinct successful nonempty mechanisms.

Dependency for Clarke stratification and KL: Bolte–Daniilidis–Lewis–Shiota, *Clarke Subgradients of Stratifiable Functions*, SIAM J. Optim. 18 (2007), 556–572, DOI https://doi.org/10.1137/060670080 ; Davis–Drusvyatskiy–Kakade–Lee, https://arxiv.org/abs/1804.07795. Explicit constants and cyclic count identities checked locally by verify_stage3.py. This is a classical candidate proof, not end-to-end Lean or external acceptance. 
