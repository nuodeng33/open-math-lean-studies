# O92 — an explicit scale-dependent positive lower bound for finite-time death

AI-assisted candidate partial result, 2026-12-10. This quantifies a one-active-gate death mechanism already established in the O60 resolution; it does not claim priority for the mechanism. Source [MAIS-O92](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O92.md), [O60 resolution](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/O60/MAIS-O60-resolution.md). Same single ReLU, zero-decay, full-table mean loss and Clarke conventions.

For every p>=2 and Gaussian scale tau>0, let A_tau,B_tau,D_tau,E_tau be the probabilities that a N(0,tau^2) variable lies in (1/4,1/2), (-2,-1), (-3,-2), (0,1/4), respectively. Then under every Clarke selection,
$$
\Pr(\text{death by time }p^2\mid\text{initial activity})
\ge A_\tau^2 B_\tau^{2(p-1)}D_\tau E_\tau^{p-1}.
$$
This gives a completely explicit exponential-in-p lower bound depending on the initialization scale; it is not a sharp asymptotic probability.

Proof. Restrict the Gaussian initialization to the independent coordinate box u_0,v_0 in (1/4,1/2); all other u,v in (-2,-1); w_0 in (-3,-2); all other w_j in (0,1/4). Then only gate (0,0) is active, with s=u_0+v_0 in (1/2,1), and gaps g_j=w_j-w_0>2 for j!=0. Write pi=softmax(s w) while s>0 and only this gate is active. Direct differentiation gives
$$
\dot w_0=s(1-\pi_0)/p^2,\quad
\dot w_j=-s\pi_j/p^2,\quad
\dot s=-2\sum_{j\ne0}\pi_jg_j/p^2 .
$$
All other input coordinates are constant. Until a gap falls to 1 or s hits zero, u_0,v_0 decrease, so all other gates stay strictly inactive. Since gaps are positive, pi_0<=1/p and s'<=-2(1-1/p)/p^2<=-1/p^2. Also g_j'=-s(pi_j+1-pi_0)/p^2>=-2s/p^2. The decrease of any gap is at most 2 int s/p^2 dt <=s(0)^2<1, using the bound on s' and integrating s from s(0) to zero. The initial gaps >2 therefore cannot reach 1 first. The gate reaches s=0 by time p^2 s(0)<p^2, and all other gates remain negative with strict margins.

At the hit, the local single-gate Clarke differential inclusion is the convex hull of the inactive zero gradient and the active limiting gradient. On s>0 near the hit, s' is negative; on s<0 it vanishes. For any absolutely continuous continuation from s=0, the derivatives of its positive and negative parts are respectively nonpositive and zero almost everywhere when those parts are positive (and zero almost everywhere on their zero sets). Thus neither can become positive. Hence s stays zero. The w gradients then vanish, and the two input gradient components are equal with sum s'=0, hence vanish too. The entire state is frozen, under every selection. This argument is local around the hit and perpetuates since the state is constant. The death state uses zero activation at the kink, consistent with O60's resolution.

The initial box has the product probability in the displayed formula, is contained in initial activity, and conditionalization can only increase its mass. The analytic proof and exact probabilities are separate from the positive-probability mixed active endpoint construction in PROOF.md. O92's alignment probability for p>=5, exact outcome law, and softplus question remain open.
