# O52 — width-independent collapse at fixed weight decay

Source: [MAIS-O52](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O52.md). AI-assisted candidate proof, 2026-12-10. We use exactly the mean full-table cross-entropy plus lambda||theta||^2 in the question and ordinary Euclidean parameter norms.

## Theorem

For every modulus p>=2 and width m, if lambda>c_p=1/(2 sqrt(2) p), the zero parameter vector is the unique global minimizer and every complete Clarke gradient-flow solution satisfies
$$\|\theta(t)\|\le e^{-2(\lambda-c_p)t}\|\theta(0)\|.$$

For each neuron write u,v,w in R^p, w_c=w-mean(w)1. Its contribution to the centered correct-label correlation is
$$C_j=p^{-2}\sum_{a,b}\operatorname{ReLU}(u_a+v_b) (w_c)_{a+b}.$$
The term ReLU(u_a) sums to zero for each a because b maps bijectively to a+b. Subtract it, use the Lipschitz property, and apply Cauchy-Schwarz to the b sum. This gives |C_j|<=||v||||w_c||/p. Interchange a,b for the bound using u. Since min(||u||,||v||)<=sqrt((||u||^2+||v||^2)/2), the arithmetic-geometric mean bound gives
$$|C_j|\le c_p(\|u\|^2+\|v\|^2+\|w\|^2).$$
Summation bounds the full centered correct-label correlation C by c_p||theta||^2. Log-sum-exp Jensen implies CE(theta)>=log p-C, hence CE+lambda||theta||^2>=log p+(lambda-c_p)||theta||^2. The unique minimizer claim follows.

For the flow, denote by F the full logits and by ell the mean cross-entropy as a function of F. The network is positively homogeneous of degree two under common parameter scaling. At differentiability points the radial derivative satisfies theta dot grad CE(theta)=2 grad ell(F) dot F, and convexity gives grad ell(F) dot F >= ell(F)-ell(0) >= -c_p||theta||^2. The radial identity extends to every Clarke subgradient by the defining limits and convex hull, since the right-hand side is continuous. Therefore any measurable gradient-flow selection obeys d||theta||^2/dt <= -4(lambda-c_p)||theta||^2 almost everywhere. Gronwall proves the result.

For the O52 scaling lambda=lambda_0>0 fixed as p grows, this eventually applies irrespective of Gaussian initialization scale or width. This settles global contraction of the original trained parameter dynamics but **not** the original relative frequency-count question: all logits vanish, and normalized Fourier proportions can nevertheless have a nontrivial limit. That residual observable remains a separate research task. No assumption that vanishing magnitude implies zero relative spectral count is permitted.

Classical proof, not yet formalized or externally reviewed.
