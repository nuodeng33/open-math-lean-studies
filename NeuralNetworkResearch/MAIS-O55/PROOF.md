# O55 — active mixed neurons in a contracting chamber

> For the quadratic case of part (b), the [subsequent general support theorem](../MAIS-O5/QUADRATIC-SUPPORT.md) gives existence at generic thresholds, strictly positive mass for all four subsets, and both inclusion probabilities strictly between zero and one.

Source: [MAIS-O55, Problem 5.5](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O55.md). AI-assisted candidate counterexample, 2026-12-10. The setting is the ReLU case, full-table mean cross-entropy on S_3, lambda||theta||^2 with lambda>0, finite width m>=100, i.i.d. Gaussian initialization of any scale tau>0. The proof works at any positive finite width.

## Part (a): refutation under the printed active/pure definitions

Let D be the open chamber where every preactivation u_j(a)+v_j(b)>0. On D the logits are the polynomial map
$$F(a,b,c)=\sum_j(u_j(a)+v_j(b))w_j(c)=A(a,c)+B(b,c).$$
The centered correct-label correlation is identically zero for this map: for each fixed a, b->ab is a bijection and likewise for fixed b. Thus the linear functional d ell(0) applied to F(theta) vanishes identically, even for the polynomial extension of F outside D. Convexity of cross-entropy ell as a function of logits implies ell(F)>=ell(0)=log 6. For the gradient on D,
$$\nabla(\ell\circ F)=J_F^T[\nabla\ell(F)-\nabla\ell(0)],$$
since J_F^T grad ell(0)=0. Bilinearity of F and bounded Hessian of log-sum-exp give a finite constant C_m with ||grad CE||<=C_m||theta||^3. In addition, radial convexity and degree-two homogeneity imply theta dot grad CE>=0. Hence, until exit from D, ||theta(t)||<=e^{-2lambda t}||theta(0)||.

Define z(t)=e^{2lambda t}theta(t). Then on D,
$$\|\dot z(t)\|\le C_m e^{-4\lambda t}\|\theta(0)\|^3,\quad
\|z(t)-z(0)\|\le C_m\|\theta(0)\|^3/(4\lambda).$$
Choose a reference unit direction e in D such that the centered triple for at least one neuron has positive norm in each of the sign and standard isotypic subspaces. Choose the reference centered logits nonzero as well (for example nonconstant centered w and positive gate values). The chamber and both nonzero projection conditions are open. Choose an open ball of radius eta r around r e so that its double-radius neighborhood remains inside D and those projection conditions, by scale invariance. For all sufficiently small r, the displayed drift bound is smaller than eta r for every initialization in this ball. A first-exit argument keeps z inside the double-radius ball for all finite times. It follows that the actual trajectory stays strictly active in D, is smooth and unique, and z converges by integrability of its derivative. The limiting centered triple of the selected neuron has nonzero projections on both nontrivial blocks. Thus for some fixed delta>0 it is not (delta,rho)-pure for either class for all sufficiently late times; scale cancellation means the same is true of theta(t). None of its gates ever becomes negative. The ball has positive Gaussian probability for any tau>0, contradicting the asserted almost-sure eventual purity or strict inactivity.

This is a collapse mechanism: theta tends to zero in norm, not a successful learning trajectory. The printed definition exempts only eventually strictly negative preactivations, not a strictly active shrinking neuron. If the problem is amended to exempt all functionally vanishing neurons, this counterexample does not refute that amended assertion.

## Part (b): nontrivial empty-key-set event in the ReLU case

On the same open basin, centered logits lie in the additive subspace A(a,c)+B(b,c). For any nontrivial irreducible character chi, they are orthogonal under the full-table inner product to chi(ab c^{-1}), since the sum of a nontrivial character over the group is zero. Initial centered logits can be chosen nonzero. They cannot become zero at a finite time: at such a parameter point the centered logits are zero, the task gradient vanishes by the polynomial identity above, and the ray of uniform exponential shrinkage is a solution through the point; local smooth uniqueness in D would imply centered logits were zero initially. Therefore the relative spectral correlations vanish identically with a nonzero denominator at every finite time. The key set is empty for all positive thresholds. This event of fixed positive probability rules out an almost-sure standard representation selection at every late time and, if the stated limiting law exists, gives it positive mass at the empty set.

The existence and full distribution of that law and the quadratic activation case are not established. This proof has not yet been independently audited or formalized in Lean.
