# A5 — projective convergence at supercritical ReLU decay

> A subsequent [critical-decay result](../MAIS-O57/CRITICAL-SIGN-SELECTION.md) supplies the missing O57 case on S5. General projective convergence at equality and normalized ReLU logits at singular limiting directions remain open.

AI-assisted candidate theorem, 2026-12-10. Uses the sharp threshold Lambda(G) in [O52/EXACT-DECAY-THRESHOLD.md](../MAIS-O52/EXACT-DECAY-THRESHOLD.md), the canonical A5 ensemble and its literal normalized spectral observable. This result addresses the zero-parameter singularity in O5 for a nontrivial class of paths and strengthens O57. It does not settle all ReLU spectral limits or O52's large-p relative spectral count.

## 1. Angular dynamics for any finite width

For any nontrivial finite group G, finite width and lambda>Lambda(G), every complete Clarke trajectory with nonzero initialization has a limiting normalized parameter direction:
$$x(t)=\theta(t)/\|\theta(t)\|\longrightarrow x_\infty,\qquad 0\in\partial_{\mathbb S}(-C)(x_\infty).$$
Here C is the centered correct-label correlation and the subdifferential is taken on the Euclidean unit sphere. The direction limit is a critical point of the correlation, not necessarily its global maximizer.

Proof. Put d=lambda-Lambda>0 and r=||theta||. The radial estimate of the sharp-threshold note gives r(t)<=r(0)e^{-2dt}. The objective is
$$E(\theta)=\log g+\lambda r^2-C(\theta)+H(\theta),$$
where H=log-sum-exp remainder after subtracting the affine term in the centered logits. F_c is continuous, piecewise polynomial and positively homogeneous of degree two. On each smooth chamber its Jacobian is O(r), and the smooth remainder has gradient in F_c of order O(||F_c||). Consequently the chamber derivatives of H are O(r^3), uniformly on the bounded ball containing the trajectory. Passing through limits of differentiability points and the convex hull defining Clarke subgradients yields
$$\dot\theta=-2\lambda\theta+\xi+e,\quad \xi\in\partial C(\theta),\quad \|e\|\le M r^3$$
almost everywhere. This inclusion uses only a common convex combination of limiting chamber derivatives; no arbitrary independent gate-slope choices are needed. The homogeneity of C gives partial C(r x)=r partial C(x), and compactness of the unit sphere bounds these subgradients. In particular ||theta'||<=K r on the bounded trajectory, so the norm cannot hit zero at finite time from a nonzero start (apply the lower Gronwall estimate before a possible first hit).

Differentiating x and projecting onto its tangent space gives
$$\dot x=-\zeta+\eta,\qquad \zeta\in\partial f(x),\quad \|\eta\|\le M r^2,$$
where f(y)=-C(y/||y||) for y!=0. To justify membership, for any limiting chamber gradient of C at x, normalize its differentiability points; homogeneity and ordinary differentiation project that gradient to a limiting gradient of f. Taking convex hulls proves that the projected negative Clarke subgradient is in partial f(x). Thus f is a locally Lipschitz semialgebraic function on the annulus around the sphere. The stratifiable chain rule gives (f o x)'=<zeta,x'> a.e.

## 2. Convergence by an augmented semialgebraic energy

Let z=e^{-2dt}, K_0=M r(0)^2 and A=(K_0^2+1)/(8d). Then ||eta||<=K_0 z^2, z'=-2dz, and the semialgebraic energy on the product of an annulus and the real line,
$$\Phi(x,z)=f(x)+Az^2,$$
satisfies
$$
\frac{d}{dt}\Phi
=-\|\dot x\|^2+\langle\eta,\dot x\rangle-4dAz^2
\le-\tfrac12\|\dot x\|^2-\tfrac12z^2.
$$
Here z<=1 and Young's inequality were used. In particular Phi decreases to a finite limit and its derivative is bounded above by -a||(x',z')||^2 for some a>0. The vector (zeta,2Az) belongs to partial Phi(x,z) (separable smooth addition) and
$$
\operatorname{dist}(0,\partial\Phi(x,z))
\le\|\dot x\|+K_0z^2+2Az
\le b\|(\dot x,\dot z)\|
$$
for a fixed finite b because z'=-2dz. The compact cluster set lies on one energy level. Uniformize the Clarke Kurdyka-Lojasiewicz inequality there (the function is semialgebraic; see the references below). For the positive energy gap and the desingularizer phi this yields
$$-\frac d{dt}\phi(\Phi-\Phi_\infty)\ge (a/b)\|(\dot x,\dot z)\|.$$
Thus (x,z) has finite tail length and converges. A sequence of times with speed tending to zero exists by the squared-speed integral; since eta tends to zero, closedness of the Clarke graph gives 0 in partial f(x_infty). This proves the theorem for every selection, including trajectories moving on kink faces.

If F_c(x_infty)!=0, homogeneous scaling cancels the vanishing parameter norm in the relative spectral weights, and every weight converges. If F_c(x_infty)=0, the theorem alone does not give the limiting normalized logits; that case and lambda=Lambda remain open.

## 3. Positive correlation survives on an open small-initialization basin

The same chain rule implies
$$\frac d{dt}C(x(t))=\|\dot x\|^2-\langle\eta,\dot x\rangle\ge-\|\eta\|^2/4.$$
Integration and r(t)<=r0 e^{-2dt} give C(x(t))>=C(x0)-M^2 r0^4/(32d). For fixed G,width,lambda take a small open cone of unit directions with C(x0)>Lambda/2, available because the maximum is attained and positive. Choose a sufficiently small radius (a uniform M can be fixed on the unit ball). On this open initial set all trajectories satisfy C(x_infty)>=Lambda/4, hence F_c(x_infty)!=0 and all relative spectral weights converge. Gaussian full support gives strictly positive mass for every tau>0.

The character decomposition of the group delta function and the unit-sphere bound ||F_c(x)||_{L2}<=1/sqrt(2) show that on this event at least one limiting spectral weight is >=sqrt(2)Lambda/(4 sum_{rho nontrivial} d_rho)>0. For almost every sufficiently small positive threshold, avoiding the finitely many distributions' countably many atoms on this event, the key set eventually stabilizes to a nonempty set. At least one nonempty set has positive liminf probability. The all-inactive open chamber still supplies the empty-set event of positive probability for every lambda. Therefore the literal two-set conclusion of O57 holds also for **every lambda>Lambda(G)**. Together with the earlier subcritical theorem, this covers both open intervals on either side of the exact decay threshold, in particular for S5 width 128 and all lambda>0 except lambda=1/(480 sqrt(2)).

This is a result about the printed *relative* spectral observable even in a regime where every predictor converges to uniform probabilities. It is not evidence of two successfully learned circuits. It does not prove full law convergence for all initializations when F_c(x_infty)=0, and hence does not claim completion of O5(a) for ReLU.

References for stratifiable chain rule and KL, checked during this stage:
- Bolte, Daniilidis, Lewis and Shiota, Clarke Subgradients of Stratifiable Functions, SIAM J. Optim. 18 (2007), 556–572, https://doi.org/10.1137/060670080.
- Davis, Drusvyatskiy, Kakade and Lee, Stochastic Subgradient Method Converges on Tame Functions, Foundations of Computational Mathematics 20 (2020), 119–154, https://arxiv.org/abs/1804.07795.
The application and perturbation argument above are candidate classical proofs, not an independent audit or Lean formalization.
