# O5 — existence of the limiting selection law for quadratic activation

> The later audit extends the quadratic conclusion to [all-subset support at every fixed positive decay](QUADRATIC-SUPPORT.md) and gives [an exact nonabelian law at one explicit finite cutoff](FINITE-CUTOFF-LAW.md). The [separate ReLU proof](RELU-ZERO-ENDPOINTS.md) treats normalized logits at all zero endpoints, and [the all-tuple support bounds](RELU-NONDETERMINISM.md) rule out deterministic ReLU selection for nontrivial groups at small thresholds. The proof below records the earlier quadratic discovery and its scope.

Source: [MAIS-O5, Problem 5.1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O5.md), canonical definitions in [MAIS-A5, Section 4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A5/MAIS-A5.tex). AI-assisted candidate theorem, 2026-12-10. The original problem includes both quadratic and ReLU activation, fixed lambda,tau>0 and the generic threshold convention. We solve part (a) in the quadratic case, not its entire ReLU case or part (c).

## 1. Convergence of the parameters

Write F(theta) for the full logit tensor and ell for the mean full-table cross-entropy as a function of that tensor. For quadratic activation F is a degree-three homogeneous polynomial map, and E(theta)=ell(F(theta))+lambda||theta||^2 is real analytic and coercive. Classical Lojasiewicz gradient-flow convergence implies that every trajectory converges to a critical point theta_*: the trajectory stays in a compact sublevel set; the gradient inequality and the energy identity give finite length. If theta_*!=0, its centered logits cannot vanish. Otherwise ell(F(s theta_*)) is identically log|G| for positive s, so the radial derivative of E at theta_* is 2lambda||theta_*||^2>0, contradicting criticality. The normalized spectral correlations therefore converge whenever theta_*!=0.

## 2. The singular observable at the zero parameter limit

This is the part not supplied merely by gradient convergence. Suppose theta(t)->0. Let R(theta)=grad(ell o F)(theta), analytic near zero with Taylor order at least two. If the initial vector is zero the trajectory is constant. Otherwise uniqueness of the smooth flow precludes hitting zero at any finite time.

Set r(t)=||theta(t)||. For sufficiently large t, the ODE gives r'=-2lambda r+O(r^2), hence r decays at least at exponential rate lambda, so its integral is finite. Since (log r+2lambda t)'=O(r), the scaled norm r(t)e^(2lambda t) tends to a positive finite limit. Let s=e^(-2lambda t) and z(s)=theta(t)/s. It is bounded, and its t-derivative is -R(theta(t))/s=O(s). Thus z tends to z_0 as s decreases to zero. The differential equation becomes
$$dz/ds=R(sz)/(2lambda s^2).$$
The right side extends as a real analytic function of (s,z) across s=0 because the Taylor series of R starts in degree two. The continuous limiting z(s) satisfies the integral equation starting at (0,z_0). Analytic ODE existence and uniqueness give an analytic extension of z to a neighborhood of 0.

The centered logit tensor equals s^3 times the centered polynomial tensor F(z(s)). If the latter is identically zero near s=0, all correlations are zero by the agenda convention. Otherwise it has a first nonzero Taylor coefficient s^j V, V!=0. Dividing by its norm cancels this power, and the normalized tensor converges to V/||V||. Every b_[rho] consequently has a limit even at the zero parameter endpoint.

## 3. From trajectories to laws

For Gaussian initialization each limiting spectral weight is a measurable random variable B_[rho] in [0,1]. Each probability distribution has at most countably many atoms. Exclude the finite union of those countable sets of thresholds. For every remaining epsilon in (0,1), with probability one no B_[rho] equals epsilon, so K_epsilon is eventually constant along each trajectory. Bounded convergence of the indicators of its finitely many possible values proves existence of mu_infty. This is stronger in threshold range than the requested almost-every sufficiently small epsilon.

## 4. A concrete non-point-mass regime in the quadratic case (partial answer to part b)

For any finite group G of order g having a nontrivial real sign character chi:G->{-1,+1}, any width m>=1, any Gaussian scale tau>0, choose lambda=1/(12g). Set one neuron's u=v=w=(1/2)chi, all other neurons zero. With t=1/2, the objective relative to log g is
$$\tfrac12\log\cosh(4t^3)-2t^3+3g\lambda t^2\le -1/8.$$
The formula holds because half of pairs have equal signs, and on those pairs chi(ab)=1. The bound uses log cosh x<=x^2/2. Continuity gives a positive Gaussian mass open ball with E<log g-1/16; monotone energy and bounded parameters keep the centered correct-label correlation uniformly positive there. The irreducible-character expansion of g 1_{c=ab} and bounded logits imply that at least one spectral weight stays above a uniform positive threshold. Thus the limiting law has positive mass on nonempty key sets for sufficiently small epsilon.

For the empty-set event in this smooth ensemble, choose a reference parameter direction e with only one active neuron, constant u, v=0, and nonconstant centered w. Its centered logit tensor is nonzero and depends only on c, hence is orthogonal to all nontrivial target characters. For small initial parameters theta(0)=r e+O(r eta), the estimate r'(t)=-2lambda r+O(r^2) shows convergence to zero and z_0=theta(0)+O(||theta(0)||^2) uniformly as r->0. For example choose the initial ball small enough that the norm is decreasing at rate at least lambda; integrating the logarithmic norm estimate bounds ||z(t)|| by a constant multiple of ||theta(0)|| and integrating z' gives the uniform quadratic error. Consequently the normalized limiting direction z_0/r can be made arbitrarily close to e on a nonempty open initial ball. Continuity of normalized correlations at its nonzero centered logit tensor shows that all limiting spectral weights are strictly below any given epsilon>0 for a sufficiently small such ball. Gaussian full support gives positive mass to that event. Combined with Section 3, mu_infty is not a point mass for almost every sufficiently small epsilon in this explicit parameter regime.

This does not classify arbitrary parameter tuples or compute all probabilities as required by part (c).

## 5. Scope for ReLU

The coercive ReLU objective is locally Lipschitz and definable (polynomial, max, exp and log). The Whitney-stratifiable chain rule and nonsmooth Kurdyka-Lojasiewicz inequality give finite length and convergence of every complete Clarke gradient flow, as explained in [O57](../MAIS-O57/PROOF.md). This proves spectral-weight convergence at every nonzero parameter limit, but does not settle the normalized spectral weights at zero limits: ReLU is not analytic there, so Section 2 cannot simply be reused. No complete ReLU selection-law existence claim.

Classical analytic convergence and ODE results, plus the explicitly stated new application to the vanishing-logit observable. Literature priority and external audit are still required.
