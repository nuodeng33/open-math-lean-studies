# O8: almost-sure finite decision at zero diversity and mixed-label obstructions

Independent AI-assisted candidate results, 2026-12-11, based on e92ca3a8e63e2e77baac6e0511bc54d8a1084f60. Original [MAIS-O8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md), [A8, Problem 5.1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex#L268). This note uses the absolute encoding, the exact conditioned training distribution, independent Gaussian initialization, full-batch DISCRETE gradient descent with the fixed positive step eta and ReLU'(0)=0. It does not assume loss descent, interpolation, bounded initialization, gradient-flow approximation, or convergence of the representing measures.

Prior contributions: David Holmes's AI-assisted [O82 submission, issue 26](https://github.com/Math-for-AI-Safety/MAIS/issues/26) and [O83 submission, issue 25](https://github.com/Math-for-AI-Safety/MAIS/issues/25) already prove zero-diversity monotonicity and bounds, including the all-positive-coordinate recruitment witness. The monotonicity lemma below is recalled with credit, NOT claimed as new. The new zero-diversity results are eventual divergence from any positive live neuron, an almost-sure dichotomy, a terminating certified computation of the selection probability for every finite width and positive step, an exact one-update formula for a whole step-size region, and a closed large-step limit. Positive diversity gets explicit unconditional probability bounds, finite-time regularity, and a null-basin theorem for finite convergent eventual-mask trajectories. The positive-diversity long-time selection map remains open in this note. No Lean or external human verification is claimed.

## 1. Actual update and initialization regularity

Let L>=4 be an integer, m>=1, sigma>0, eta>0. Write p*=ceil(L/2), x*=(1,p*,0). The training support is x_i=(1,p_i,c_i), p_i!=c_i, with labels y_i=sign(c_i-p_i). For epsilon=0 use c_i=L, p_i=0,...,L-1; for epsilon>0 use all c_i=1,...,L and p_i=0,...,L except the diagonal. The conditional weights are omega_i=mu_epsilon(c_i)/L, where mu_epsilon=(1-epsilon)delta_L+epsilon Unif{1,...,L}. Thus the weights sum to one. At zero diversity all labels are +1 and omega_i=1/L.

For a neuron write a_j for the output coefficient and u_j in R^3 for the hidden coefficient. Put z_ji=<u_j,x_i>, f_i=sum_j a_j (z_ji)_+, and

  beta_i = omega_i/(1+exp(y_i f_i)).
  a'_j = a_j+eta sum_i beta_i y_i (z_ji)_+,
  u'_j = u_j+eta a_j sum_i beta_i y_i 1_{z_ji>0} x_i.       (1)

The primed quantities are computed simultaneously from the old state. The probe logit is f_*=sum_j a_j (<u_j,x*>)_+.

**Lemma 1 (absolute continuity at every finite time).** For every epsilon in [0,1] and every positive eta,sigma, the law of the full parameter vector at each finite iteration is absolutely continuous with respect to Lebesgue measure. Consequently, almost surely, no finite-time hidden preactivation on any fixed nonzero input is exactly zero, no output coefficient is exactly zero, and the probe logit is nonzero whenever at least one probe gate is positive. This last statement is not a claim that the probe logit has no atom at zero: there is an open region where all probe gates are negative.

Proof. On an open training-gate chamber specified by a mask M, replace every gate by the indicated linear or zero function everywhere in parameter space, yielding a polynomial logit map f^M and an analytic logistic loss E_M. The analytic extension of the chamber update is F_M=Id-eta grad E_M. Its Jacobian determinant is not identically zero on R^(4m). Indeed let v=(0,-1,1), choose all a_j=t and all u_j=t v, and let t tend to +infinity. In this analytic extension the signed logit at example i is t^2 |c_i-p_i| times the number of selected mask entries. If the number is positive, the signed logit is at least t^2, so the first and second derivatives of the logistic loss in the logit decay exponentially, while the derivatives of the polynomial logits grow at most polynomially. If the number is zero the extended logit is identically zero and has zero parameter derivatives. Hence Hess E_M tends to zero and DF_M tends to Id along this ray. This argument intentionally evaluates the analytic extension even outside its physical chamber.

A nonzero analytic function on connected Euclidean space has a null zero set (e.g. locally stratify zeros by a first nonvanishing derivative, then use the implicit-function theorem and countable covers). Thus the set where the chamber Jacobian determinant vanishes is null. Away from this set the inverse-function theorem gives local C^1 diffeomorphisms, and preimages of null sets are null by countably many such neighborhoods. The finitely many gate hyperplanes are null. Each update therefore sends absolutely continuous laws to absolutely continuous laws. The Gaussian initial law is absolutely continuous, proving induction. Hyperplanes give the gate and coefficient claims; on a chamber with a nonempty probe mask the probe logit is a nonzero polynomial (it contains at least one distinct bilinear term), whose zero set is null. Take countably many times. This proves the lemma for every eta, even when some special parameter values make a derivative singular at a fixed point.

**Corollary (finite-time continuity).** At every fixed finite k, q_epsilon(k;m,sigma,L,eta) is continuous jointly in epsilon in [0,1], sigma>0 and eta>0, with m,L fixed. Couple all initializations as sigma times the same standard Gaussian. Include all potential training gates even at epsilon=0, assigning their zero weights there. By Lemma 1 at the reference parameter tuple none of these finitely many gates hits zero up to k, almost surely. The finitely iterated updates then depend continuously on parameters on the locally fixed masks. If the reference probe logit is nonzero its sign is preserved; if it is zero almost surely it belongs to the open all-probe-inactive chamber, so the zero persists locally. Dominated convergence proves the claim. In particular rare positive diversity cannot change the zero-diversity probability discontinuously at any fixed horizon. This does not justify exchanging k->infinity and epsilon->0.

## 2. A local null-basin lemma for smooth discrete maps

**Lemma 2.** Suppose F is C^1 near a fixed point p, DF(p) is real symmetric and its largest absolute eigenvalue lambda_u exceeds one. There exists an open ball B about p such that the set of points whose every forward F-iterate remains in B has Lebesgue measure zero.

Proof. Let U be the span of all eigenvectors with absolute eigenvalue lambda_u and V its orthogonal complement. Put lambda_s=||DF(p)|_V||<lambda_u (if V is zero use lambda_s=0). Choose delta>0 small enough that

  lambda_u-sqrt(2)delta>1,
  lambda_s+sqrt(2)delta<lambda_u-sqrt(2)delta.

In a small convex ball B, ||DF(x)-DF(p)||<=delta. For two distinct points whose difference decomposes as d_U+d_V with ||d_V||<=||d_U||, the mean-value integral and the orthogonal splitting imply

  ||(F(x)-F(y))_U|| >= (lambda_u-sqrt(2)delta)||d_U||,
  ||(F(x)-F(y))_V|| <= (lambda_s+sqrt(2)delta)||d_U||.

Thus the difference cone is invariant and its U-component grows by a factor strictly exceeding one as long as both iterates stay in B. Two forever-trapped points cannot have a nonzero difference in that cone because B is bounded. In particular each affine fiber parallel to U contains at most one trapped point. Fubini gives measure zero; the trapped set is Borel, being a countable intersection of preimages of B. This proof requires no local invertibility or stable-manifold theorem.

For a family of fixed points satisfying the lemma, choose countably many such balls covering the family (Euclidean space is second countable). Every orbit converging to one of these fixed points eventually stays in one chosen ball. When a random finite-time state has an absolutely continuous law and its subsequent evolution is this fixed smooth map, the probability of such convergence is zero, by the countable union over balls and starting times. The conclusion remains valid when the map is just a smooth extension of an eventual fixed physical activation mask.

## 3. Zero diversity: exact dynamical dichotomy

At epsilon=0 all y_i=+1. Every pair of training inputs and each train-probe pair have strictly positive inner product, in particular <x_i,x*>=1+p_i p*>=1. From (1), a_j is nondecreasing. Every preactivation on a training input or the probe is nondecreasing when a_j>=0, and nonincreasing during a negative-a_j segment. Each neuron contribution a_j (u_j.x)_+ is therefore nondecreasing for all those x, including in a step crossing a_j=0. For the negative-to-negative case both the magnitude of the negative coefficient and the nonnegative gate decrease, so their negative product increases. For the negative-to-nonnegative case the new contribution is nonnegative. This is the credited monotonicity observation of issues 25 and 26.

Call a neuron **recruited** at a time if a_j>0 and at least one training gate is positive. Recruitment is permanent, since every train-train dot product is positive and all beta_i are positive.

**Theorem 3.** For every fixed m,L,sigma,eta in the original ranges at zero diversity:

(a) On every trajectory with recruitment at a finite time, f_*(k)->+infinity.

(b) Almost surely, either recruitment occurs at a finite time or every training gate is nonpositive at some finite time. In the second case the entire parameter vector freezes permanently. The two alternatives are disjoint.

(c) The limiting probe-positive probability can be computed to any prescribed accuracy by a terminating procedure on explicitly represented computable parameters with effective interval bounds. A rational interval implementation is given in the companion script. This is an actual two-sided certified computation, not just the identity qbar=sup_k q(k). No uniform upper bound on the decision time is asserted.

Proof of (a). Suppose recruitment occurs but f_* is bounded above. Each of its m individual contributions is nondecreasing, so each is bounded above (the others are bounded below by their starting values). Consider any recruited neuron, from its first positive-live time onward. Its a_j is bounded below by a positive constant. Boundedness of its probe contribution forces the positive part of its probe preactivation to be bounded; that preactivation itself is nondecreasing and hence bounded. By (1) and <x_i,x*>>=1 this implies

  sum_k eta a_j(k) sum_{i:z_ji(k)>0} beta_i(k) < infinity

on the tail. Because the training inputs have bounded norms, the hidden weight has finite total variation there and is bounded. All its training preactivations are bounded. Since a_j is bounded below, the displayed summability also bounds the total increase of a_j by (1). Thus every recruited neuron's full parameters are bounded. Every never-recruited neuron has nonpositive contribution at all training inputs. It follows that all training logits are bounded above. Each beta_i then has a strictly positive uniform lower bound. For a recruited neuron some training gate stays above its positive value at recruitment, so its a_j increases by a fixed positive amount at each step. This contradicts its boundedness. Monotonicity proves f_* tends to +infinity.

Proof of (b). Work off the null set of finite-time coefficient and gate ties from Lemma 1. On a trajectory without recruitment, every train-live neuron has a_j<0. A train-dead neuron has zero gradients and freezes; a nonnegative coefficient cannot become train-live without recruitment. The active set of each remaining negative neuron can only shrink, so after finitely many steps all masks are fixed. Suppose some mask remains nonempty. Every training logit is nonpositive, giving beta_i>=1/(2L). For each surviving neuron a_j increases but stays negative; summing the a_j update shows that every one of its remaining positive preactivations is summable in k and tends to zero. Pick one remaining active input i. Its preactivation decreases each step by at least eta |a_j|/(2L), by positivity of the train-train dot products. Since this preactivation stays positive, sum_k |a_j(k)| is finite. In particular a_j->0. The hidden weight converges by absolute summability of its increments. Dead neurons are already constant. Hence the entire parameter vector has a finite limit, and all training logits tend to zero.

Consider the analytic extension for this eventual fixed nonempty mask. The limit is a fixed point. For each surviving unit a_j=0 and u_j.x_i=0 for all its selected inputs, so every derivative of f_i with respect to the full parameter vector is zero at this fixed point. The analytic extension's Hessian of the loss consists only of the mixed a_j/u_j blocks -g_j, where

  g_j = (1/(2L)) sum_{i selected for j} x_i.

The Jacobian of the update is symmetric; on each selected neuron's four coordinates its block is

  [[1, eta g_j^T], [eta g_j, I_3]].

An empty mask gives identity. A nonempty mask has g_j!=0, hence eigenvalue 1+eta||g_j||>1. Lemma 2 applies. There are finitely many masks, and at any finite time the law is absolutely continuous by Lemma 1. The set of initializations converging with a nonempty eventual mask is therefore null. The only remaining no-recruitment trajectories almost surely have an empty mask in finite time, as claimed.

Proof of (c). Use the exact stopping rules:
- success as soon as recruitment occurs, or f_*>0;
- failure as soon as all training gates are negative and either f_*<0 or all probe gates are negative.

Success remains valid forever by (a) and monotonicity, and failure by freezing. These rules cover almost every initialization in finite time by (b) and Lemma 1. Strict inequalities allow them to be certified on an open neighborhood of each such initialization: up to its finite stopping time all physical training gates have fixed nonzero signs, and (1) is continuous on those chambers. In the failure case with zero probe logit, almost surely all probe gates are strictly negative, so this too has an open neighborhood.

Here is an explicit implementation-independent integration scheme. Standardize the 4m Gaussian coordinates, partition [-l,l]^(4m) into dyadic boxes of side 2^(-l), and use exact outward-rounded interval evaluation of the first l updates, with precision increasing faster than l, stopping early on a success/failure certificate. A box crossing a gate boundary may simply be left unclassified. Enclose each box's Gaussian probability by univariate Gaussian integrals and independence. For instance use the alternating integrated Taylor expansion of exp(-x^2/2) and rational enclosures for pi; round the resulting interval masses downward with precision 4l+64 bits. This rounding schedule makes the total marginal mass loss across O(l 2^l) one-dimensional cells tend to zero, and hence also the product-mass loss in fixed dimension. Sum lower masses of certified success and failure boxes separately. The former is a lower bound on qbar and one minus the latter an upper bound. For almost every standardized initialization there is a finite strict certificate in an open neighborhood, so sufficiently small boxes with sufficiently accurate interval parameters and sufficiently long horizons eventually certify it. Dominated convergence and the vanishing mass-rounding error prove that the sum of certified masses tends to one. Thus the upper and lower bounds converge to the same probability. Repeat complete levels, taking running intersections of the bounds, until their width is below the requested tolerance. The scheme halts for every positive tolerance, although its cost may be enormous. It handles rational input parameters directly, and computable real inputs with effective enclosures by the same shrinking-interval argument. For arbitrary noncomputable parameters we assert the mathematical characterization, not a universal algorithm for an unspecified real oracle.

The script verify_o8_selection.py implements the rational interval operations, logistic enclosures, Gaussian box masses, disjoint-grid integration, and complete-level refinement loop. Only a coarse finite replay and individual width-two certificates were actually executed, not the full grid refinement to high precision at width two.

## 4. Exact one-update region and large-step selection formula

**Theorem 4.** Suppose epsilon=0 and

  eta >= 2L/sqrt(1+L^2).                                (2)

Then, outside a null set, the final proxy verdict is determined by the initial state and the first update. Specifically, with A_k denoting the event that at time k some neuron is recruited,

  qbar_0 = Pr(A_0 or A_1 or f_*(1)>0).                   (3)

This is an explicit finite-dimensional Gaussian integral of the one-step inequalities (1). It removes the infinite iteration entirely, including for width two. It is not claimed to have a simple elementary evaluation for every finite eta.

Proof. If A_0 holds use Theorem 3(a). Otherwise all initial training logits are <=0, so beta_i>=1/(2L). A train-dead neuron stays dead. For a negative live neuron put a=-A, A>0. If its updated coefficient is still negative and some updated gate i stays positive, the latter must have been positive initially, because all gates decrease. Equation (1) gives

  A > eta sum_j beta_j (z_j)_+ >= eta beta_i z_i,
  z_i > eta A sum_{j:z_j>0} beta_j <x_i,x_j>
      >= eta A beta_i ||x_i||^2.

Combining forces 1>eta^2 beta_i^2 ||x_i||^2, impossible under (2), since ||x_i||>=sqrt(1+L^2). Therefore every initially negative-live neuron either becomes recruited or becomes train-dead at step one, except the zero output coefficient boundary, null by Lemma 1. With neither A_0 nor A_1, all training gates are dead and the updated probe value is final. This proves (3).

### 4.1. Geometric probabilities

Let D be the probability that an initial hidden coefficient u is negative on every training input, and D0 the probability that it is also negative on the probe. They depend only on the directions, not on sigma. Both are strictly positive, and D>D0: u=(1,0,-2) is strictly train-dead for all c>=1 and strictly active at the probe; an open neighborhood has positive Gaussian mass.

Write angle(x,y)=arccos(<x,y>/(||x|| ||y||)). At zero diversity define x0=(1,0,L), x1=(1,L-1,L), and x*= (1,p*,0). The training inequalities reduce to the two endpoints by convexity along the line. The two-ray polar wedge and the three-ray polar triangle give

  D = 1/2-angle(x0,x1)/(2 pi),
  D0 = 1/2-[angle(x0,x1)+angle(x0,x*)+angle(x1,x*)]/(4 pi).   (4)

Here and below a uniform sphere direction is obtained by normalizing an isotropic Gaussian. For a full-dimensional polygonal cone generated by rays in a common open hemisphere, the area of its polar on the unit sphere is 2 pi minus the spherical perimeter of the primal polygon: the interior angles of the polar polygon are pi minus the corresponding primal arc lengths, and the spherical angle-excess formula gives the result. For a cone of two rays use the elementary lune area, equivalently count the arc twice in that perimeter. These formulas can also be obtained in (4) from the two- and three-dimensional centered Gaussian orthant sign identities.

In the event all m initial neurons are train-dead, the trajectory is fixed for all iterations. Conditional on the hidden vectors, the probe logit is a centered Gaussian of nonzero variance unless all probe gates are also negative. Thus exactly (D^m-D0^m)/2 of the initialization measure gives a positive frozen probe, the same measure gives a negative frozen probe, and D0^m gives an identically zero probe. In particular at all steps, for every epsilon,

  (D^m-D0^m)/2 <= q_epsilon(k) <= 1-(D^m+D0^m)/2.       (5)

### 4.2. Stronger zero-diversity bounds and an explicit limit

At zero diversity a neuron is initially recruited with probability s=(1-D)/2, since a is independent of u. This event implies eventual probe divergence, not just the all-four-coordinates-positive event of issue 26. By independence across neurons, and adding the disjoint all-train-dead positive event, we obtain

  1-(1-s)^m+(D^m-D0^m)/2 <= qbar_0
       <= 1-(D^m+D0^m)/2.                               (6)

This holds at every eta>0, every sigma>0. In particular it strengthens the existing width-asymptotic lower bound and proves it cannot equal one at any finite width.

Moreover an exact formula is available as eta tends to infinity, AFTER taking the training-time limit:

  lim_{eta->infty} qbar_0(m,sigma,L,eta)
      = 1-[(D+s)^m+(D0+s)^m]/2.                          (7)

Indeed, for almost every fixed initial vector, an initially positive-live neuron gives success for every eta. If none exists, the initially negative-live neurons all become dead on training inputs AND on the probe at the first step for all sufficiently large eta, depending on the initial vector: the corresponding old a is strictly negative and the finite weighted sum of positive train-preactivation gradients has strictly positive dot product with each such input. The new preactivations thus tend to minus infinity with eta. The initially train-dead neurons remain frozen. Therefore in this regime the probe sign is exactly the sign of the sum of the originally train-dead neurons' probe contributions. The event no initial recruitment has probability (D+s)^m; within it the event no train-dead/probe-active neuron has probability (D0+s)^m. Conditional on hidden weights and these categories, the output weights of the train-dead neurons retain their independent centered Gaussian laws. The nonzero contribution sum is positive with probability one half, so the claimed limit follows by dominated convergence. This argument does not equate eta=infinity to an actual gradient step.

For illustration, at width two the rigorous spherical formula evaluations (rounded) of (7) are 0.597536573 for L=4, 0.603215257 for L=8, 0.604763599 for L=16. They are not estimates of qbar at any specified finite eta. Formula (6) gives, for L=4, the uniform bracket approximately [0.55592127,0.88593235]. The companion script encloses these values by rational arctangent/square-root calculations.

## 5. Positive diversity: nonzero unconditional error and exclusion of a class of finite endpoints

### 5.1. Explicit uniform probability obstruction

For any epsilon>0 the full training support has planar convex hull with vertices, in cyclic order,

  (0,1), (L,1), (L,L-1), (L-1,L), (0,L).

Indeed all off-diagonal points are in this clipped rectangle and all five vertices are in the support. Let v_i=(1,p_i,c_i) be the corresponding three-dimensional rays. If v_*=x*, the convex hull after inserting the probe has one additional vertex between the first two listed vertices. Hence the probabilities in (5) have explicit formulas

  D = 1/2 - sum_cyclic angle(v_i,v_(i+1))/(4 pi),
  D0 = D - [angle(v_1,v_*)+angle(v_*,v_2)-angle(v_1,v_2)]/(4 pi).   (8)

Both are independent of the positive value of epsilon, and independent of sigma,eta. The region u=(1,0,-2) noted above proves D>D0. Thus for every positive diversity and every width the proxy probability stays strictly above zero and strictly below one, UNCONDITIONALLY, at every iteration and in every subsequential probability limit. For width two and L=4 the explicit lower bound is 0.00654985...; for L=8 it is 0.00299128..., for L=16 it is 0.00141076.... In particular the linear-model prediction of zero does not extend literally to the original unconditional finite-width observable. These lower bounds come from train-dead initializations; they do not assert misgeneralization conditioned on a successful fit. No claim of priority for the elementary dead-neuron observation is made; the exact polygon probability evaluation is provided here.

### 5.2. Any finite limit with an eventual nonempty fixed mask has a null basin

**Theorem 5.** For any epsilon in [0,1], including positive diversity, almost surely the following cannot occur simultaneously: the parameter vector converges to a finite limit, and after some finite time the training activation mask is fixed and nonempty. A bounded trajectory which does not converge is not excluded; nor is convergence with infinitely many changes of activation mask.

Proof. Fix an eventual mask and its analytic update F_M. Convergence forces its limit to be an F_M fixed point. Let v=(0,-1,1). At any such point the selected-neuron gradient vector

  g_j = sum_{i selected for j} beta_i y_i x_i

has g_j.v>0 if its mask is nonempty, because y_i x_i.v=|c_i-p_i|>=1 and beta_i>0 on the actual support. The u_j update gives a_j=0 for each such unit. Therefore all extended training logits vanish, beta_i=omega_i/2, and the a_j fixed point condition is u_j.g_j=0. Empty-mask neurons do not enter the loss.

At the fixed point the first derivative of each extended logit is supported only in the selected output coefficient variables (since each selected a_j=0). The Hessian H of the analytic loss is symmetric, its hidden-hidden block vanishes, and each mixed output/hidden block for a nonempty neuron is -g_j. There is a negative quadratic direction: set delta a_j=1, delta u_j=t g_j for one nonempty neuron and all other perturbations zero. The pure output-coordinate Hessian term is independent of t, whereas the mixed term is -2t||g_j||^2. Take t large. Thus I-eta H has an eigenvalue greater than one for every eta>0. Its largest absolute eigenvalue is also greater than one. Lemma 2 and Lemma 1 now give the claimed null basin by a countable union over eventual masks and times. This is an unconditional statement about these particular trajectory types, not an assumption that all trajectories eventually fix their masks.

## 6. Scope and verification

Zero diversity: the selection limit exists by prior monotonicity, and the new almost-sure finite-decision theorem gives a terminating arbitrary-accuracy computation for the exact original finite-width discrete map, including arbitrary small positive steps and width two. Formula (3) computes the whole large-step parameter region by a single update, and (7) is a closed additional limiting law. A generally simple elementary expression in finite eta is not established. The interval program was actually run on a coarse finite grid and specific boxes, not to full high accuracy in dimension 8 or higher.

Positive diversity: exact nontrivial bounds (5),(8), finite-time continuity, and the exclusion of finite convergent eventual-active-mask basins are proved. Mixed labels remove the monotone probe and monotone mask arguments. The behavior of unbounded trajectories and infinitely switching trajectories, and the existence and value of the full positive-diversity limiting probability, are not determined. Accordingly this is NOT a full solution of O8, Problem 5.1/5.6. It does not substitute an unproved training-success assumption or a continuous-time model.

Verification: the companion script uses exact rational interval arithmetic and checks 1500 update/monotonicity/high-step instances, explicit Gaussian boxes at width two, the spherical probability formulas at L=4,8,16 and m=2, and a complete coarse width-one grid. These are finite checks and actual interval certificates, not proof of the general dynamical theorems. No external referee or Lean proof yet. Other research branches and public submissions are unchanged.
