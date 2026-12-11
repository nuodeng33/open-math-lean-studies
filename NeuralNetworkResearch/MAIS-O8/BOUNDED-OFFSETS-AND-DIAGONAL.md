# O8: bounded-offset dynamics, arbitrary-width diagonal obstruction, and finite endpoint reduction

Independent AI-assisted continuation, 2026-12-11. Parent c7ce5bfd36cd64f46534d73d410078720a1d2629. Original [MAIS-O8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md). Use the actual simultaneous fixed-step ReLU update and conditioned training distribution of [ZERO-DIVERSITY-FINITE-DECISION.md](ZERO-DIVERSITY-FINITE-DECISION.md). This strengthens [SIGN-LOCK-AND-ACTIVE-RESIDUAL.md](SIGN-LOCK-AND-ACTIVE-RESIDUAL.md); its previous results are retained. The new contributions are a larger sufficient step size, residual budgets that allow arbitrary bounded live units, a diagonal obstruction applying to any width for L>=5, convergence with asymptotically constant bounded offsets and fixed unbounded-unit masks, and an exact reduction of recurrent-mask candidates for bounded sign-stable trajectories at L=4. These are classical candidate proofs, not a complete positive-diversity selection law.

## 1. Improved sign-lock step size

Write v=(0,-1,1), B=2L+1, beta_i=omega_i/(1+exp(z_i)), z_i=y_i f(x_i). For a single neuron let g=sum_{active i} beta_i y_i x_i and d=v.g. Then d>=0, ||g||<=B d, ||g||<=B, ||g||^2<=B^2 d, and d<=L. These hold for every state, without loss descent or fixed masks. The update is a'=a+eta u.g, u'=u+eta a g.

With sign s fixed write A=s a, b=s u, t=v.b, I=||b||^2-A^2. The sign-lock cone in the earlier note is
 A>0, t>0, ||b||<=B t, -B^2 t^2<=I<=t^2/8.               (1)

**Theorem 1.** All previous cone invariance and eventual-entry conclusions hold under the larger sufficient condition
 0<eta<=1/(8B^3).                                         (2)
Moreover the squared-gradient radial correction can still be absorbed by one quarter of the increase of t^2.

Proof. The cone gives A>=t/2, A<=sqrt(2) B t<=3B t/2, and ||b||^2<=4A^2/3, since t^2<=2||b||^2. The sign remains positive because |A'-A|<=eta B^2 t<A. The exact identities
 t'=t+eta A d, I'=I+eta^2(A^2||g||^2-(b.g)^2)
imply ||b'||<=B t', and I'>=(1-eta^2||g||^2)I. This preserves the lower imbalance bound. Writing Delta=t'-t,
 I'<=t^2/8+eta B^2 A Delta<=t^2/8+2 eta B^3 t Delta<=(t+Delta)^2/8.
Thus (1) is invariant. For the radial correction, sharpen the estimate in the earlier proof:
 (||b||^2+A^2)/(A t) <= (7/3) A/t <= (7/2)B <=4B.
Since t'^2-t^2>=2eta A t d,
 eta^2[(b.g)^2+A^2||g||^2] <= eta^2 B^2 (||b||^2+A^2)d
 <= 2eta B^3(t'^2-t^2) <= (t'^2-t^2)/4.                  (3)

The earlier eventual-entry proof for an unbounded eventual-sign-stable neuron works with (2): the smaller direction bound B0=2L<B gives limsup I/t^2<=eta B^2 B0/2<1/8, t->+infinity, and ||b||<=B0 t+O(1). The sign-stable bounded-neuron convergence argument there is unchanged. This improves the sufficient step by a factor 2B (18 at L=4, 34 at L=8, 66 at L=16); it does not characterize the actual sharp step-size threshold.

## 2. Unbounded subnetwork with arbitrary bounded live offsets

**Theorem 2.** Fix (2). Suppose every unbounded neuron has an eventually constant nonzero output sign. The bounded neurons may have arbitrary masks and output-sign behavior. Then on a tail, writing U for the unbounded neurons and N_k for their total squared norm, we have
 N_K=O(log(K+2) log log(K+e^e)),
 S_K=sum_{k<K} R_k=O(log log(K+e^e)),                     (4)
where R_k is the sum of the ACTUAL full-network beta_i over data with at least one active U gate. Consequently, for every fixed real M, the number of steps k<K with a U-covered datum of margin <=M is O_M(log log K). The same argument applies if U is any collection of cone-locked units and the other units remain bounded.

Proof. By eventual entry, reset time so all U units satisfy (1). Let f_U be their output and f_B the bounded remainder. Put H=sup_{k,i}|y_i f_B(k,x_i)|<infinity, Q_k=sum_{j in U} t_j(k)^2. Exact radial identity on this subnetwork and (3) give
 N_{k+1}-N_k=4eta sum_i beta_i y_i f_U(x_i)+eta^2 sum_{j in U}[(u_j.g_j)^2+a_j^2||g_j||^2],
 N_K<=2N_0+8eta sum_{k<K,i covered U} beta_i y_i f_U(x_i),      (5)
using Q_K<=2N_K. This is a subnetwork identity, not a claim that the bounded neurons have zero gradient. Since y_i f_U<=z_i+H and beta_i z_i<=omega_i, first N_K<=2N_0+8eta(1+H)K. The log-sum inequality and beta_i z_i<=beta_i log(omega_i/beta_i) sharpen (5) to
 N_K<=2N_0+8eta[S_K log(K/S_K)+H S_K].                   (6)
As before log(t_j(k+1)/t_j(k))>=eta d_j/4, since A>=t_j/2 and eta d_j/2<=1. Every U-covered datum contributes at least its beta_i to some d_j. Thus
 S_K<=(4/eta) sum_{j in U} log(t_j(K)/t_j(0))
 <= C log(1+N_K)+D,                                    (7)
where C=4m/eta and D=(4/eta)sum_{j in U} log^+(1/t_j(0)). The O(K) bound gives S_K=O(log K). Equation (6), using -x log x<=1, then gives N_K=O(log^2(K+2)). Substituting this in (7) gives the second bound in (4), then (6) gives the first. A covered datum of margin <=M contributes at least omega_min/(1+exp M) to R_k. This proves the counting assertion.

In particular we no longer need the bounded part to be train-dead or sign-stable for the residual estimate on U. It would be incorrect to count all data covered only by the bounded part using this estimate. The case U empty is vacuous.

## 3. Any-width diagonal geometry for L>=5, and quantitative probability bound

Put h=ceil(L/2), x*=(1,h,0). If L>=5 the training point x^-=(1,h-1,1)=x*+v has negative label and positive weight for every epsilon>0.

**Theorem 3.** A neuron with a(u.v)>=0 has nondecreasing contribution along each line in direction v, regardless of whether its gate changes along that line. Hence for an arbitrary-width network with this sign alignment at every unit,
 f(x*)<=f(x^-).                                         (8)
In particular successful training with loss tending to zero implies f(x*)->-infinity for such a sequence of networks. This also holds for any trajectory under Theorem 2 for which the full training loss tends to zero: the bounded units contribute only a bounded difference, and the U units satisfy (8) on a tail.

Proof. For r real, a[u.(x*+r v)]_+ is nondecreasing in r if a(u.v)>=0. Sum over the units. For U plus bounded remainder, f(x*)<=f(x^-)+H_* where H_* is a finite upper bound on f_B(x*)-f_B(x^-). When epsilon>0, loss-to-zero forces the negative anchor logit to -infinity. This does not assume that any positive-diversity trajectory actually has loss tending to zero.

More generally on the trajectories of Theorem 2, positive-probe times at which x^- is U-covered number only O(log log K): if f(x*)>0 then its negative anchor margin is less than H_* (enlarge H_* to nonnegative). Also whenever f(x*) exceeds a fixed upper bound on both f_B(x*) and f_B(x*)-f_B(x^-), we have f_U(x*)>0, f_U(x^-)>0, and the full anchor logit >0. Such times are therefore O(log log K) even without any coverage assumption.

This condition is genuinely stronger in width than the earlier width-two classification obstruction. It is specific to the sign-aligned class. At L=4 the diagonal point is (1,1), excluded from training, and the extension is false even for the full sign-lock cone: three neurons with
 (a,u)=(2,(0,-1/2,1/2)), (-2,(0,1/2,-1/2)), (9,(15/2,-18/5,-12/5))
all satisfy (1) with B=9. The first two give c-p. The third is inactive at every negative training point and nonnegative at positives. Thus all training labels are strictly correct but the probe logit is 7/10. This is a static witness, not a claim about a gradient-descent basin.

### 3.1 Integrating the sparse-error count over Gaussian initialization

Let E be the event every unit starts in its sign-lock cone or is train-dead. Choose U as the cone units, treating remaining train-dead units as frozen, and let C_f be the latter's constant probe contribution. They have zero training logits. Thus H=0 in (6). For L>=5 and positive diversity, a time with f(x*)>C_f has f_U(x*)>0, so f_U(x^-)>0 and the anchor is covered and misclassified. Its beta is >=omega_-/2, where omega_-=epsilon/L^2.

There is an explicit integrable bound on the constant in (4), so one can do more than just apply dominated convergence to a Cesaro average. Take N0 to be the full initial squared norm (an upper bound on the U norm), C=4m/eta,
 D=(4/eta)sum_{j=1}^m log^+(1/|v.u_j(0)|),
 D0=D+C log(1+2N0)+C log(1+8eta),
 A0=1+2N0+8eta+8eta D0+8eta C.
On E, (5),(7) imply S_K<=D0+C X where X=log(K+2)>1. Then (6) implies 1+N_K<=A0 X^2, and (7) gives
 S_K<=D+C log A0+2C log log(K+2).
The random variable D has finite expectation: v.u_j is N(0,2sigma^2), whose absolute-value density is at most 1/(sigma sqrt(pi)), and the integral of -log x over (0,1) equals one. Hence E[D]<=4m/(eta sigma sqrt(pi)). Also E[N0]=4m sigma^2 and E[A0]<infinity. Jensen bounds E[log A0] by log E[A0]. Therefore
 sum_{k<K} Pr(E and f_k(x*)>C_f)
 <= (2/omega_-)[E D+C log E A0+2C log log(K+2)].           (9)
In particular on the positive-probability subevent E and C_f<=0, the accumulated positive-probe probability obeys this same bound. It gives an O(log log K/K) rate for the time-averaged restricted probability, NOT necessarily pointwise probability convergence. The exceptional times can in principle be sparse without being finite.

## 4. Pointwise active convergence with convergent bounded logits

**Theorem 4.** Under Theorem 2 suppose U has an eventual fixed training mask and the bounded part's training logits converge (the bounded part need not freeze). Let J be the set of U-covered data on this tail. Then on J the actual margins tend to +infinity and the sum of their actual logistic losses is O(1/k). The complete training loss tends to the sum of the limiting bounded-only losses on the complement. If x^- belongs to J and L>=5, then f(x*)->-infinity. In particular convergence of the bounded part holds if every bounded unit is eventually sign stable, by the bounded-unit theorem in the previous note.

Proof. Let b_i=lim y_i f_B(k,x_i). Treat these numbers as fixed offsets and define the reference loss on the fixed U mask by
 E(theta_U)=sum_{i in J} omega_i ell(y_i f_U(theta_U,x_i)+b_i).
Its chamber extension is smooth even if a gate happens to lie on a boundary. Write beta_i^0 for its residuals and R^0=sum_{i in J} beta_i^0. If delta_k=max_i |y_i f_B(k,x_i)-b_i|->0, the ratio beta_i/beta_i^0 lies between exp(-delta_k) and exp(delta_k). Thus actual negative gradient in each U block is a perturbation of the reference negative gradient. If the relative residual error is <=gamma, then
 ||Delta g_j||<=gamma B d_j^0, ||g_j^0||>=d_j^0/sqrt(2).
Using N_j/a_j^2<=7/3, the block gradient error has norm at most sqrt(N_j)||Delta g_j||, whereas the reference block norm is at least |a_j| ||g_j^0||. The ratio is at most 3 gamma B, including the trivial zero block. On a sufficiently late tail it is <=1/4 for the whole U gradient, by summing squares. This estimate is independent of how differently the U units grow.

Let q=-grad E. The actual step is eta(q+e), ||e||<=||q||/4. The reference margins are bilinear plus constant, with gradient norms <=B sqrt(N), Hessians <=B. Therefore ||q||<=B sqrt(N) R^0, and along a step segment the norm is <=2 sqrt(N). If
 64 eta B^2(1+N) E<=1,                                  (10)
then all reference margins vary by <=3eta B^2 N R^0<1 along the segment. Since log logistic residual is 1-Lipschitz in the margin, the Hessian of the reference loss along the segment has norm <=exp(1) R^0(4B^2N+B)<=16B^2(1+N)E<=1/(4eta). The Taylor integral estimate thus gives
 E_next<=E-eta||q||^2/4.
For the reference gradient use the hidden direction s_j v in every U unit. Its dot product with q is sum_j A_j d_j^0>=a_min R^0 with a_min=min_{j in U}t_j(0)/2>0; the direction norm is <=sqrt(2m). If E<omega_min log 2 then all reference margins are positive and R^0>=E/2, giving
 E_next<=E-c E^2, c=eta a_min^2/(32m)>0.                 (11)

Theorem 2 and comparability of true/reference residuals imply for each sufficiently large K the existence of k0 in [K,2K) with R^0=O(log log K/K), hence all reference margins positive and E=O(log log K/K). At this time (10) holds. Inductively while (10) and the positivity condition hold, (11) gives
 E_k<=min(E_k0, 1/[1/E_k0+c(k-k0)]).
For k between k0 and 2k0 its product with 64eta B^2(1+N_k) tends uniformly to zero as K grows by (4); for k>2k0 use E_k<=2/(ck) and the same norm bound. Choosing K sufficiently large closes the induction. Thus E=O(1/k), all margins on J tend to infinity. The actual loss on J is at most exp(delta_k) times the reference loss (the log loss also has log derivative of magnitude at most one, since its residual is <=the loss). On the complement the U logits vanish exactly, so bounded-logit convergence gives the asserted limit. The negative-anchor consequence follows from (8) with bounded offsets.

This removes the previous train-dead condition on bounded units but does not justify eventual fixed U masks for arbitrary trajectories.

## 5. Reduction of bounded sign-stable recurrent-mask endpoints

Consider a full bounded trajectory with eventually constant nonzero output signs for all units. A surviving unit is one that never becomes train-dead; dead units freeze. As previously proved, for a surviving unit the signed separator projection is monotone bounded and d_j has a uniform positive lower bound. Therefore sum |a_j(k)|<infinity, a_j->0, and u_j converges by absolute summability of the hidden increments. All training logits tend to zero, so beta_i->omega_i/2. Every surviving limit u satisfies
 H_epsilon(u)=sum_i omega_i y_i [u.x_i]_+=0              (12)
by taking the limit of the output increment.

### 5.1 All nonzero supporting-boundary endpoints have eventually constant masks

Suppose u!=0 and u.x_i<=0 for every training datum. The ties form an exposed face of the polygonal training convex hull. All off-face gates are strictly negative on a tail. At positive diversity the hull vertices are (0,1),(L,1),(L,L-1),(L-1,L),(0,L).

A face whose labels have one sign: if that label matches the unit output sign, its signed output weight is nondecreasing, contradicting its convergence to zero if the unit survives. If opposite, all remaining gates decrease since every train-train dot product is positive. Its mask can only shrink.

There are two mixed edges. The clipped diagonal edge has only the endpoints P=(L-1,L) and N=(L,L-1), whose feature vectors differ by v. The signed difference of their preactivations increases to zero, so if exactly one is active it is the opposite-label gate. It then drives both gate values down. A lost gate cannot return, giving eventual constant mask.

The bottom edge c=1 contains the positive p=0 and negatives p=2,...,L, with equal weights. The p-coordinate of u changes only by a times the sum of the negative terms -eta beta_i p_i. Its limit is zero because u vanishes on this edge. For a>0 the p-coordinate is nonincreasing to zero, hence nonnegative. If the p=0 gate is active then all negative gates are active. In that case g.x(p,1)=2 beta_0-sum_neg beta_n(2+pn)<0 on the late tail, because beta_n/beta_0->1 and L>=4. If p=0 is inactive the same sign inequality holds with only negative gates. Thus all bottom gates are nonincreasing. For a<0 the p-coordinate is nondecreasing to zero, hence nonpositive. If any negative gate p is active, p=0 is active as well, and g.x(p,1)<=2 beta_0-beta_p(2+p^2)<0 on the late tail. Its own preactivation then increases as long as it is active, contradicting convergence to zero; it can never turn off under this inequality. Therefore eventually no negative gate is active. The remaining positive gate drives both itself and all other gates down. This proves stabilization in every supporting case, even when infinite switching was initially allowed.

Limits with no training gate ties automatically have stable masks. Thus after applying the earlier null-basin theorem for finite convergent trajectories of an eventual nonempty mask, almost every bounded sign-stable trajectory either freezes all training units in finite time or has some surviving unit with limit zero, or a nonzero limit with both a strict active gate and a recurrent tied gate. This statement uses the earlier absolute-continuity theorem; the supporting-case result itself is deterministic.

### 5.2 Exact necessary conditions at a single recurrent tie

Let u be a nonzero limit with exactly one tie i and strict active set J nonempty, and g0=sum_{j in J} omega_j y_j x_j. Equation (12) becomes u.g0=0. If the tied gate changes active/inactive infinitely often, the signed hidden increment must have both directions available. Taking the limit of beta_i gives
 s g0.x_i>=0, s(g0+omega_i y_i x_i).x_i<=0,
where s is the eventual output sign. Thus necessarily s=-y_i and
 0<=-y_i g0.x_i<=omega_i ||x_i||^2.                     (13)
This removes every single matching-label recurrent tie, independently of its position or the step size. Inequalities are weak because a zero limiting increment alone cannot rule out a finite-time crossing.

There is an exact finite enumeration in dimension three. In the plane u.x_i=0 use coordinates u=(-p_i r-c_i t,r,t). Other gate ties are the lines (p_j-p_i)r+(c_j-c_i)t=0. Enumerate the rays on these lines in cyclic order and one interior vector in each open sector. This gives every strict sign mask with exactly one tie. For a sector, g0 is affine in epsilon. Put G=(g0_p-p_i g0_0,g0_c-c_i g0_0). If G!=0 the only candidate directions are (r,t)=+/- (G_2,-G_1). Their sign-compatibility constraints are strict affine inequalities in epsilon, and (13) are weak affine inequalities. Intersect them exactly with 0<epsilon<=1. If G=0 the entire sector obeys the balance equation; test that degeneracy separately using affine equalities. Thus the finite parameter list is exact, not sampling epsilon.

### 5.3 Multiple ties and the complete L=4 rare-diversity reduction

At least two distinct tied training points have independent feature vectors, so a nonzero u lies on one of the finitely many rays +/- (x_i cross x_j), normalized to primitive integers. For each such u test (12), affine in epsilon, either identically or at one rational value. Skip supporting rays handled above.

The companion exact verifier enumerates L=4:
- 134 distinct oriented multiple-tie rays, 5 supporting.
- 19 exceptional positive epsilon values for nonsupporting multiple-tie balance:
  4/27, 2/11, 6/29, 8/35, 16/45, 4/11, 12/29, 24/53, 9/19, 6/11, 2/3, 36/53, 12/17, 8/11, 4/5, 24/29, 36/43, 8/9, 1.
- The only nonsupporting multiple-tie ray satisfying balance for all epsilon is (16,-1,-4).
- There are 15 single-tie candidate interval pieces over all epsilon in (0,1], with no degenerate sector satisfying (13). For 0<epsilon<28/55, the only single-tie recurrent candidate is the ray (33,-3,-11), with negative output sign and tied positive point (p,c)=(0,3). The other intervals all start at or above 28/55. The script constructs their exact endpoints and checks against direct fixed-epsilon enumeration at all interval endpoints and intervening midpoints.

The persistent multiple-tie ray can also be removed as a recurrent-mask endpoint. For u=(16,-1,-4), the tied features are P=(1,0,4) and N=(1,4,3), with labels positive and negative. The strict active gradient using doubled limiting residuals is g0=epsilon(1,-12,7)/16. The dot product of the full masked gradient with P is positive for every choice of the two tied gates: its minimum is (29-13)epsilon/16>0. Consequently if s=+ the P gate increases to zero from below and is inactive on the tail; if s=- it decreases to zero from above and is active on the tail. In the first case g0.N=-26epsilon/16<0, so toggling the negative gate cannot make it increase. In the second case P is fixed active and N is matching-label, so the single-tie sign inequality already proved excludes recurrence. Positivity of the limiting strict increments where used is uniform over the finitely many masks. Hence both masks stabilize in this ray.

It follows that for L=4 and 0<epsilon<28/55 outside the 19-value list (in particular epsilon=1/50 and epsilon=1/5), almost every bounded eventual-sign-stable trajectory either freezes all units or has a surviving unit whose hidden limit is zero or a positive multiple of (33,-3,-11) with negative output sign. The latter direction satisfies the necessary inequalities strictly, so it has NOT been excluded as an actual recurrent-mask basin. No assertion of its existence with positive probability is made either. The origin and this ray are the outstanding candidates in this restricted class, not the outstanding candidates for all O8 trajectories.

## 6. Replay and remaining original obligation

The companion verify_o8_bounded_offsets.py uses exact rational arithmetic for 1200 cone/absorption checks, 600 subnetwork radial identities and bounded offset comparisons, 1200 relative-gradient perturbation checks, the diagonal geometry and sharp L=4 witness, and all the above L=4 endpoint enumerations (58 fixed-epsilon checks of the parametric list). It was run locally. These finite tests support the computations and constants, not the universal convergence claims in this note. No Lean or independent human referee verification.

Zero diversity retains its earlier finite-decision candidate theorem. Positive diversity now has stronger control of unbounded sign-stable trajectories even in the presence of bounded live units, an arbitrary-width sign-aligned obstruction (L>=5), a quantitative averaged probability estimate, and a narrow endpoint list for a class of bounded trajectories. The two main unsolved issues remain unbounded neurons with infinitely changing output signs, and recurrent masks/coverage (including the origin and the single surviving bounded-endpoint candidate above). Neither the average-time bound nor conditional convergence proves the original unconditional fixed-time limit. No other research branch or public issue was modified.
