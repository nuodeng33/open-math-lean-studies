# O8: a discrete sign-lock cone and logarithmic active-error budget

Independent AI-assisted continuation, 2026-12-11, following commit d4652cb138c8bb1a4f8d4ee3533e8ecbf28e80bb. Original [MAIS-O8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md), A8 Problem 5.1/5.6. Use the actual simultaneous fixed-step update and training distribution of [ZERO-DIVERSITY-FINITE-DECISION.md](ZERO-DIVERSITY-FINITE-DECISION.md) and the width-two obstruction of [POSITIVE-DIVERSITY-GEOMETRY.md](POSITIVE-DIVERSITY-GEOMETRY.md). All results are for the original nonsmoothed ReLU, including possible gate switches. The main results are an invariant sign-lock region of positive Gaussian mass, quantitative bounds on the total active residual, and actual convergence of the active loss on its eventual-fixed-mask trajectories. They do NOT establish that general initialization enters this region, that masks eventually fix, or that the original positive-diversity selection probability has a limit.

## 1. Exact simultaneous update and an invariant cone

Write x_i=(1,p_i,c_i), y_i=sign(c_i-p_i), omega_i>0 for the original conditioned training weights on their actual support, and z_i=y_i f(theta,x_i) for the margin. Put

 beta_i=omega_i/(1+exp(z_i)),
 g_j=sum_{i:u_j.x_i>0} beta_i y_i x_i,
 v=(0,-1,1), B=2L+1, d_j=v.g_j.

Then d_j=sum_active beta_i |c_i-p_i|>=sum_active beta_i, d_j<=L, ||g_j||<=B d_j, ||g_j||<=B, and ||g_j||^2<=B^2 d_j. These follow from ||x_i||<2L<B for L>=4 and sum beta_i<=1. They apply with any signs, any masks, any finite parameters and every diversity. For one unit the exact update is

 a'=a+eta u.g,    u'=u+eta a g.                         (1)

Fix s in {-1,+1}, set A=s a, b=s u, t=v.b, I=||b||^2-A^2. The update in signed variables, without any assumption yet on the new sign, is A'=A+eta b.g, b'=b+eta A g. In particular,

 t'=t+eta A d,
 I'=I+eta^2[A^2||g||^2-(b.g)^2].                         (2)

**Theorem 1.** Suppose 0<eta<=1/(16 B^4). The following region C_s is forward invariant for a single neuron, regardless of all other neurons and their histories:

 A>0, t>0, ||b||<=B t, -B^2 t^2<=I<=t^2/8.             (3)

In particular its output sign never changes, and no assumption about eventual activation masks is needed.

Proof. At a state in (3), Cauchy--Schwarz gives ||b||^2>=t^2/2. Hence A^2>=3t^2/8, and also A^2<=2 B^2 t^2. We may use A>=t/2 and A<=2B t. The coefficient change satisfies |A'-A|<=eta B^2 t<t/2, so A'>0. With Delta=t'-t>=0, ||b'||<=||b||+eta A||g||<=B(t+Delta). From (2) and Cauchy--Schwarz,

 I'>=(1-eta^2||g||^2) I.

The multiplier is between zero and one. If I>=0 the new imbalance is nonnegative; if I<0 it is at least I. In either case I'>=-B^2 t'^2. For the upper bound,

 I'<=t^2/8+eta B^2 A Delta
    <=t^2/8+2eta B^3 t Delta
    <=(t+Delta)^2/8,

using 2eta B^3<=1/4. This verifies all conditions at the next state and proves induction. If all gates are off, g=0 and the unit is frozen; that case also belongs to the argument.

### Explicit probability of a subcone

For either prescribed sign s, write U=||b||. The inequalities

 U<=A<=2U,     t>=sqrt(3) U/B,     A>0

imply (3), including its lower imbalance bound since I>=-3U^2. Under the original independent isotropic Gaussian initialization, the signed coefficient and hidden vector together form a four-dimensional isotropic Gaussian. The ratio A/U with A>0 depends only on the polar angle phi from the positive A axis, whose spherical density is (2/pi) sin^2(phi). The ratio lies in [1,2] precisely for arctan(1/2)<=phi<=pi/4. Its probability, including the chosen sign, is

 p_a=[pi/4-arctan(1/2)-1/10]/pi.

The hidden direction is independent of that angle. On S^2 the coordinate in the direction v/||v|| is uniform on [-1,1], giving probability (1-sqrt(3/2)/B)/2 for the projection inequality. Thus the probability of this explicitly contained subcone, for one prescribed sign, is

 p_s=p_a (1-sqrt(3/2)/B)/2.                             (4)

The two signs give disjoint sets. For L=4, 2p_s is approximately 0.06097994. This lower bound is independent of sigma and of the training weights; the step restriction is sufficient, not claimed necessary. Independence gives positive mass for every prescribed pattern of m signs in the product of these subcones. It is not a probability of successful training.

## 2. Growth and the active residual budget

Assume from some finite time all units belong to their respective sign-lock cones (3), or are train-dead and permanently frozen. We may reset that time to zero and include locked-but-dead units in the locked list. For a frozen unit outside the cone there is no update. All following constants may depend on this starting state, eta, m, and L. If no locked unit is present the network is already frozen. Let

 N_k=sum_j(a_j(k)^2+||u_j(k)||^2),
 Q_k=sum_locked t_j(k)^2,
 R_k=sum_{i with at least one active training gate} beta_i(k).

The value R_k deliberately excludes fully uncovered data; such data have margin zero and loss log 2, but do not drive the update.

**Theorem 2.** On this class of trajectories,

 N_K=O(log(K+2) log log(K+e^e)),
 S_K=sum_{k<K} R_k=O(log log(K+e^e)).                   (5)

Consequently for every fixed real M, the number of steps k<K at which any covered training datum has margin <=M is O_M(log log K). In particular the density of actively misclassified or tied training steps tends to zero. The same bound counts wrong-probe times with a covered right-end anchor, when there is at most one positive output coefficient.

Proof. The exact radial identity, summing (1) and using u_j.g_j=sum_active beta_i y_i u_j.x_i, is

 N_{k+1}-N_k=4eta sum_i beta_i z_i+
 eta^2 sum_j[(u_j.g_j)^2+a_j^2||g_j||^2].               (6)

For a locked unit, N_j<=3B^2 t_j^2 and the squared gradient contribution is <=3B^4 t_j^2 d_j. Also t_j'^2-t_j^2>=2eta A_j t_j d_j>=eta t_j^2 d_j. Thus the final term of (6) is at most 3eta B^4 (Q_{k+1}-Q_k)<= (Q_{k+1}-Q_k)/4. The frozen units contribute zero. Since Q_K<=2N_K, summing (6) gives

 N_K<=2N_0+8eta sum_{k<K} sum_i beta_i(k) z_i(k).       (7)

This remains an inequality even if the radial linear term is negative. Because beta_i z_i<=omega_i for all real z_i, we obtain N_K<=2N_0+8eta K. For sharper control use

 beta_i z_i<=beta_i log(omega_i/beta_i).

Uncovered data have z_i=0 and can be omitted from the left side. By the log-sum inequality the sum over the covered data is bounded by R_k log(1/R_k), with zero interpreted continuously. Indeed their total original weight is at most one. Equation (7) implies

 N_K<=2N_0+8eta sum_{k<K} R_k log(1/R_k)
     <=2N_0+8eta S_K log(K/S_K),                       (8)

with S_K=0 treated by continuity, by concavity on [0,1].

On the other hand the locked-coordinate update gives
 t_j(k+1)>=t_j(k)(1+eta d_j/2).
Since eta d_j/2<=1, log(1+eta d_j/2)>=eta d_j/4. Every covered datum is active in at least one locked unit, and |c_i-p_i|>=1. Consequently

 S_K<=sum_j sum_{k<K} d_j(k)
     <=(4/eta) sum_locked log[t_j(K)/t_j(0)]
     <=(4/eta) sum_locked log[sqrt(2N_K)/t_j(0)].        (9)

Combining the initial O(K) bound with (9) first gives S_K=O(log K). In (8) use S_K log(K/S_K)<=S_K log K+1 (because -x log x<=1 for x>=0). This improves N_K to O(log^2(K+2)). Substituting this into (9) gives S_K=O(log log(K+e^e)), and one more use of (8) gives (5). All these estimates are finite-iteration inequalities and require no assumption about loss descent or masks.

If any covered datum has margin <=M, then R_k>=omega_min/(1+exp M), where omega_min is the least positive training weight for the fixed epsilon. Counting such times gives the claim. If there is at most one positive output coefficient, the positive-logit region is convex: a single positive affine ReLU must strictly exceed the sum of negative affine ReLUs, equivalently its underlying affine form exceeds that convex nonnegative sum. Hence, with epsilon>0, f(h,0)>0 and f(h,L)>0 imply f(h,1)>0, a covered wrong-label point. If f(h,L)<=0 but (h,L) is covered, that is itself a covered bad margin. Here h=ceil(L/2). The number of steps with positive probe and covered right-end anchor is therefore bounded by 2S_K/omega_min. This applies to the mixed-sign width-two case, without requiring all data to be covered.

A useful loss consequence is
 (1/K) sum_{k<K} L_epsilon(theta_k)
  - (log 2)/K sum_{k<K} sum_{i uncovered at k} omega_i ->0.       (10)
For positive margins, omega_i ell(z_i)<=2 beta_i. For nonpositive covered margins, ell(z_i)<=log 2+|z_i| and beta_i>=omega_i/2. The bound |f(x_i)|<=B N_k/2 follows from the arithmetic-geometric mean inequality applied to each unit. Thus the total covered loss at step k is <=C_B(1+N_k)R_k. Summing, bounding N_k uniformly for k<=K by (5), and using S_K in (5) proves (10), with cumulative covered loss O(log K (log log K)^2). This is a time-average statement, not pointwise loss convergence.

For width two with exactly one positive and one negative output sign on a sign-locked trajectory, a positive probe and right-anchor coverage can thus occur only O(log log K) times through horizon K. On any measurable initialization event satisfying the theorem and the sign condition, dominated convergence yields that the Cesaro mean of the probabilities of their conjunction, restricted to that event, tends to zero. The fixed-time selection probability is NOT thereby determined.

## 3. Any eventually sign-stable unbounded neuron eventually enters the cone

**Theorem 3.** Retain the step restriction of Theorem 1. For a single neuron whose output coefficient is eventually of a fixed nonzero sign, if its parameter norm is unbounded, it enters C_s in finite time, regardless of the behavior of the other neurons. Thus (3) is also an eventual property of every unbounded sign-stable unit, not just a special Gaussian initialization assumption.

Proof. Reset to the time when the sign is fixed, use signed variables as in (2). The lower imbalance inequality gives I_k>=min(I_0,0) for every k. Therefore A_k<=||b_k||+sqrt(max(-I_0,0)). The coordinate t is nondecreasing and
 ||b_k-b_0||<=B_0(t_k-t_0),
where B_0=2L<B because ||g||<=B_0 d. If t_k were bounded this would bound b and A, contrary to the hypothesis. Hence t_k->+infinity, ||b_k||<=B_0 t_k+C, and A_k<=B_0 t_k+C' eventually. In particular ||b_k||<=B t_k for large k. Summing the upper imbalance identity gives
 I_K<=I_0+eta B^2 sum_{k<K} A_k (t_{k+1}-t_k).
Using A_k<=B_0 t_k+C' on the positive t tail, and sum t_k (t_{k+1}-t_k)<=(t_K^2-t_start^2)/2, yields
 limsup I_K/t_K^2<=eta B^2 B_0/2<1/8.
The constant lower imbalance bound gives I_K>=-B^2 t_K^2 eventually. Thus all inequalities (3) hold on a tail. Theorem 1 then applies.

A complementary consequence: a bounded neuron with eventual fixed nonzero sign has convergent parameters even if the rest of the network is unbounded. Bounded t gives sum A_k d_k<infinity and hence summable hidden-weight increments. If sum d_k<infinity the boundedness of b gives summable output increments. Otherwise A_k->0: |A_{k+1}-A_k|<=C d_k for a constant C, and any excursion from A>=r>0 down to below r/2 uses cumulative d at least r/(2C) while A>=r/2, consuming at least r^2/(4C) of the finite sum A_k d_k. If it never returns below r/2 the infinite remaining d sum contradicts the same finiteness. This excludes infinitely many excursions for every r>0. This argument allows gate switches and does not assert that bounded nondead limits have positive-measure basins.

Theorem 2 consequently applies on a tail if every unbounded neuron is eventually sign stable and all other neurons are eventually train-dead. It does not automatically include bounded live units outside the cones; infinite output-sign changes of an unbounded unit remain a separate issue.

## 4. Actual active-loss convergence when the masks eventually fix

**Theorem 4.** Under the trajectory hypotheses of Theorem 2, suppose all training masks become constant on a tail. Let J be the set of training data with at least one active unit in that tail mask, and E_k=sum_{i in J} omega_i ell(z_i(k)). Then, if J is nonempty,

 E_k=O(1/k),     z_i(k)->+infinity for all i in J.       (11)

The loss on the remaining data is exactly (1-sum_{i in J}omega_i) log 2. If J is empty the network is frozen. In particular, with full eventual coverage the loss tends to zero. In the width-two mixed-sign case (or any sign pattern with at most one positive coefficient), if the right-end anchor (h,L) belongs to J at positive diversity, the probe logit is eventually nonpositive.

Proof. On the fixed mask, the actual update equals gradient descent on the smooth analytic extension of E. The masks are linear inequalities in hidden coordinates; even if an endpoint is on a tie, the straight segment between successive iterates in a fixed mask stays in its closure. The extension is sufficient for the following estimates in any case. Frozen units do not enter the derivatives. Each extended margin z_i has gradient norm <=B sqrt(N) and Hessian operator norm <=B, the latter from its separate bilinear blocks. Write R=sum_{i in J} beta_i<=E. Then ||grad E||<=B sqrt(N) R. For the step segment its parameter norm is <=2 sqrt(N), using eta B<=1. Its margins change by at most 2eta B^2 N R. If

 16 eta B^2 (1+N) E <=1,                                (12)

this change is <=1. The function log(1/(1+exp z)) is 1-Lipschitz, so along the segment each beta_i is at most e times its starting value. The Hessian norm of E on this segment is at most e R(4B^2 N+B)<=16B^2 (1+N) E<=1/eta. Taylor's integral formula gives
 E_{k+1}<=E_k-eta ||grad E_k||^2/2.

To bound the gradient from below, choose the parameter direction consisting of hidden directions s_j v in the locked units, zero elsewhere, with output components zero. Its norm is at most sqrt(2m). Its scalar product with the negative gradient is sum_j A_j d_j>=a_min R, where a_min=min_locked t_j(0)/2>0. In particular ||grad E||>=a_min R/sqrt(2m). When E<omega_min log 2, every covered margin is positive, and R>=E/2. Under these two smallness conditions we therefore have
 E_{k+1}<=E_k-c E_k^2,  c=eta a_min^2/(16m)>0.          (13)

It remains to show the smallness conditions can be reached and maintained, rather than assume them. Equations (5) and (9) imply that for every sufficiently large integer K there exists k0 in [K,2K) with R_{k0}<=C log log(2K+e^e)/K. At sufficiently large K this is <omega_min/2, so every margin in J is positive and E_{k0}<=2 R_{k0}. Independently the norm bound (5) holds along the whole trajectory. Choose K large enough that (12) holds at k0 and the following bootstrap works. As long as the conditions hold, (13) gives
 E_k<=min(E_{k0}, 1/[1/E_{k0}+c(k-k0)]),
since E_k>0 for nonempty J and all finite parameters. For k0<=k<=2k0 this bound times 16eta B^2(1+N_k) tends uniformly to zero as K->infinity, using E_{k0}=O(log log K/K) and (5). For k>2k0 it is bounded by 16eta B^2(1+N_k)*2/(ck), also uniformly tending to zero as K->infinity. The condition E<omega_min log2 is preserved by (13). Induction therefore maintains both conditions at every step k>=k0. This proves (11); each positive-weight loss tends to zero, forcing its margin to +infinity. For the probe conclusion, the covered right anchor is eventually strictly positive; if the probe were positive, convexity of the positive-logit region would make the negative anchor (h,1) strictly positive, hence covered and wrong, contradicting eventual correct classification on J. This proof does not presume eventual mask fixation for the original Gaussian law.

## 5. Replay, related work, and open obligation

The companion verify_o8_sign_lock.py checks 2400 rational cone updates, imbalance identities and quadratic-term absorption inequalities, together with 1200 full-network radial identities. It samples arbitrary nonnegative rational residual weights of total at most one, so these finite checks do not require approximate logistic evaluation. Its execution receipt records the actual result. The analytic proof, not the finite checks, establishes the cone and rates for all admissible trajectories. The Gaussian probability (4) is an exact spherical integral; decimals in the script are display approximations.

For context, Chatterji, Long and Bartlett (JMLR 22, 2021, https://www.jmlr.org/papers/v22/20-1372.html) prove interpolation results for smoothed ReLU networks with fixed output weights. Those hypotheses do not apply directly to this trainable-output, nonsmoothed, unbounded Gaussian setting. The argument above uses the signed separator and exact simultaneous discrete update instead. No claim of exhaustive literature priority, Lean proof, or external peer review.

Current status: zero diversity already has the finite-decision candidate theorem. At positive diversity we now have a rigorous nonzero-probability sign-lock region, logarithmic active-error counts and actual convergence conditional on eventual fixed masks. The original fixed-time probability still requires control of recurrent mask switching, uncovered samples, and initialization outside the cone (especially infinitely changing output signs). Neither the time-average result nor the fixed-mask theorem establishes the general O8 limit. No public issue or unrelated branch has been modified.
