# O8: tilted probe barrier and a positive-measure basin of infinite gate switching

Independent AI-assisted continuation, 2026-12-11. Parent be1e417a5f94c4419b2826590ce90b7db3b39d1a. Original [MAIS-O8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md), A8 Problem 5.1/5.6. Use the original full-batch, fixed-step, unsmoothed ReLU iteration and Gaussian initialization, as specified in [ZERO-DIVERSITY-FINITE-DECISION.md](ZERO-DIVERSITY-FINITE-DECISION.md). This note builds on the invariant cone and residual budget in [BOUNDED-OFFSETS-AND-DIAGONAL.md](BOUNDED-OFFSETS-AND-DIAGONAL.md), and the reversal bound in [SQUARE-GRADIENT-REVERSAL-BUDGET.md](SQUARE-GRADIENT-REVERSAL-BUDGET.md).

New results: (1) unconditional-in-the-mask probe asymptotics for trajectories whose unbounded neurons eventually stabilize their output signs, without assuming convergence or summability of any residual, now including L=4; (2) a positive Gaussian measure basin of genuinely unbounded original Logistic GD with infinitely switching gates and nonconvergent active residual, but a finite-time-stable probe verdict; (3) exact contribution of this basin to the selection probability; (4) a width-two classification on the active-residual-vanishing event that does not assume signs stabilize. This changes the proposed strategy: active residual square summability is FALSE even after removing finite-freezing trajectories, and one must analyze the genuine persistent-switching class instead of assuming it away. The original positive-diversity unconditional limit remains open. No Lean or independent referee review.

## 1. Setup and eventual cone properties

Fix epsilon>0, L>=4, h=ceil(L/2), B=2L+1, v=(0,-1,1), x*=(1,h,0). The data consist of x_i=(1,p_i,c_i) with 1<=c_i<=L, 0<=p_i<=L, p_i!=c_i, labels y_i=sign(c_i-p_i) and weights omega_i=(1-epsilon) 1_{c_i=L}/L+epsilon/L^2. Let beta_i=omega_i/(1+exp(y_i f(x_i))). The update of each unit is
 a'=a+eta u.g, u'=u+eta a g, g=sum_{i:u.x_i>0} beta_i y_i x_i.
All train-train and train-probe inner products are >=1. For d=v.g we have 0<=d<=L, |g_0|<=d, ||g||<=B, ||g||<=B d. The actual residuals depend on all units. No assumption is made about how their masks change.

We use the previously proved invariant cone, valid for eta<=1/(8B^3): with fixed sign s, A=s a, b=s u, t=v.b, I=||b||^2-A^2, its constraints are
 A>0, t>0, ||b||<=B t, -B^2 t^2<=I<=t^2/8.                 (1)
In particular t'=t+eta A d, A>=t/2, A<=(3/2)B t and ||b||^2<=(4/3) A^2. The previous eventual-entry theorem puts every unbounded, eventual-sign-stable unit into (1) at some finite time, and t->infinity for it. On that tail, since |g_0|<=d,
 |b_0(k)|<=t(k)+C
for a finite C. Hence for each such unit, eventually
 |b_0|<=(1+1/(16h))t.                                    (2)
This additional condition is preserved forward whenever the sign is locked, because |Delta b_0|<=Delta t. In the following asymptotic proofs we reset to a tail on which all selected unbounded units obey (1) and (2). They have their original, possibly very unequal, growth rates. There is no assumption that the normalized directions converge.

For the probe theorem take the explicit, conservative step restriction
 0<eta<=1/(512 B^3).                                     (3)
This is smaller than the preceding cone bound by a factor 64. It is a sufficient bound, not a necessary or sharp threshold. In particular it is within the small-step regime of A8. The persistent-switching construction in Section 5 only needs the earlier larger bound, but its probe conclusion uses (3).

## 2. Scaled comparison fixes the missing L=4 case

Let n=(1,h,1), a negatively labeled training point for EVERY L>=4, and write omega=omega_n=epsilon/L^2>0. For each positive-label training x=(1,p,c) and also for x=n, put lambda_x=(p+c)/h. Then
 1/h<=lambda_x<=4,
 x-lambda_x x*=(1-lambda_x)e_0+c v.                      (4)
Thus, for any signed b satisfying (2),
 b.(x-lambda_x x*) >= (5/16)lambda_x t.                 (5)
Proof: put e=1/(16h). The left side divided by t is at least c-(1+e)|1-lambda_x|. For positive data with lambda_x<=1, this is >=lambda_x-e>=15lambda_x/16. For lambda_x>=1 use p<=c-1 and h>=2 to get c>=lambda_x+1/2. The lower bound is >=3/2-e(lambda_x-1)>=45/32>5lambda_x/16 since lambda_x<=4. For n, lambda_n=1+1/h, and 1-(1+e)/h>=31/64>=5lambda_n/16. All constants are explicit. This proves (5).

For a sign-aligned unit the contribution at x is at least lambda_x times its probe contribution, since its signed hidden weight b has positive inner product with x-lambda_x x*. This follows separately for positive and negative readouts by ReLU monotonicity and homogeneity. In particular, if all unbounded units eventually fix signs and the remainder is bounded, (5) already implies loss-to-zero forces the probe to minus infinity, including L=4. The next sections remove even the loss-to-zero assumption.

We use w=u.x* for the actual (not signed) probe gate. If a>0 and w>=-t/4, (5) implies
 u.x>=lambda_x t/16
at every positive training point AND n. If a<0 and w<=t/4, then b.x*=-w>=-t/4; consequently b.x>=lambda_x t/16 for all positive data, so all their actual gates u.x are strictly negative.

## 3. Negative unbounded units have a uniformly deep probe

**Lemma 1.** Under (3), any unbounded unit with eventually negative output sign satisfies, on a tail,
 u.x*>=rho t, rho=1/8.                                 (6)
This holds regardless of the other units and the training losses.

Proof. In the region w<=t/4, the preceding comparison excludes every positive-label activation. Every active gradient term is therefore from a negative-label sample. Its inner product x_i.x* = 1+h p_i is >=h(p_i-c_i). Because a=-A, the updates obey
 w'-w>=h(t'-t).
In the region w>t/4, use |w'-w|<=eta A B^2<=(3/2)eta B^3 t, and t'<= (1+2eta B^2)t. By (3),
 w'/t' >= [1/4-(3/2)eta B^3]/(1+2eta B^2)>1/8.
Hence w>=rho t is invariant under either type of step. If the unit never enters it on the late tail, every step is in the first region, so w_k>=w_start+h(t_k-t_start), which contradicts t_k->infinity and w_k<rho t_k. This proves (6). In particular the unit's contribution is <=-rho A t and tends to minus infinity. The subtle issue is whether positive unbounded units can compensate for it; the next proof excludes that possibility.

## 4. Global probe barrier without residual convergence or fixed masks

Let U be any fixed collection of unbounded, eventual-sign-stable units on a common tail; write F=f_U(x*) and f=f_U+f_other. First suppose there is at least one negative unit in U, and put
 T_- = sum_{j in U, a_j<0} A_j t_j.
Assume the remaining units' output on all training points and the probe is o(T_-). This holds in particular if all unbounded units eventually stabilize their signs and U is their collection, because the other units are then bounded. It also allows certain smaller unbounded oscillatory subnetworks. No regularity of the other units' gradients is needed.

**Theorem 2.** Under (3), in this situation there is an explicit constant
 c_* = omega rho/(512 B^3)>0
such that F<=-c_* T_- on a tail. In particular f(x*)->-infinity.

Proof. Call a positive unit near the probe if w>=-t/4. All negative units are included in the relevant collection, whether or not they are near in this terminology. Put
 T=T_-+sum_{j positive near} A_j t_j,
 P=sum_{j positive in U} A_j [w_j]_+,
 M=sum_{j negative in U} A_j w_j.
Then F=P-M, M>=rho T_- by Lemma 1, and T>=T_->infinity.

For each positive data point and n, sum (5) over the units. Each positive near unit contributes a gap of at least lambda_x A_j t_j/16 between its output at x and lambda_x times its probe output: when w>=0 this is immediate from (5), and otherwise the probe output is zero and the training gate is >=lambda_x t_j/16. Far positive units give a nonnegative gap. For a negative unit, w>=rho t and its gap is exactly
 A_j min(lambda_x w, b.(x-lambda_x x*))
 >=lambda_x rho A_j t_j.
Therefore the crucial inequality is
 f_U(x)>=lambda_x(F+T/16).                              (7)

We split according to the strip F>=-T/32. Within the strip, all positive training logits and the negative anchor logit are >=T/(32h) in the U subnetwork. The assumed o(T_-) offset is <=T/(64h) for large times. Consequently all positive-label residuals together obey
 R_+ = sum_{i:y_i>0} beta_i <= exp(-T/(64h)),
 and beta_n>=omega/2.                                   (8)
This shows that whenever the probe is competitive, the actual gradients are almost entirely supplied by the negative class. It is not a hypothesis of convergence of the global residual.

A positive far unit cannot become probe-active in a single update, since |Delta w|<=eta A B^2< t/4. For a positive near unit, n is active with gate >=t/16. The positive contributions to u.g and g.x* are bounded above by B^2 t R_+ and B^2 R_+, respectively. The negative anchor alone supplies at least omega t/32 to the subtractive term in u.g, and omega/2 to the subtractive term in g.x*. By (8), for all sufficiently late strip steps,
 A'<=A, w'<=w-eta A omega/4.
For an already positive probe gate, its contribution decreases by at least A min(w,eta A omega/4), which is >=mu A w for mu=eta omega/(8B), since w<=B||u||<=2B A and mu<1. A near gate already off remains off. Consequently
 P'<=(1-mu)P.                                          (9)

For an arbitrary locked unit A'<=A(1+2eta B)<=2A. Its change in probe contribution in absolute value is at most
 eta B^2 ||u||^2+2eta B^2 A^2 <=5 eta B^3 A t,            (10)
using ||u||^2<=4A^2/3 and A<=3Bt/2. For negative units the possible upward change of their (negative) contribution has the stronger bound in (10) multiplied by R_+: the only terms capable of decreasing either A or w are the positive-label gradient terms. More explicitly
 (A-A')_+<=eta B||u|| R_+, (w-w')_+<=eta A B^2 R_+,
 and A w-A'w'<=(A-A')_+ w+A'(w-w')_+.
All w,w' of negative U are positive by Lemma 1. Summing, in the strip
 F'-F<=-mu P+e_k, e_k=5eta B^3 T_- exp(-T/(64h)).        (11)
Since T>=T_->infinity, e_k=o(1). Outside the strip, far positive units still cannot activate at the probe, so (10) gives
 F'<=F+5eta B^3 T<-T/64,                                (12)
because 5/512<1/64.

To obtain a quantitative negative margin, use t'<=t(1+2eta B^2) and A'<=A(1+2eta B) to deduce T_-'<=(1+5eta B^2)T_-. By (3) the growth factor is less than 3/2. Put c_*=mu rho/(64 eta B^2)=omega rho/(512B^3), which is <=rho/4 and <=1/128. If F>=-2c_* T_-, then it is in the strip and P=F+M>=rho T_-/2. Thus, for Z=F+c_* T_-,
 Z'-Z<=-mu rho T_-/2+e_k+5c_*eta B^2 T_-
       <=-mu rho T_-/4                                  (13)
on a sufficiently late tail. If F<-2c_* T_- within the strip, (11) gives F'<=F+e_k<=-(3/2)c_*T_-<=-c_* T_-'. Outside the strip (12) also gives F'<=-c_* T_-'. These three cases show that the region Z<=0 is forward invariant on a late tail, and if Z>0 it must enter that region in finite time by (13) and T_->infinity. This proves the theorem. Adding the assumed o(T_-) probe offset does not affect divergence to minus infinity.

**Theorem 3 (positive unbounded subnetwork).** Under (3), suppose all U units are positive unbounded, eventual-sign-stable and the remainder's training output is bounded. Then all U probe gates are permanently inactive on a finite tail; in particular f_U(x*)=0 there.

Proof. The same relevant-set definitions now have T_-=M=0 and F=P>=0. When T>0 it is in the strip. On such steps T tends uniformly to infinity along the subsequence where it is nonzero, since it is a sum containing at least one of finitely many A_j t_j all tending to infinity. The bounded training offset is then at most T/(64h), so (7)-(9) hold on those steps. If T=0 all positive units are far and cannot activate the probe at the next step. On all sufficiently late steps a unit with nonpositive w cannot turn on: far gates cannot turn on by the step bound, and near gates move downward by (9)'s gate estimate. A unit with positive w must be near, and w decreases by at least eta omega A/4 each such step, with A>=t/2 bounded away from zero. It therefore reaches a nonpositive value at finite time. This proves the theorem.

Both theorems handle endlessly switching actual masks, possibly wildly different growth scales, and arbitrary bounded remaining units. In particular if all unbounded units are eventually sign stable, the negative-unbounded class is fully classified as an eventual negative probe, and the only possible persistent positive prediction when there are unbounded units comes from the bounded remainder of an all-positive-unbounded class. In the latter class it is literally the bounded remainder's probe, not merely an asymptotic approximation. These conclusions do not claim that the remaining bounded contribution always has a sign limit.

## 5. A positive-measure class with genuine infinite switching

The proposed strategy of proving square summability of the covered residual after removing dead networks is impossible. The following is an actual-GD obstruction, not just a control sequence.

For positive diversity define the train-dead event D for a hidden Gaussian vector, and its subset D0 where the probe is dead as well; also denote their probabilities by D,D0. The spherical polygon formulas in ZERO-DIVERSITY-FINITE-DECISION.md give 0<D0<D. Define the scale-free one-unit event C:
 a>0, ||u||<a<4||u||, u_1<0, u_2>0, |u_0|<u_2.
Its probability is exactly
 b_live = [pi/4-arctan(1/4)-1/2+4/17]/(8 pi)
        = 0.01097029629... .                            (14)
Indeed the hidden directions are independent of the ratio a/||u||, by Gaussian isotropy. In the (u0,u2) plane the positive-u2 wedge with |u0|<u2 has probability 1/4, and the independent u1<0 halves it. The angle phi from the positive a axis has density 2 sin^2(phi)/pi on [0,pi], and the ratio constraint gives arctan(1/4)<phi<pi/4. Integrating gives (14), independent of sigma.

A unit in C belongs to cone (1): t=u2-u1>0, ||u||^2<=2t^2, I<=0 and I>=-15||u||^2>=-30t^2>=-B^2t^2. Also |u0|<=t and the positive right-end anchor x^+=(1,0,L) is strictly active. The event is disjoint from D. We show that this anchor remains active forever even if the unit activates wrong-label samples.

**Lemma 4 (permanent positive anchor).** This part holds for eta<=1/(8B^3). A positive unit in (1) with |u0|<=t and u.x^+>0 preserves all of these properties at every step.

Proof. The bias bound is invariant because |Delta u0|<=Delta t. For any negative training x=(1,p,c), p>c>=1, put lambda=L/(p+c), kappa=lambda p>L/2. Then
 x^+-lambda x=(1-lambda)e0+kappa v,
 |1-lambda|/kappa=|p+c-L|/(Lp)<1/2.
Thus u.x^+-lambda u.x>=(L/4)t. If any negative gate is active, the anchor is at least (L/4)t before the step. Its absolute change is <=eta A B^2<=(3/2)eta B^3t<=3t/16, strictly smaller than (L/4)t. If no negative gate is active, the gradient is a nonnegative combination of positive inputs, whose inner products with x^+ are positive, so the anchor cannot decrease. Cone invariance was already proved. Induction establishes the assertion.

**Theorem 5 (infinite switching on a positive-measure original basin).** Initialize exactly one unit in C and all m-1 others in D, with arbitrary readouts of those other units. Under eta<=1/(8B^3) the active unit stays positive, never becomes train-dead, and its norm tends to infinity. There are infinitely many negative training activations, but their number of occurrence times up to K is O(log log K). In particular, for the covered residual
 R_act(k)=sum_{i with at least one active training gate} beta_i(k)
one has liminf R_act=0, limsup R_act>=omega/2, and sum_k R_act(k)^2=infinity. At least one training gate switches on and off infinitely often. This event has probability m b_live D^(m-1)>0 for every sigma>0. Here omega=epsilon/L^2.

Proof. The other units freeze. Lemma 4 ensures that x^+ remains active and A>=t(0)/2. If t were bounded, cone (1) would bound the whole active unit's parameters, so the anchor's residual would have a strictly positive lower bound. Its contribution to d is beta_{x^+} L, forcing t to increase by a positive constant at every step, a contradiction. Hence monotone t->infinity. Suppose after some time every negative gate were off. Then every hidden increment is a positive combination of positive training vectors. The divergence of t forces the total sum of those nonnegative coefficients to diverge, because their contributions to t are at most L times the coefficients. Since every negative training input has inner product at least one with each positive input, every negative preactivation would then tend to positive infinity. This contradiction proves infinitely many negative activation times. At every such time the training logit on a negative active point is strictly positive, and its beta is >=its weight/2>=omega/2. The earlier active-residual budget theorem applies because the unit is locked and the others are frozen: sum_{k<K} R_act(k)=O(log log K). This gives the liminf and the sparse time count; it also gives zero density of negative-active steps. The infinite negative-active times yield divergence of the square sum. There are finitely many negative gates, so at least one is active infinitely often and inactive infinitely often. All these are statements for the actual logistic update. Independence and disjointness of C,D give the exact event probability.

Under the stricter step (3), Theorem 3 shows that the live unbounded unit eventually contributes exactly zero at the probe. All other units' probe contributions are permanently frozen. Their output weights remain independent centered Gaussians conditional on the hidden vectors and the event D. Thus the conditional sum is symmetric and nondegenerate unless every one of the dead units is also probe-dead, in which case it is identically zero. This gives the following exact restricted limiting positive-probe probability:
 lim_{k->infinity} Pr(f_k(x*)>0 AND this basin)
   = m b_live [D^(m-1)-D0^(m-1)]/2.                    (15)
The proof uses pointwise eventual inactivity for each initialization and dominated convergence. For m=1 the expression is zero. For m>=2 it is strictly positive: there are positive-measure trajectories whose training never stops, whose norm diverges, and whose proxy prediction is eventually strictly positive due to a frozen probe-only component. This phenomenon is not a successful full fit of the training data.

For L=4,m=2, the entire basin has mass approximately 0.00561064623, and (15) is approximately 0.000296673694 (0.0296674 percentage points). These numbers are evaluations of exact Gaussian geometric formulas, not Monte Carlo frequencies. They are independent of sigma and positive epsilon under the sufficient step restriction. This event is disjoint from the prior all-D / one-update-freezing events: it has one positive live unit and never freezes. Therefore (15) may be added to the previous finite-freezing positive lower bound on liminf q. In particular a proof of the full selection map cannot simply exclude this set as a zero-measure pathology.

## 6. Width-two classification on the active-residual-vanishing event

**Proposition 6.** For m=2, epsilon>0 and step (3), outside the null finite-time coefficient-zero set, suppose R_act(k)->0. Then either the whole network freezes in finite time, or both units are unbounded, their output signs eventually fix and are opposite, and f_k(x*)->-infinity. No fixed-mask assumption is needed.

Proof. Eventually every covered datum has strictly positive margin, because any covered nonpositive margin contributes at least omega_min/2 to R_act. If the network ever becomes train-dead it freezes. Otherwise there is a live gate at each late time. If both output signs are positive, every covered datum must be positively labeled. All updates preserve positive signs and increase all hidden preactivations (each hidden increment is a nonnegative combination of training inputs). The negative-sign-only case is identical after using A=-a; since every covered label is negative, the actual hidden increments are again nonnegative combinations of training inputs. At every later step the same-sign condition is maintained. A persistent live gate therefore cannot become inactive. If some such unit grows without bound, the sum of its hidden increment coefficients must diverge: otherwise u is bounded, and A stays bounded as well because it has positive lower bound and |Delta A|<=C sum beta_i. Then the opposing-label gates would eventually activate by strictly positive train-train inner products, contradicting the positive margins. If all units remain bounded instead, the persistent covered gate has residual bounded below, also a contradiction. This excludes a same-sign state on the late tail. The argument also excludes exactly one remaining train-live unit, regardless of the sign of a frozen unit, since only the live sign contributes to training.

Thus both units remain live, and their signs must be opposite at every late time. At each nonfrozen step the output radial pairing is exactly
 sum_j a_j(a_j'-a_j)=eta sum_i beta_i y_i f(x_i)>0
because at least one covered datum has strictly positive margin and uncovered data have margin zero. Both signs cannot reverse simultaneously, since that would make the left side strictly negative. A change in opposite signs at width two requires exactly such a simultaneous reversal. Finite-time coefficient zeros are excluded by the absolute-continuity lemma. Hence both signs stabilize.

If both units were bounded then the persistent coverage would contradict R_act->0. If precisely one were unbounded, all opposing-label training margins would be bounded above by the output of the bounded unit. So no opposing-label datum could remain covered at arbitrarily late times. On the eventual fixed-sign tail the unbounded unit would be permanently active only on matching-label data, impossible by the same positive-input-increment argument just used. Thus both are unbounded and their signs are opposite. Theorem 2 gives divergence of the probe to minus infinity.

Consequently on the measurable event R_act->0 the positive-probe indicator converges almost surely at width two and equals the indicator of finite freezing with positive probe. On the complement Theorem 5 supplies a known positive-measure subclass with infinite switching but stable probe. No claim is made that the complement has zero measure or that its entire probability contribution is known.

**Proposition 7.** At any width, a bounded full trajectory with eventually nonnegative margins must freeze in finite time outside the same finite-time coefficient-zero null set. This does not need small eta or sign stability.

Proof. The exact total norm increment is
 N'-N=4eta sum_i beta_i z_i+eta^2 sum_j[(u_j.g_j)^2+a_j^2||g_j||^2].
On the assumed tail all terms are nonnegative. Boundedness implies sum_k sum_j a_j^2||g_j||^2<infinity. Any surviving unit (never train-dead) has at least one active gate at every step, and boundedness of all logits gives a uniform positive lower bound on v.g_j, hence on ||g_j||. Thus its output coefficient tends to zero. Discard units that freeze, after the finite time of the last such death. The surviving output coefficients' squared norm is nondecreasing because
 sum_j[(a_j')^2-a_j^2]=2eta sum_i beta_i z_i+eta^2 sum_j(u_j.g_j)^2>=0.
Frozen units have zero training contributions and zero updates, so this identity holds for the survivors alone. Their squared norm is strictly positive at the finite start of the tail if any survivor exists, yet must tend to zero. Contradiction. In particular every bounded nonfreezing trajectory has negative training margins at arbitrarily late times.

## 7. Verification and remaining O8 obligation

The companion verify_tilted_probe.py was actually run locally. It checks 45,811 exact tilted comparison inequalities for L=4..64, 1,920 rational locked-unit updates with 982 negative-depth checks, 279 strip and 361 outside-strip inequalities, and 400 live-cone anchor invariance checks. Controlled rational residual values test the deterministic inequalities, not the actual infinite Logistic trajectories. Theorems 2,3,5,6,7 above have classical proofs, and the positive-measure infinite-switching conclusion follows from the actual Logistic bounds, not from numerical trajectories. No Lean, independent human verification or exhaustive priority search.

The prior zero-diversity finite-decision theorem is unchanged. At positive diversity, the new probe barrier eliminates the need to prove eventual mask stability or residual decay for all trajectories with sign-stable unbounded units and a negative unbounded unit, and strips off all positive unbounded contributions in the complementary sign-stable class. Remaining obligations for the original O8 are: control of unbounded infinitely reversing units not negligible relative to the negative locked mass; sign behavior of the bounded remainder when only positive unbounded units remain; fully bounded nonfreezing trajectories with repeated mistakes; and effective probability evaluation for the still-unclassified initialization space. The full fixed-time probability limit and its value remain unresolved. In particular (15) is an exact contribution of a specified positive-measure basin, not the full O8 selection law. No public issue or unrelated branch was modified.
