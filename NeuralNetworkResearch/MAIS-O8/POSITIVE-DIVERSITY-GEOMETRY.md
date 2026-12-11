# O8 positive diversity: exact width-two obstruction and sharp rare-diversity loss gap

Independent AI-assisted continuation, 2026-12-11. Original [MAIS-O8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md), [A8 Problem 5.1/5.6](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex#L268). This supplements [ZERO-DIVERSITY-FINITE-DECISION.md](ZERO-DIVERSITY-FINITE-DECISION.md). Its already archived zero-diversity verifier and receipt were recovered and the executed local Git blob matches the remote blob 9dd5fe94ae3169a02928539050895f236420c848. The monotonicity and prior O82/O83 work remain credited as in that note.

The main new result is an exact finite-width geometric restriction on proxy selection under positive diversity. Width two admits no strictly correct classifier of all the training states with a positive probe; width three does. We determine the exact weighted training misclassification frontier at width two by a rational two-dimensional arrangement, derive a sharp mixed-sign rare-diversity loss asymptotic from a much smaller finite rational formula, and give a new absorbing one-step basin and a fixed-step non-descent obstruction. These results concern the original architecture and exact discrete update, but do NOT establish the general positive-diversity time-limit existence or its unconditional value. No Lean or external referee verification.

## 1. Model and a sharp width threshold

Let L>=4, h=ceil(L/2), x(p,c)=(1,p,c), probe (h,0), and train on all c=1,...,L, p=0,...,L, p!=c, at positive diversity epsilon. The label is y=sign(c-p). Each state has weight
  omega_(p,c)=(1-epsilon)/L * 1_{c=L}+epsilon/L^2.
There are L^2 training states, L right-end states, and L(L-1)/2 negatives. The total negative weight is
  Wminus=epsilon(L-1)/(2L).
Write ell(t)=log(1+exp(-t)) and L_epsilon=sum omega ell(y f).

**Theorem 1.** At width m<=2, any network strictly classifying all training states correctly has f(h,0)<=0. Width three is sufficient to have all training margins strictly positive and f(h,0)>0, for every L>=4.

Proof. If both output coefficients are nonnegative or both are nonpositive (including zero coefficients), a network cannot strictly classify both training labels. Otherwise absorb the absolute coefficients into the input weights by positive homogeneity, giving f=P_+-N_+ for affine P,N. For all real P,N,
  f>0 iff P>0 and P-N>0,
  f<0 iff N>0 and P-N<0.
In particular every strict prediction has the sign of the single affine function W=P-N. The negative training point (h,1) is a convex combination of the probe (h,0) and the positive training point (h,L). If the probe and the latter were positive, W would be positive at (h,1), contradicting its strict negative classification. At width three use
  f(p,c)=[c-p]_+-[p-c]_+ + K[1/2-c]_+.
All training logits are c-p, but the probe logit is -h+K/2>0 for K>2h. This third unit is train-dead, a genuine permissible architecture feature; no assertion is made that gradient descent from a random initialization selects the example. This proves the sharp minimal width.

In fact with at most one positive-output neuron (and any number of negative-output neurons), the positive region is convex. Indeed at a positive logit the positive neuron's affine form P is positive, and the inequality for positivity is P>sum_j [N_j]_+, a convex function on the right. This also yields the anchor obstruction in that class.

Consequence for the actual O8 iteration at width two: the indicator of a positive probe is zero whenever all training margins are strictly positive. In particular on the event of trajectories with L_epsilon(theta_k)->0, the probe-positive indicator is eventually zero, since all training weights are strictly positive. Thus
  limsup_k q_epsilon(k;2,sigma,L,eta)
       <= Pr(L_epsilon(theta_k) does NOT tend to zero).
On any positive-probability event of training loss tending to zero, the conditional probe-positive probability tends to zero by dominated convergence. This is not a statement of unconditional convergence, and a nonpositive logit is not necessarily strictly negative.

## 2. Exact weighted classification frontier at width two

Count ties as errors (a correct training prediction requires y f>0). Among width-two networks with strictly positive probe, the minimum weighted error equals the corresponding constrained AFFINE classification minimum. For a mixed-sign network its W=P-N is positive at the probe and correctly classifies every point that the network strictly classifies. For an all-nonnegative network the constant positive affine classifier is no worse. An all-nonpositive network cannot have a positive probe. Conversely every affine classifier W is exactly realizable by two ReLUs W_+-(-W)_+.

Normalize the affine probe value to one and write W(p,c)=1+B(p-h)+C c. For each training state its zero line in (B,C) space is
  C=(-1-(p-h)B)/c.
All lines have rational coefficients. Enumerate all intersections of nonparallel lines' B coordinates. On each open interval between those finitely many B values (including both unbounded intervals), choose one rational B. Sort the C thresholds and examine all intervals between them. Every open sign chamber is represented; a point lying on one or more threshold lines may be perturbed into an open chamber without losing any already strictly correct predictions or positivity at the probe. Thus ties do not lower the optimum. For each sign pattern count r errors at c=L and s errors over the entire training support. Keep only nondominated pairs (r,s). Then the exact classification-error floor is
  E_L(epsilon)=min_(r,s) [(1-epsilon)r/L + epsilon s/L^2].        (1)
The algorithm is finite rational arithmetic for any integer L, not a numerical optimization. This is an exact classification-error frontier, not an equality claim about logistic loss. It implies the pathwise lower bound
  f(h,0)>0 => L_epsilon >= log(2) E_L(epsilon).
For instance the exact computed pairs are:
  L=4:  (0,1)
  L=8:  (0,8)
  L=16: (0,46), (1,44), (2,42).
In particular for L=16 the optimal error floor is the minimum of 46 epsilon/256 and 2(1-epsilon)/16+42 epsilon/256, with the change at epsilon=8/9. The middle pair lies on the common segment. These numbers are exhaustively enumerated by verify_o8_positive_geometry.py, with independent direct evaluation of the winning rational sign patterns.

## 3. Sharp mixed-sign rare-diversity loss asymptotic

This section is about the static infimum of training loss compatible with a positive probe and exactly one positive and one negative output coefficient at width two. Denote it by I_L(epsilon). The mixed-sign restriction is essential. Two nonnegative neurons can leave every negative training example at zero, so the final all-sign infimum has a different small-epsilon order.

Define the auxiliary hinge cost, over mixed-sign f=P_+-N_+ satisfying f(h,0)>0 and f(p,L)>=1 for all p<L,
  H(f)=sum_(c<L,p!=c) [-y f(p,c)]_+.
Let gamma_L be its infimum. We compute it exactly using two nonnegative scalar slopes.

Put d=L-1-h and, for each negative training point p>c>=1, write
  t=c/L,
  l=p-h+h c/L,
  r=h-p+d c/L.
Thus l+r=(L-1)c/L>0. Set
  A_L={0} union { t/(-l): negative training point with l<0 },
  B_L={0} union { t/(-r): negative training point with r<0 }.

**Theorem 2.** The exact finite formula is
  gamma_L=min_(a in A_L,b in B_L)
             sum_(p>c>=1) max(0,min(t+a l,t+b r)).              (2)
Moreover gamma_L>0.

Proof. Put W=P-N. The identity
  [f]_+=max(0,min(P,W))
holds everywhere, and the anchor constraints force P,W both positive at (h,0) and both at least one at (0,L),(L-1,L). Every affine plane A with those constraints and p-slope a>=0 dominates the canonical plane t+a l throughout 0<=c<=L. Indeed the difference is
  A(h,0)(1-c/L)+(A(0,L)-1)c/L >=0.
If its p-slope is -b<=0, it similarly dominates t+b r, using the right endpoint instead of the left endpoint. Replacing P,W by their respective canonical planes can only lower the sum of positive outputs on negative points, a lower bound on H. If both planes are left planes, replace the smaller slope by zero: for l<0 the minimum still uses the larger slope; for l>=0 the minimum can only decrease. The same holds for two right planes. Consequently the infimum of the two-slope expression over a,b>=0 is a lower bound on every feasible H.

Conversely choose P=t+a l, W=t+b r, N=P-W, and add the same positive slack delta to P,W (leaving N unchanged). The probe value equals delta>0. Both affine planes are at least one at the right-end training points, so f>=1 there. Every positive label has p<=c-1, hence r>= (h+1)(1-c/L)>=0. Thus W>0 on all positive training points, and f cannot be negative there. For every negative training point its hinge penalty is exactly max(0,min(P,W)). Sending delta down to zero proves that the two-slope infimum equals gamma_L.

For finiteness, on a point with l<0 the other r is positive, so its summand is [t+a l]_+ independently of b; a point with r<0 behaves symmetrically. On l,r>=0 its summand is t+min(a l,b r), concave and nondecreasing in each slope. After the largest exterior breakpoint in a, all left-exterior terms vanish; reducing a to that breakpoint cannot increase any other term. If there is no such breakpoint use a=0. Similarly bound b. In each closed rectangle between successive exterior breakpoints the exterior terms are affine and the interior terms concave. A concave function on a rectangle attains a minimum at some vertex (apply its defining inequality to the convex combination of the four vertices). This proves (2), including the zero-slope and no-exterior cases. The negative point (h,1) has l,r>=0, contributing at least 1/L, so gamma_L>0.

**Theorem 3.** For fixed integer L>=4,
  lim_(epsilon downarrow 0) I_L(epsilon) / [epsilon log(1/epsilon)]
    = gamma_L/L^2.                                             (3)
The limit is along positive rational epsilon if desired.

Proof of upper bound. For any fixed feasible hinge competitor f, scale its affine forms by t0=log(1/epsilon). Its right-end losses are <=exp(-t0)=epsilon. The rare-example loss satisfies
  ell(t0 y f)<=t0[-y f]_+ + log 2.
The weights of these examples are epsilon/L^2. Therefore the limsup of the ratio is <=H(f)/L^2, and taking the infimum gives the desired upper bound.

For the lower bound choose networks with loss within epsilon^2 of I_L(epsilon), which is O_L(epsilon log(1/epsilon)) by the preceding upper bound using any fixed feasible competitor. Each right-end example has weight >=1/(2L) for epsilon<=1/2. Thus every right-end loss is O_L(epsilon log(1/epsilon)), and the minimum right-end logit M satisfies
  M>=log(1/epsilon)-O_L(log log(1/epsilon)+1).
This follows from ell(z)>=exp(-z)/2 for z>=0, and the losses tending to zero first guarantee positive z. Scale the network down by M>0. It is a feasible hinge competitor with positive probe, so H(f)>=M gamma_L by homogeneity. The rare logistic losses are bounded below by the hinge costs. Hence L_epsilon>=epsilon M gamma_L/L^2 and the ratio has the required liminf. The epsilon^2 near-optimality slack does not affect the limit.

Exact examples from (2):
  L=4: gamma=1/4, coefficient=1/64, slope pair (0,1).
  L=8: gamma=17/8, coefficient=17/512, slope pair (0,5).
  L=16: gamma=219/16, coefficient=219/4096, slope pair (0,9).
For L=4 the elementary lower bound from the single negative anchor already equals 1/4, and the displayed slope pair attains the hinge infimum. Thus this is not an asymptotic fit to simulations.

**Corollary (all output signs).** For sufficiently small positive epsilon, the static infimum of L_epsilon over ALL width-two networks with positive probe equals
  Wminus log 2 = epsilon(L-1)log(2)/(2L).                       (4)
Indeed an all-nonnegative network must pay at least log 2 on every negative example. The two positive units t0[c-p]_+ + [1/2-c]_+ attain that infimum as t0->infinity: every positive example is fitted, every negative logit is zero, and the probe is positive. Mixed-sign networks have strictly larger loss for sufficiently small epsilon by (3) and gamma_L>0. Nonpositive outputs are excluded by the probe condition. Equation (4) is an infimum, not a finite-parameter attaining solution. It does not describe training trajectories or imply sign-stable GD.

For any fixed rational epsilon and integer width one can also specify the exact static loss infimum at positive probe by finite real-algebraic elimination, without an integration problem. Fix output signs, absorb coefficient magnitudes, enumerate training and probe ReLU masks, and use effective affine coordinates z_j in each mask. The gate inequalities, f values and probe-positive condition are integer linear expressions in z. Let D clear the rational training-weight denominators and substitute positive variables T_jk=exp(z_jk). Linear inequalities of integer-coefficient expressions correspond to monomial inequalities; after clearing positive denominators they are polynomial. The quantity exp(D L_epsilon) is the product of (1+exp(-y_i f_i))^{D omega_i}, a rational Laurent polynomial in T, with positive integer exponents D omega_i. Its feasible values form a semialgebraic subset of [1,infinity). The smallest lower endpoint over the finitely many masks/signs is exactly exp(D times the static infimum), and can be computed by univariate algebraic root isolation after real quantifier elimination, including open endpoints. No full CAD was executed. For width>=3 the static infimum is zero from Theorem 1. This is only a static loss certificate, not a finite-algebraic encoding of arbitrarily long GD.

## 4. A new one-step absorbing basin at all step sizes

Use the actual simultaneous discrete update (equation (1) of the earlier note) with beta_i=omega_i/(1+exp(y_i f_i)). For any eta>0 define
  delta=1/[4(1+2L)], v=(0,-1,1), A=4(L+1)/eta.
Let B be the one-neuron initialization event
  -A-1 < a < -A,  max_coordinate |u-v| < delta.
It has positive Gaussian mass b=b(sigma,eta,L), the product of the four univariate Gaussian interval masses. It is disjoint from the train-dead event D because it is active on every positive training point and inactive on every negative training point. Its old preactivations differ from c-p by less than 1/4. This includes zero diversity, where every training point is positive.

Suppose all m neurons initially belong either to B or to D (initially train-dead). Every training logit is nonpositive on the positive labels and zero on the negative labels. For a B neuron its hidden-gradient driving vector is g=sum_positive beta_i x_i. Since beta_i>=omega_i/2 on these points, for every training input and the probe x,
  <g,x> >= Wplus/2 >= 1/4,
using nonnegative coordinates and the constant input coordinate one. After one update its gate value is at most L+1/4-eta A/4<0 on the entire training set and probe. Every D neuron is frozen already. Hence the whole network freezes after one step; only the initially train-dead units can contribute at the probe.

Let D,D0 also denote their Gaussian probabilities as in the earlier note (D0 is train-dead AND probe-dead). On the union B or D, the train-dead readouts remain independent centered Gaussians conditional on their hidden weights and categories; the B units have zero final contributions. Their conditional sum is either a nondegenerate centered Gaussian or identically zero. Consequently, for EVERY k>=1, and for every epsilon in [0,1],
  ((D+b)^m-(D0+b)^m)/2 <= q_epsilon(k)
     <= 1-((D+b)^m+(D0+b)^m)/2.                              (5)
This strictly improves both earlier all-initially-dead bounds for m>=2 when b>0 and D>D0. At m=1 only the upper bound improves strictly; the lower bound is unchanged. For m>=2 there is positive probability of a permanently positive probe after a genuine nonzero training update, by choosing at least one B unit and at least one train-dead/probe-active D unit with positive sum. The event still fails to interpolate the training data; it is not evidence of successful-training misgeneralization. The bound can be extremely small for small eta.

## 5. Why a uniform small-step descent assumption cannot close the mixed-label problem

At positive diversity put Wminus=epsilon(L-1)/(2L)>0 and S_y=1-2Wminus>0. For any eta>0 and any width choose one initial neuron with a=0,u=(M,0,0), all other neurons strictly train-dead. All training logits are zero, all gates of the first neuron are strictly positive. Its output coefficient after one step is eta M S_y/2 and the hidden vector is unchanged. Thus all new training logits equal eta M^2 S_y/2, and the new loss is at least Wminus eta M^2 S_y/2. By taking M large this exceeds the initial log 2 by an arbitrarily large amount. All gates at initialization are strict, so continuity of the one-step loss supplies a nonempty open Gaussian-positive-measure neighborhood with the same strict loss increase. This holds for every sigma>0, every eta>0, however small, and every positive epsilon. It disproves any assertion that a fixed step chosen independently of the unbounded Gaussian realization ensures monotone loss on almost every initial trajectory. It does not disprove eventual descent, convergence, or a high-probability initialization-dependent bound.

## 6. Further constraints on asymptotic mask arguments

Write v=(0,-1,1) and g_j(k)=sum_active beta_i y_i x_i. Then
  <g_j(k),v>=sum_active beta_i |c_i-p_i| >= sum_active beta_i.
A neuron once train-dead is permanently frozen, irrespective of other neurons.

If the full trajectory is bounded and every surviving neuron has eventually constant nonzero sign of its output coefficient (not necessarily bounded away from zero), then its signed v-projection of u is monotone. Boundedness gives a positive uniform lower bound on every beta_i. A surviving neuron has at least one active gate each step, so summing the projection increments proves sum_k |a_j(k)|<infinity. Its output tends to zero and its hidden vector converges by absolute summability of the updates. Frozen units are constant. Thus the whole trajectory converges in parameters, even without assuming mask stabilization. The previous note excludes a nonempty eventual fixed mask almost surely; infinitely switching boundary convergence is not excluded by this argument.

Also, a surviving neuron with eventual fixed sign a_j cannot remain forever active only on matching-label training inputs and have unbounded parameters. In this case |a_j| is nondecreasing and its hidden increments are positive combinations of the input vectors with coefficient eta |a_j| beta_i. Every train-train dot product is >=1. If the sum of these coefficients diverged, every training gate would eventually become positive, contradicting the absence of opposing-label activations. Hence the sum is finite, u is bounded and convergent, and the |a_j| increments are summable because it is bounded below by its positive starting magnitude on the tail. This proves the assertion. In a successful width-two trajectory with eventual fixed output signs, each sign's sole neuron must supply diverging matching-label scores. Consequently both neurons have opposing-label activations arbitrarily late: an assumption of permanent pure-class activation masks would omit all such successful trajectories.

## 7. Current O8 ledger and replay

- Zero diversity: almost-sure finite-decision candidate proof and certified numerical method from the previous note; original verifier and actual receipt confirmed present on this branch.
- Positive diversity: sharp width threshold, exact weighted classification-error frontier, exact mixed-sign small-diversity loss coefficient, and all-sign sharp loss infimum for sufficiently small epsilon. In width two, loss-to-zero trajectories contribute no limiting positive probe mass.
- Positive diversity dynamics: explicit one-update absorbing basins, strict positive and negative probability bounds, impossibility of uniform global fixed-step descent, and restrictions on bounded sign-stable and permanently pure-label masks.
- Remaining original O8 obligation: almost-sure/measure-level classification of the other trajectories at positive epsilon, including potentially unbounded paths, output-sign changes, and infinitely switching masks; existence and computation of the unconditional positive-diversity limit are NOT proved. In particular do not relabel the static loss infimum or conditional successful-training result as the original selection probability.

The new script verify_o8_positive_geometry.py exhaustively enumerates the rational line arrangement for L=4,8,16 and the finite formula (2), directly checks the optimal witnesses and hinge costs, checks integer sign identities, width-three witnesses and rational constants for the absorbing basin and non-descent examples. These tests support the exact computations; the universal theorems are classical proofs. No end-to-end Lean, external review, or public issue submission is claimed. Other branches unchanged.
