# O8: readout dominance, mixed-sign basin classification, and explicit Gaussian mass

Independent AI-assisted continuation, 2026-12-11. Parent 96a25e1ccbfd1f9d85103700329c3492ccd99de8. Original [MAIS-O8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md), A8 Problem 5.1/5.6. This builds on [TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md), [BOUNDED-OFFSETS-AND-DIAGONAL.md](BOUNDED-OFFSETS-AND-DIAGONAL.md), and the original zero-diversity analysis. The actual full-batch simultaneous discrete ReLU rule is retained. New results: a direction-independent readout-dominance invariant, a pointwise probe-verdict classification for the entire corresponding mixed-sign basin (allowing infinitely switching masks), its exact Gaussian mass, and a further sub-basin with an exactly evaluated limiting selection-probability contribution. These do not establish the unrestricted positive-diversity limit.

## 1. Direction-independent permanent readout-sign stability

Fix L>=4, B=2L+1, v=(0,-1,1), and 0<eta<=1/(512 B^3). Let delta=eta B^3. For one neuron, the actual update is

 a'=a+eta u.g, u'=u+eta a g,
 g=sum_{i:u.x_i>0} beta_i y_i x_i,
 beta_i=omega_i/(1+exp(y_i f(x_i))).

The original signed input vectors imply d=v.g>=0, ||g||<=B d, ||g||<=B, ||g||^2<=B^2 d, and |g_0|<=d. Only these inequalities are used below. Thus all other neurons, and all masks, can evolve arbitrarily subject to the actual rule.

**Theorem 1.** Suppose initially a_0!=0 and

 ||u_0||^2 <= (1-16 delta) a_0^2.                       (1)

Then a_k has its initial strict sign at every step, and

 |a_k| >= sqrt(8 delta) |a_0|                           (2)

for every k. In particular this applies to a bounded or unbounded neuron regardless of its initial hidden direction, without requiring membership in the earlier sign-lock cone.

Proof. Fix the initial sign s and use A=s a, b=s u, t=v.b, I=||b||^2-A^2. Put A0=|a_0|. Work inductively on the same-sign prefix, so A>0 there and

 A'=A+eta b.g, b'=b+eta A g,
 t'-t=eta A d,
 I'-I=eta^2(A^2||g||^2-(b.g)^2).

Cauchy--Schwarz gives I'>=(1-eta^2||g||^2)I, so I>=-A0^2 throughout the prefix. Write D=t-t0>=0. The signed separator projection is monotone, and

 ||b||<=||b0||+BD<=A0+BD,
 A<=||b||+A0<=2A0+BD.

Summing the upper imbalance increment and using
 sum_{j<k} D_j (D_(j+1)-D_j) <= D_k^2/2
gives

 I<=I0+eta B^2(2A0 D+B D^2/2).                         (3)

Also t0>=-sqrt(2)||b0||>=-3A0/2.

If t<=2A0, then D<=7A0/2. Using B>=9,

 I <= -16 delta A0^2 + delta(7/B+49/8)A0^2
   <= -8 delta A0^2.

Thus A^2>=||b||^2+8 delta A0^2 and A>=sqrt(8 delta)A0. Since eta B<1, the next A remains positive.

If t>2A0, then D<=7t/4, and hence ||b||<=2B t. Dropping the nonpositive I0 in (3) yields

 I<=delta(7/(4B)+49/32)t^2<=2 delta t^2<t^2/8.

Since ||b||^2>=t^2/2, A>=t/2>A0. Furthermore |A'-A|<=eta B||b||<=2eta B^2 t<t/2, so again A'>0. Both cases extend the same-sign prefix; induction proves (1)-(2). The bound 8 delta<=1 is automatic. No almost-sure restriction or loss-descent argument is needed for this theorem.

If this neuron is bounded, signed t is bounded and (2) implies sum_k d_k<infinity. The actual increments of b and A are absolutely summable because their sizes are bounded by constants times d_k. Hence a bounded unit satisfying (1) converges in both its coefficient and hidden vector, with a nonzero limiting coefficient. For an unbounded unit the previous eventual-entry theorem gives entry into the earlier sign-lock cone. The new theorem only supplies a sufficient initial condition; it does not assert every unit satisfies it or enters it.

## 2. Probe-verdict classification without residual or mask convergence

Let D denote the one-unit strict train-dead initialization region (all original training gates negative), and E the region in (1) with a_0!=0. A train-dead unit is frozen forever. All earlier sign-lock cone units also enjoy a fixed nonzero sign and a positive lower bound on |a| (on their cone tail).

**Theorem 2.** At positive diversity, suppose every unbounded neuron eventually has a fixed nonzero output sign, and every bounded neuron either becomes train-dead in finite time or eventually has a fixed output sign and |a_k| bounded away from zero. For eta<=1/(512 B^3), the indicator 1{f_k(x*)>0} is eventually constant. More precisely:

(i) If all neurons are bounded, the entire network freezes in finite time.

(ii) If at least one unbounded neuron has negative output sign, f_k(x*) tends to minus infinity.

(iii) If the unbounded neurons are nonempty and all positive, their probe contributions vanish identically on a finite tail. Each remaining bounded unit's probe contribution is nondecreasing on a common late tail, so the full probe logit is eventually nondecreasing and converges to a finite limit. The strict positive indicator stabilizes even if this limit is exactly zero.

These statements apply, in particular, to every initialization whose units are all in D or E (or one of the earlier sign-lock cones). No eventual-fixed-mask condition is imposed.

Proof. For a bounded nondead unit use its eventual signed variables A,b,t. The monotone t is bounded, and A has a positive lower bound; thus sum d_k<infinity and the full unit converges by absolute summability of its increments. In case (i) boundedness of the full network gives a uniform strictly positive lower bound on beta_i over every training point and time. A surviving unit would have d_k bounded below by a positive constant at every sufficiently late step, contradicting summability. Since the number of units is finite, the whole network freezes in finite time.

Case (ii) is Theorem 2 of TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md: all unbounded units enter the old cone and the remaining bounded outputs are o(T_-). Its conclusion requires no convergence of residuals or masks.

For (iii), the same note's Theorem 3 shows that every unbounded positive unit is eventually permanently probe-inactive. On the training data all of these units have nonnegative output at late times. Hence at each negative-label training point the full signed margin is bounded above by the absolute bounded-subnetwork output. Its beta_i is therefore bounded below by a strictly positive constant. If a bounded live unit were to activate a negative-label training point infinitely often, its d_k would be at least this positive constant infinitely often, contradicting sum d_k<infinity. Thus each bounded unit eventually activates ONLY positive-label training points (or is entirely train-dead).

On that tail a bounded unit with positive coefficient has nondecreasing a and nondecreasing preactivations on the probe, since all train-probe dot products are positive. A bounded unit with negative coefficient has nondecreasing a (remaining negative), and nonincreasing probe preactivation. In either case a[u.x*]_+ is nondecreasing: in the second case the product of two nonnegative magnitudes decreases and the contribution is its negative. Frozen units are constant. Thus the whole bounded probe contribution is nondecreasing; it is bounded and converges. A nondecreasing sequence's strict-positive indicator is eventually constant, with no need to exclude an atom at zero. This last point is useful because convergence of real-valued logits by itself does NOT suffice at the zero threshold.

The result depends on the actual label split and positivity of all train-probe dot products. It does not require the actual active residual to converge to zero; the infinite-switching examples in the preceding note remain valid.

## 3. Exact Gaussian mass of a classified mixed-sign set

Let d=D's Gaussian probability and d0 the probability of strict train-dead and probe-dead. Use the spherical polygon formulas established in ZERO-DIVERSITY-FINITE-DECISION.md; at positive diversity these depend on L only, with 0<d0<d<1.

The isotropic four-dimensional Gaussian for (a,u) has independent radius and spherical direction. Write phi=atan(sqrt(1-16 delta)). The probability e=Pr(E), including both signs of a, is exactly

 e = (2/pi)(phi-sin(phi) cos(phi)).                       (4)

Indeed for the positive output axis the polar angle density on S^3 is (2/pi)sin^2(theta), and condition (1) is theta<=phi. The negative axis contributes the same probability. Formula (4) is independent of sigma. For delta=1/512 it is 0.17667746578..., and as eta->0 it tends to 1/2-1/pi.

Since D depends only on the direction of u, while E depends only on |a|/||u||, D and E are independent. Different neurons are independent initially. Thus the explicit classified event C = {each unit in D union E} has probability exactly

 p_C = [d+(1-d)e]^m.                                    (5)

On C the strict-positive probe indicator has a pointwise limit by Theorem 2, so its restricted probability has a limit by dominated convergence. The mixed-sign event may include unbounded negative units, all-positive unbounded units with bounded offsets, and finite freezing. Formula (5) is the exact total mass of this chosen classified event, NOT the positive-probe probability of the whole event. The sign mixture and bounded limiting offsets still matter.

For m=2 and eta=1/(512B^3), (5) is approximately 0.14993733436 at L=4, 0.12908806591 at L=8, and 0.11911432964 at L=16. In particular the explicit all-train-dead event is now enlarged to a set of about 14.99% of the width-two L=4 Gaussian initialization space. We do not claim maximality; the previous cone sets could further enlarge the classified event.

## 4. Exact selection contribution of a larger all-positive basin

We can evaluate the selection-probability contribution of a subevent, not merely its mass. Let H be the hidden-direction event

 t=u_2-u_1>=|u_0|.

Let G be the disjoint-from-D event {a>0, E, H, not D}. Up to null initial boundaries, each G unit is initially train-live and remains positive by Theorem 1. Its hidden bias inequality |u_0|<=t is invariant, because |Delta u_0|<=Delta t.

Consider F={every neuron is in D or G}. All training contributions are nonnegative, since D units are frozen on the training set. If a G unit is unbounded, all unbounded units have positive sign and its probe eventually becomes identically zero by the tilted-barrier theorem. If it is bounded, its readout is bounded away from zero. For n=(1,h,1) with h=ceil(L/2), which has negative label, set lambda=1+1/h. The identity

 n-lambda x*=(1-lambda)e_0+v

and H give u.n>=lambda(u.x*)+(1-1/h)t. Thus whenever the probe gate is positive, n is active. The actual beta_n>=omega_n/2 because the full training logit is nonnegative. Infinitely many positive probe gates of a bounded G unit would force unbounded t via t'=t+eta a d, a contradiction. Its probe gate is therefore also eventually nonpositive. This proves that on F all G units eventually contribute exactly zero to the probe, whether their training freezes or their norms diverge. No assumption about switching frequency is made. The remaining frozen D units decide the verdict.

We compute the exact Gaussian probability g=Pr(G). Under the independent standard Gaussian coordinates, u_0 and (u_2-u_1)/sqrt(2) are independent normals. The direction event H is a planar wedge, so

 Pr(H)=atan(sqrt(2))/pi.                                (6)

The event D intersect H is the polar of the cone generated by all training normals x_i and (1,1,-1),(-1,1,-1). Its extreme-ray list, in cyclic order, is

 V=[(-1,1,-1),(1,0,L),(1,0,1),(1,1,-1)].                 (7)

To verify this exactly, intersect the primal cone with the plane 2p+c=1 (all normals have 2p+c>0). In coordinates (a/(2p+c),p/(2p+c)), its four vertices are (-1,1),(1/L,0),(1,0),(1,1). Every original training ray belongs to the quadrilateral: its coordinates (X,Y) obey 0<=Y<=1, X<=1, and X>=1/L-(1+1/L)Y. The last inequality after clearing the positive denominator is c-(L-1)p<=L. All four extreme rays are present. The polar has nonempty interior, as witnessed by u=(0,-2,-1); its spherical polygon area is 2pi minus the primal spherical perimeter. This gives

 d_H=Pr(D intersect H)
     =1/2 - sum_cyclic angle(V_i,V_(i+1))/(4pi).          (8)

The positive-readout E angle condition is independent of the hidden direction and has mass e/2. Hence

 g=(e/2)(atan(sqrt(2))/pi-d_H).                          (9)

These are explicit Gaussian geometric formulas; no simulation is involved. At L=4 and delta=1/512, g=0.02268259140... . It is larger than the earlier sufficient positive live region's mass b_live=0.01097029629..., although the two regions need not be nested.

Given the identities of the D and G units and their hidden vectors, all D readouts remain independent centered Gaussians with their original variances. Their frozen probe sum is nondegenerate and symmetric unless all D units are also probe-dead. In that exceptional case it is exactly zero. Consequently the exact restricted limiting probability is

 lim_{k->infinity} Pr(F and f_k(x*)>0)
   = ((d+g)^m-(d0+g)^m)/2,                             (10)

and the same expression holds for a negative verdict on F. The mass with zero final logit on F is (d0+g)^m. These formulas include the all-D event; they are not to be added to other overlapping lower-bound regions.

It follows that for the original unconditional q, whether or not its full limit exists,

 ((d+g)^m-(d0+g)^m)/2 <= liminf q(k),
 limsup q(k) <= 1-((d+g)^m+(d0+g)^m)/2.                  (11)

For L=4,m=2 and delta=1/512, the lower bound is approximately 0.00716326775 and upper 0.92965531832. The positive mass strictly improves the all-D contribution; unlike the previous single-live construction it includes arbitrary numbers of G units and does not require proving each one diverges. At L=8 and 16 the corresponding lower bounds are approximately 0.00331155129 and 0.00157313955. These are sufficient lower/upper bounds, not a determination of the full selection probability.

## 5. What is and is not solved

Zero diversity is unchanged. For positive diversity, the output-dominance result removes the directional requirement for an explicit region of initialization, and Theorem 2 classifies its entire product with the train-dead regions even at mixed signs and arbitrary infinite mask switching. The key improvement is the monotonicity of bounded probe contributions when only positive unbounded units remain; it handles exact-zero limiting probes without requiring a zero-measure claim. The exact Gaussian mass of the classified set and the exact probability contribution (10) are different quantities.

Remaining: unbounded infinitely reversing units outside the known sign-stable regions; bounded live units with output coefficients approaching zero or infinitely reversing; possible convergence or nonconvergence of the remaining fixed-time probability, and a full evaluation of the mixed-sign basin probabilities. In particular no almost-sure global classification has been established. Even inside C, we have not computed the full restricted positive probability (only its existence and the explicit subset F). No Lean, independent referee review, or exhaustive literature-priority claim.

The companion verify_readout_dominance.py was actually executed locally: 7680 controlled exact rational updates with the physical activation masks, 16 large-t algebraic bound checks, and 89426 exact rational cone-cross-section containment checks for L=4..64. The short controlled trajectories check the small-t inequalities; the large-t branch is checked by direct algebraic inequalities, not claimed to have been observed in those runs. All Gaussian decimals are numerical evaluations of the proven closed formulas. The proof, not the tests, establishes the universal statements. Other research branches and public issues unchanged.
