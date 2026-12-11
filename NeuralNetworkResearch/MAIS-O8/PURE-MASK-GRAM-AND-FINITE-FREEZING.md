# O8: pure-mask Gram certificate, finite-freezing algorithm, and single-live probe classification

Independent AI-assisted continuation, 2026-12-11. Parent 7c61290ad75ff70e0af2dad9e37d21636881c80b. Original [MAIS-O8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md), A8 Problem 5.1/5.6. This builds on [READOUT-DOMINANCE-AND-GAUSSIAN-BASINS.md](READOUT-DOMINANCE-AND-GAUSSIAN-BASINS.md), [TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md) and the original zero-diversity analysis.

New results: (i) a pure-label, wrong-readout Gram certificate ensuring permanent sign stability, boundedness and convergence, with no assumptions on other neurons; (ii) exact first-phase classification for a single active datum and a wrong readout; (iii) a positive-diversity finite-freezing basin of arbitrary width, with explicit freezing-time tail and terminating certified probability computation on the basin; (iv) rigorous Gaussian measure lower bounds for the union of the new and earlier classified regions; (v) removal of the nonzero-limit-readout assumption for eventual-single-live, eventual-sign-stable trajectories at generic diversity in four named lengths. These are partial results on the original O8. The unrestricted positive-diversity limit is not proved.

## 1. Pure-mask Gram certificate

Use x_i=(1,p_i,c_i), y_i=sign(c_i-p_i), B=2L+1, v=(0,-1,1). At positive diversity omega_i=(1-epsilon)1_{c_i=L}/L+epsilon/L^2, and beta_i=omega_i/(1+exp(y_i f(x_i))). The simultaneous update of a neuron is
 a'=a+eta sum_i beta_i y_i [u.x_i]_+,
 u'=u+eta a sum_{i:u.x_i>0} beta_i y_i x_i.
The old state, including the full network, determines all beta_i. They are positive and sum to at most one. All x_i.x_j>=1, and ||x_i||<B.

Suppose the initial active set J is nonempty and every i in J has the same label y, while the initial readout has the opposite sign. Define A0=|a0| and
 Ac^2=max_{i,j in J} (u0.x_i)(u0.x_j)/(x_i.x_j).        (1)
All quantities in this finite maximum are positive. Define W to be this initialization region with the strict additional condition A0>Ac.

**Theorem 1.** For eta B<1, every W neuron is sign-stable, its active set is nonincreasing, and it is bounded and convergent in parameters regardless of all other neurons. Its readout magnitude has a positive lower bound. Its probe preactivation is also nonincreasing. If the actual beta_i of its still-active examples have a uniform positive lower bound, it becomes train-dead in finite time.

Proof. Set z_i=u.x_i, A=-y a, r_i=z_i(0)/Ac for i in J, and Delta=A0-Ac>0. By (1), r_i r_j<=x_i.x_j, so 0<r_i<=||x_i||<B. Initially z_i=r_i(A0-Delta). We prove on each step A>0, no activation outside J, and z_i<=r_i(A-Delta) for i in J. For active subset K of J the exact update is
 A'=A-eta sum_{j in K} beta_j z_j,
 z_i'=z_i-eta A sum_{j in K} beta_j x_i.x_j.
If K is nonempty, the induction bound implies A>Delta. The first equation and r_j<B give A'>=(1-eta B)A>0. The second gives nonincrease of every training gate and also the probe gate, since every x*.x_j>=1. Thus K cannot expand. Moreover
 (z_i'-r_i A')-(z_i-r_i A)
 =eta sum_{j in K} beta_j(r_i z_j-A x_i.x_j)<=0,
since z_j<=r_j A and r_i r_j<=x_i.x_j. This proves induction, including the gate-off and empty-K cases. Every nondead state has A>Delta, and at a last death update A'>=(1-eta B)Delta. Thus A is nonincreasing, bounded below by a positive constant, and convergent.

If the neuron never dies, some fixed i stays active forever because K is nonempty and nested in a finite set. Summing z_i's decrement gives sum_k sum_{j in K_k} beta_j(k)<=z_i(0)/(eta Delta)<infinity. Hence the hidden updates have summable norms (A<=A0 and ||x_j||<=B). They converge, giving boundedness. If the neuron dies, it freezes and is bounded trivially. Finally if residuals of active points are bounded below, the same summability contradiction forces finite death. The sign stability and boundedness claims do not assume the other neurons are bounded or the beta_i converge.

The criterion is on the observed positive projections, not on the entire hidden norm. It includes open sets with |a|<||u||, disjoint from the preceding readout-dominance region.

## 2. Exact singleton wrong-sign phase

Suppose exactly one datum x_i is initially active in a neuron, and its readout has the wrong sign. As long as it retains that sign and its active gate remains positive, define Z=(u.x_i)/||x_i||, A=|a|, and h_k=eta beta_i||x_i||. Every other gate is nonincreasing, hence cannot turn on in that phase. The update reduces EXACTLY to
 A'=A-h_k Z, Z'=Z-h_k A,
 (A'-Z')=(1+h_k)(A-Z), (A'+Z')=(1-h_k)(A+Z).         (2)

For 0<h_k<1 the ordering of A,Z persists while both are positive, and the larger one cannot be the first to become nonpositive. If sum h_k diverges over the unexited phase, the ratio of the magnitude of their difference to their sum increases without bound unless A0=Z0. Thus the phase exits in finite time when A0!=Z0:
- A0>Z0: the sole gate dies first, and the neuron freezes with its original readout sign.
- A0<Z0: its readout reaches or crosses zero first, with the gate still strictly positive.
- A0=Z0: they remain equal and positive at finite times; if sum h_k diverges both tend to zero.

The zero-readout boundary can be handled by the next step, or omitted off the finite-time null set established earlier. The theorem determines the FIRST wrong-sign phase, not the subsequent behavior after readout correction. The residual lower bound beta_i>=omega_i/2 holds if this is the only live neuron, or if the whole network has nonpositive signed margins. In that case divergence of sum h_k is automatic on a nonexiting phase. If other units make the residual summable, (2) still gives the exact multiplicative evolution but finite phase exit need not occur. For singleton masks (1) is exactly Ac=Z0, so Theorem 1 is sharp for the death-versus-readout-correction phase under these conditions. Initial A0=Z0 is a null event for a Gaussian law by conditioning on the hidden vector.

## 3. Finite-freezing basin and probability computation

Let D be the strict train-dead region of hidden initialization, with arbitrary readout, as in the earlier notes. Define F={every unit initially in D or W}. This is a scale-free event of strictly positive Gaussian probability for any sigma>0, and W is disjoint from D.

**Theorem 2.** On F the entire network becomes train-dead at finite time K_freeze, for every eta B<1. Its final probe verdict is a finite-time function. If omega_min is the minimum positive training weight, then for each integer K>=1,
 Pr(F and K_freeze>K) <= min(1,4m/(pi eta omega_min K)).          (3)
In particular the restricted probability q_F(k)=Pr(F and f_k(x*)>0) has a limit with the explicit error bound |q_F(K)-q_F(infty)|<=the right side of (3).

Proof. On F each W unit keeps its original wrong sign and only activates points of its original label, by Theorem 1. Each such contribution to a training signed margin is nonpositive. D contributes zero. Consequently beta_i>=omega_i/2 at all steps. Every W unit dies in finite time by Theorem 1. More explicitly, as long as its originally active datum i remains active, its z_i decreases each step by at least eta Delta omega_i ||x_i||^2/2. Since its initial z_i<=||u0|| ||x_i||, every gate is off after K steps whenever
 A0-Ac >= 2 ||u0||/(eta omega_min K).
This is a sufficient bound, including gate equality since ReLU's derivative at zero is zero.

For Gaussian initialization put U=||u0||>0, xi=u0/U. The conditional distribution of R=|a0|/U is independent of xi (because the full four-dimensional Gaussian is isotropic). Including one prescribed readout sign, its density on r>=0 is
 p(r)=2/[pi (1+r^2)^2].
This follows from the S^3 angle density 2 sin^2(theta)/pi and r=cot(theta) on the chosen hemisphere. For a W direction the sign is prescribed and Ac/U=r_c(xi) is fixed. The possible nonfreezing event on F implies for at least one W unit
 0<R-r_c(xi)<2/(eta omega_min K).
The probability for that unit is bounded by the interval length times sup p(r)=2/pi, irrespective of the other units' event. Sum over m units to prove (3). At every K for which the network has frozen its probe verdict is final, so the error statement follows.

For computable input parameters (in particular rational epsilon,eta and sigma), this gives a terminating arbitrarily accurate computation of q_F(infty). Choose a finite K using (3). At finite K the Gaussian probability of F and positive probe is computable by interval boxes: membership in F has a finite piecewise-polynomial description with boundary contained in a finite union of null algebraic sets (gate hyperplanes, zero readouts and equalities of the nontrivial squared-ratio inequalities). Finite-time parameter laws are absolutely continuous by Lemma 1 of ZERO-DIVERSITY-FINITE-DECISION.md. Thus almost surely the finitely many physical gates during the first K steps have no ties. At time K either all probe gates are strictly off or the probe is a nonzero polynomial on its fixed nonempty probe mask and is nonzero off a null set. Consequently the strict-positive indicator, including its zero-logit open all-off region, and membership in F can be certified locally away from a null set by the interval simulation described in that earlier note, now using the mixed-label weights. Integrating disjoint boxes with outward-rounded Gaussian probabilities gives convergent lower and upper bounds. The requested finite K may be enormous; no efficient runtime or actual high-precision integration of this final-verdict event is claimed.

## 4. Measure of the new region and rigorous lower bounds

For the rest of this section use the earlier tilted-probe step condition eta<=1/(512 B^3). Write E for the previous readout-dominance region with ||u||^2<=(1-16eta B^3)a^2, a!=0. Let C be the union of the two old directional sign-lock cones. Define M={every unit in D union E union C union W}. By Theorem 1 each W unit satisfies the bounded, eventual-sign-stable, nonzero-limiting-readout conditions of the previous probe classification theorem. D freezes, E and C have the old permanent sign and lower bound properties, and their unbounded members enter the tilted-probe analysis. Hence on all of M the probe indicator is eventually constant, with no mask stabilization assumption.

These are all scale-free conditions. One-unit probability is obtained by integrating over the uniform hidden direction xi on S^2 and the independent readout sign and ratio R. This also gives a direct exact integral representation of the total classified event probability, namely the m-th power of the one-unit union probability. For a live pure-label direction, W requires the opposite sign and
 r_c(xi)^2=max_{i,j active} (xi.x_i)(xi.x_j)/(x_i.x_j).
Its conditional probability for that sign is int_{r_c}^infty 2/[pi(1+r^2)^2] dr. The union can be evaluated by retaining the union of the ratio intervals for each of the two signs (no double counting). The previous D and E formulas give exact baseline d+(1-d)e at the specified step eta=1/(512B^3). We certify disjoint additional probability, rather than claiming the exact full integral has been numerically evaluated.

**Certified integration.** Use the six cube faces parameterized by u with one coordinate fixed to +/-1 and the other coordinates in [-1,1]. Their radial images partition S^2 off null boundaries. The uniform direction measure is
 (1/(4pi))(1+s^2+t^2)^(-3/2) ds dt.
Divide each face into N^2 cells, N=64. Use integer endpoint coordinates on the cube with fixed coordinate +/-N and side length 2. Require at least one training gate strictly positive on the whole cell, so it is disjoint from D. Compute lower and upper squared norms nmin,nmax, and integer gate bounds z_i^lo,z_i^hi (all x_i coordinates nonnegative). A cell whose possible active set {i:z_i^hi>0} consists of one label has a uniform upper bound on the W threshold squared:
 max_{i,j possible active} z_i^hi z_j^hi/(nmin (x_i.x_j)).
For the corresponding opposite readout sign, round its square root upward to j/J, J=128. If j<J, the entire cell and ratio interval j/J<R<1 belongs to W, outside E. It is harmless that the possible active set may be larger than the actual one.

For the directional cone with prescribed sign s, let t_min be the minimum of s v.u on the cell. If t_min>0 and B^2 t_min^2>=nmax, the ratio threshold squared 1-t_min^2/(8 nmax) suffices for that cone on R<=1. Indeed the imbalance is then nonnegative, the lower imbalance constraint automatic, and the upper constraint follows from R^2>=1-t_min^2/(8nmax). Again round up to j/J. Take the smaller of the W and C thresholds for each sign, not their sum. Use the disjoint ratio interval from that threshold to 1. The conditional probability has rational lower Riemann sum
 sum_{l=j+1}^J [7/(11J)]/(1+(l/J)^2)^2,
using pi<22/7 and the decreasing density. The cell direction measure is at least 7N/(22 nmax ceil(sqrt(nmax))). Round each product mass downward to denominator 2^48 and sum, separately tracking W alone and the union. For a lower bound on the full W mass, on each accepted W cell additionally count R>=1, whose probability for the prescribed sign is 1/4-1/(2pi)>9/100. That additional interval may overlap E, so use it only to bound the D-or-W freezing basin, not the D/E/C/W union. All grid endpoints, Gram inequalities, threshold comparisons, masses and downward rounding are exact rational calculations. The baseline d and e are enclosed by Machin's formula for pi, alternating arctangent series and rational square-root intervals.

The actual replay at eta=1/(512B^3) gives the following rigorously lower-bounded masses (decimal entries below rounded DOWN to six digits after the decimal point):

| L | W outside D/E (grid) | W/C union outside D/E (grid) | one-unit D/E/C/W union | width-two classified event | width-two finite-freezing event D-or-W |
|---|---:|---:|---:|---:|---:|
| 4 | .048714 | .054139 | .441357 | .194796 | .105893 |
| 8 | .049093 | .054753 | .414041 | .171430 | .085337 |
| 16 | .049509 | .055269 | .400398 | .160319 | .075942 |

The exact additional union numerators over 2^48 are respectively 15238980008969, 15411628447837, 15556884948969. The old classified event D-or-E at L=4,m=2 had mass approximately .14993733436; the new lower bound exceeds .194796. This is NOT a completion percentage or a correct-classification probability, and the separate finite-freezing mass does not distinguish final probe signs. Both the W region and its finite-freezing tail bound are independent of the initialization scale sigma. The classified-measure bound at the displayed step is also valid at smaller positive eta, because E enlarges and all other sufficient regions and the applicable earlier step restrictions are unchanged.

## 5. Eventual-single-live classification without a nonzero limiting readout

Let L>=4 and positive epsilon be fixed. Define a finite list of rays as follows. The probe hyperplane u.x*=0 and any training hyperplane u.x_i=0 intersect in a line since x* and x_i are independent (c_i>=1). Include both oriented rays
 u=+/- (h c_i,-c_i,p_i-h), h=ceil(L/2),
normalizing primitive integer directions and removing duplicates. For each ray with a strict active training gate, form the exact numbers
 P(u)=(1/L) sum_{i:c_i=L} [u.x_i]_+,
 Q(u)=(1/L^2) sum_i y_i[u.x_i]_+.
The balance function H_epsilon(u)=sum_i omega_i y_i[u.x_i]_+ is (1-epsilon)P+epsilon Q. If P=Q=0 this is a persistent balanced ray. Otherwise its zero set in 0<epsilon<=1 is empty or one rational value P/(P-Q).

**Theorem 3.** Suppose eta<=1/(512B^3), there is no non-supporting persistent balanced ray in this list, and epsilon is outside its finite exceptional rational set. Consider the original Gaussian initialization and any trajectory on which eventually at most one neuron remains train-live, and that surviving neuron's readout eventually has constant nonzero sign. Almost surely the probe indicator eventually stabilizes. No lower bound on the limiting readout magnitude is required. In particular this holds for the checked lengths L=4,5,8,16 outside their respective finite lists; for L=4 the only excluded values in this theorem are 4/11,16/25,48/67,24/29,13/14, so it applies to epsilon=1/50 and 1/5. We do NOT assert eventual sign stability of the surviving neuron unconditionally.

Proof. Reset to a finite tail with the other units train-dead. Their probe sum C_f is constant. If the live unit dies, the network freezes. If it is unbounded, the tilted-probe barrier gives f(x*)->-infinity for a negative sign, or its probe contribution identically zero on a finite tail for a positive sign. These cases are classified. If it stays bounded, the full training logits are bounded, so on every nondead step d=v.g has a fixed positive lower bound. Since s v.u is monotone with increments eta |a| d, boundedness implies sum |a_k|<infinity. Thus a_k->0 and u_k converges by summable hidden increments. The readout update implies H_epsilon(u_infty)=0 because all training logits tend to zero and beta_i->omega_i/2. If C_f!=0, convergence of the live contribution to zero already fixes the probe verdict. If C_f=0 and the readout is negative, the probe cannot be positive. It remains to treat a positive eventual readout and C_f=0.

If u_infty.x*!=0, the probe gate is eventually of fixed strict sign, hence the indicator stabilizes. Suppose u_infty.x*=0. If u_infty has no training ties, the surviving mask is fixed and nonempty on a tail. The finite-endpoint null-basin theorem in ZERO-DIVERSITY-FINITE-DECISION.md applies to the full network (all other masks are empty). Its absolute-continuity and countable-union hypotheses hold in the original Gaussian model. If u_infty!=0 has at least one training tie AND a strict active gate, it is one of the enumerated rays, which cannot obey H_epsilon=0 under the stated parameter condition. Therefore, outside the null fixed-mask basin, the remaining possibility is u_infty.x_i<=0 for all training points, including u_infty=0. We can directly resolve the probe in this supporting case without proving finite death.

Indeed on the positive-sign tail, w_k=u_infty-u_k equals sum_{l>=k} eta a_l g_l by absolute summability. Each term belongs to the closed cone {w: v.w>=0, |w_0|<=v.w}; hence w_k does too. For every positively labeled training point x_i, write lambda=(p_i+c_i)/h and use x_i-lambda x*=(1-lambda)e0+c_i v. The elementary tilted comparison c_i>=|1-lambda| gives w_k.(x_i-lambda x*)>=0. Since u_infty.x*=0,
 u_k.x_i <= u_infty.x_i+lambda u_k.x*.
Thus whenever u_k.x*<=0, all positive training gates are off. Its hidden update consists only of negative-label terms with positive readout, and x_i.x*>0, so u_(k+1).x*<=u_k.x*<=0. Once the probe gate is off it stays off. If it never turns off, the positive readout makes the probe logit strictly positive at all tail times. This proves eventual indicator stability, even at an exact-zero limiting probe. The finite-time reset can be handled by a countable union; no conditional Gaussian independence of the final frozen offsets is required.

For L=4 the exact enumeration checks 24 distinct oriented rays, two supporting, zero non-supporting persistent and five exceptional values. For L=5,8,16 it checks 36,84,322 rays respectively, with two supporting and no persistent in each case. The exception counts are 9,23,93. The finite algorithm itself is valid for any L; no claim that persistent rays are absent at ALL lengths.

A related simple consequence of the earlier frequent-reversal theorem: when only one train-live unit remains and it reverses infinitely often with eventual gaps bounded by P, eta B P<1, its readout tends to zero and its hidden norm is bounded. Its probe contribution therefore tends to zero. If the other frozen units' probe sum is nonzero, the total probe verdict stabilizes despite those infinite reversals. In the special case of other units being initially train-dead with at least one probe-active gate, their continuous independent readouts give a nonzero sum almost surely; the training trajectory is independent of those readouts. With zero frozen sum, this frequent-reversal argument alone does not decide the strict-positive indicator.

## 6. Verification and scope

The local verifier verify_pure_mask.py checks 4800 controlled pure-mask updates, including 240 initial configurations outside the old readout-dominance region; 4096 singleton phase identities; exact rational enumeration of the probe-tied rays; and the full rational lower-mass grid calculation for three lengths. Controlled nonnegative residuals in the finite checks verify algebraic inequalities, not actual infinite-time Logistic trajectories. The finite-freezing and eventual-single-live theorems have the analytical proofs above. The receipt pins the actual source and outputs.

This improves the explicitly classified probability mass and removes a readout-limit restriction in the single-live case, but it does not establish the almost-sure sign stability of single-live arbitrary initializations, nor classify general bounded infinitely reversing trajectories, nor all unbounded infinitely reversing units. No high-precision evaluation of the actual finite-freezing final-verdict probability was completed; only the certified basin mass, its effective probability algorithm and tail bound were established. No end-to-end Lean, external referee verification, or exhaustive literature-priority claim. Other branches, public issues and published papers are unchanged.
