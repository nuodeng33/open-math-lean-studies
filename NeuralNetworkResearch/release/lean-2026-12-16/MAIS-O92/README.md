# MAIS-O92 — Lean reproduction

Issue #68 main body and linked ReLU death bound, not the full open problem.

Install elan (Lean/Lake), Git, Bash, sha256sum, and Python 3. Run bash replay.sh from this directory. The exact Lean files are unchanged from the independently checked source. The replay checks file hashes, rebuilds in a fresh output directory using --trust=0, and checks the recorded axiom sets. Lean 4.24.0, Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The AI-assisted verification is not human peer review.

## Statements and attribution

# MAIS-O92 · issue 68 · continuous softplus avoidance and all-selection ReLU results

Target: [issue #68 main body](https://github.com/Math-for-AI-Safety/MAIS/issues/68), raw UTF-8 SHA-256 9e99ca5025349faa2b483429df28db34b5c43b05427c5df206b8ff488ab369ab. [Author's softplus argument](https://github.com/nuodeng33/open-math-lean-studies/blob/d7392f5c2b30e22265d3a8f3f26dfdcb4100a784/NeuralNetworkResearch/MAIS-O92/SOFTPLUS-SADDLES.md). The original [MAIS-O92](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O92.md) asks broader questions; this targets the issue body and the linked ReLU estimate, not a solution to those broader questions.

## Kernel-checked statements

* `O92.cross_entropy` identifies the smooth loss with the mean full-table negative log probability of the correct group label. We use the Euclidean parameter space indexed by Fin 3 × G: block 0 is u, 1 is v, 2 is w. The group operation on G is written additively. The proof works without commutativity; in particular it includes the cyclic group. `O92.uniform_iff` proves that uniform predictions are equivalent to a constant output vector for β > 0.
* `O92.input_hessian_zero` and `O92.mixed_hessian` compute the true second Fréchet derivative on input-input directions and input versus zero-sum output directions. `O92.nonzero_block` detects either nonconstant input by taking a pulse at the identity in the other input and the difference of two output coordinates. No numerical Hessian, named-but-abstract matrix, smoothness axiom, or assumed derivative formula is used.
* `O92.negative_curvature` shows ∃r, D²loss(p)[r,r] < 0 whenever predictions are uniform and either input varies. This conclusion does not require stationarity, so every *stationary* point of that class is a strict saddle. It is not claimed that nonstationary parameters are stationary points.
* `O92.uniform_not_min` shows that on a group of order > 1 **no uniform point** is a local minimum, including points with both inputs constant. This simplifies the cited proof: if such a point were a local minimum, nearby points with the same objective on its constant-output slice would themselves be local minima. One input pulse yields a nonconstant input; there the derivative of the zero gradient along the slice would force the mixed block to vanish, contradicting its exact formula.

## ReLU: the [scale-dependent death lower bound](https://github.com/nuodeng33/open-math-lean-studies/blob/d7392f5c2b30e22265d3a8f3f26dfdcb4100a784/NeuralNetworkResearch/MAIS-O92/DEATH-PROBABILITY.md) linked by the main body

The one-gate mechanism is credited in the issue to Gautam Neelakantan Memana and collaborators. This code proves the quantified Gaussian lower bound in the linked note, with a shorter dynamics argument.

* `O92Clarke.lean`: same actual Clarke differential inclusion as in #61: support inequalities via the joint upper limit of nearby secants with positive steps. Solutions are in integral form on every compact time interval. The smooth maximum estimate is proved from strict differentiability, not assumed as a rule for the ReLU derivative at zero.
* `O92ReLU.lean`: `O92.Death.cross_entropy` identifies the full model with the mean negative log softmax of the true group sum. Only on the open safety set is this loss the maximum of a smooth function and the inactive baseline. Safety is not assumed for an entire orbit.
* `O92Velocity.lean`: `derivative`, `every_input`, `zero_output`, `barrier`, and `descent` derive velocity constraints for **every** allowed vector, including at a kink. In particular, while the gate height s lies in [0,1] and all output gaps gⱼ (j ≠ 0) exceed 1, s − gⱼ cannot increase. This linear estimate replaces the integrated quadratic estimate in the note.
* `O92Motion.lean`, `O92Death.lean`: scalar comparison, no crossing into the inactive half-line, exclusion of a first exit, s reaching zero by p², all gates inactive and every parameter constant thereafter. `finite_death` does not assume a fixed activation mask or post-hit sticking.
* `O92Gaussian.lean`: independent N(0,τ²) coordinates. The measurable box has exact mass A² B^(2(p−1)) D E^(p−1), where A,B,D,E are the one-dimensional masses of (1/4,1/2), (−2,−1), (−3,−2), (0,1/4). `O92.Death.witness` gives the strictly positive measurable subevent for every choice of trajectories. `O92.Death.conditional` proves the lower bound under conditioning on initial activity. If no measurability of the selector is postulated, the quotient uses outer measure and the measurable witness gives the same lower bound for inner mass. The theorem is universal over trajectories; it does not assert a Borel selector.

## Continuous-time softplus: the Gaussian conclusion

* `ConeNull.lean` is an unmodified copy of the shared geometric lemma in the shared geometric lemma, included for a self-contained build. It proves nullity from a closed constraint on all pairwise differences excluding one nonzero direction, by countably many disjoint translates. No discrete-time dynamics are imported.
* `O92Energy.lean`: for the symmetric Jacobian A of the vector field at a possible limit with positive Rayleigh direction w, take 0 < c < ⟨Aw,w⟩/‖w‖² outside its finite spectrum. Put B = A − cI and Q(z) = ⟨Bz,z⟩. For the difference z of two trajectories in a small ball, z′ = Az + e with ‖e‖ ≤ ‖Bz‖ by strict differentiability and invertibility of B. Therefore Q′ ≥ 2cQ; the integrating factor is nondecreasing after multiplication by Q.
* `O92Trap.lean`: any two tails staying in that ball satisfy Q(z) ≤ 0 at their common observation time, as Q remains bounded. Since Q(w) > 0, the trapped states have measure zero at **every** observation time.
* `O92Avoid.lean`: on any compact ball, the same estimate with B = I, c = −K bounds reverse distances by exp(Kt) times later distances. A reverse map on reachable points therefore takes null sets to null sets by the Lipschitz inequality for Hausdorff measure. Countably many balls for the finite segments, a countable subcover of the possible limits and integer observation times suffice. No countability of saddles, uniform spectral gap, or time-one differentiability assumption is used.
* `O92Probability.lean`: `O92.expands` identifies the negative Euclidean gradient Jacobian via the Riesz isometry and symmetry of the second Fréchet derivative. `O92.gaussian_ac` proves absolute continuity from independent Gaussian coordinates through the physical Euclidean embedding. `O92.gaussian_mixed_null` rules out, up to a null set, **existence of even one forward solution** converging to a finite uniform point with a varying input vector. The path is continuous on [0,∞) with the actual negative-gradient derivative at every positive time. Thus it includes every trajectory converging to such a stationary point. There is no assumption of a selected path family, measurability of a limit, or global-in-time existence; a separate assertion that all initial conditions have global solutions is not part of this theorem. This direct proof replaces the center-stable manifold argument in the linked note.
* `O92.issue68` assembles the main body plus the linked quantitative death bound in a single theorem. It does not assert probability zero for the completely constant-input case, almost-sure alignment, nonuniform behavior, or the full outcome law.

## Reproduction

Lean 4.24.0, Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7, see included lock.

```sh
lake exe cache get
lake build
for f in O92Model O92Mixed O92Strict O92Clarke O92ReLU O92Velocity O92Motion O92Death O92Gaussian ConeNull O92Energy O92Trap O92Avoid O92Probability; do lake env lean --trust=0 "$f.lean" || exit; done
```

Author verification used empty local output and the pinned Mathlib dependency cache, direct `lean -j2 --trust=0 -o "$f.olean" "$f.lean"` in that order. Fourteen exit codes 0; printed axiom dependencies only propext, Classical.choice and Quot.sound. This is a machine check of the listed results, not human peer review.
