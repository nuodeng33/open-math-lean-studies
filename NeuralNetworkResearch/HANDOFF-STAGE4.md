# Stage 4 checkpoint — strengthen general theorems before submission

2026-12-10. Additive research; existing MF-25, A01 and all prior MAIS branches and proofs remain in place.

New work:
- O44: regularized minimizer existence for every positive lambda, quantitative escape-energy gap, exact orthogonal-storage regime with all-minimizer classification, small-lambda strict task-loss interval. Original intermediate coherence comparison and full map remain open.
- O50: consequence of O44, bounded and convergent Clarke trajectories on an explicit low-energy sublevel, positive probability for the m=n+1 Gaussian b=0 initialization. Not a full outcome law.
- O45: literal capacity-limited transfer in every dimension n>=2, not overcomplete transfer.
- O5/O57: supercritical ReLU projective direction convergence via augmented semialgebraic KL energy; convergence of spectral weights when limiting centered tensor nonzero. Literal O57 two-set result on both sides of the critical decay (not yet at equality). O57's original existential statement was already covered by subcritical parameters, so this is stronger coverage, not another solved problem.
- O92: explicit scale-dependent lower bound for the already-known type of one-gate death; every Clarke continuation freezes. Credit the earlier O60 mechanism, do not claim a new discovery of dead neurons.

Actual local arithmetic replay: verify_stage4.py and verify_stage4.log. The candidate analytical arguments need independent audit; the preceding scripts are not Lean proofs. Nothing has been submitted externally.

Audit priority for Codex:
1. O48/O49 short results and O44 escape argument; check original statements and quantifiers. O44 proof must retain independence in bias replacement and all-zero atom bounds. Verify the new A4 results before making a paper.
2. A5 exact threshold and projective convergence. Check the Clarke projection inclusion, uniform remainder and augmented KL relative-error estimate; pursue zero centered tensor and exact critical lambda, without claiming general law from parameter collapse.
3. Extend O45 to overcomplete recovery and O44 intermediate strict coherence inequality rather than repeat capacity tricks. O92 bound is a partial answer to part 2, not a new independent full resolution.
4. Complete original problem statements, cross-check literature and use Lean where feasible, human author re-derivation and truthful AI provenance. Submit per problem only after scope and actual verification are settled; no automatic author-list promise.
