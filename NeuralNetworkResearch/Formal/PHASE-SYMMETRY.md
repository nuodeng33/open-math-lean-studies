# O51 balanced opposite pairs under unequal importance

[MAISPhaseSymmetry.lean](MAISPhaseSymmetry.lean) proves the balanced-opposite exclusion in [Global structure, §1](../MAIS-O51/GLOBAL-STRUCTURE.md#balanced-mixed-storage-requires-equal-importance). The input has two independent coordinates with law $S\delta_0+(1-S)\operatorname{Unif}[0,1]$. For $I>0$, $I\ne1$, $\lambda>0$, and $w\ne0$, the tied weights $(w,-w)$ fail to minimize the objective for every pair of biases. The global inequality ranges over all real tied weights and both real biases. The statement applies throughout the physical range $0\le S\le1$, including both endpoints.

With $h_1=(w_1^2X+w_1w_2Y+b_1)_+$ and $h_2=(w_1w_2X+w_2^2Y+b_2)_+$, the checked objective is

$$
\mathbb E[(h_1-X)^2+I(h_2-Y)^2]+2\lambda(w_1w_2)^2.
$$

- `featureLaw_probability` proves normalization on the physical range. The product uses `MAIS.AlignmentFrontier.coordinateLaw`.
- `rowRisk_exchange` and `objective_eq_joint_integral` identify the row risks with this joint expectation and the off-diagonal Gram penalty.
- `shared_bias_minimizes` shows that a hypothetical balanced minimum with arbitrary biases has a global minimum with a shared bias.
- `nonzero_balanced_opposite_not_global` proves the exclusion with all weight and bias competitors available.

For the tilt, Lean uses the weight path $(w e^t,-w e^{-t})$, keeping the cross entry and both biases fixed. At each fixed nuisance coordinate, a nonzero target can lie on the ReLU switching line at only one value of the target coordinate. That point has zero Lebesgue measure. The row integrand is constant in its own slope on the entire zero-target axis, including the origin. A uniform local Lipschitz bound on the unit square supplies the dominated-differentiation hypothesis. The tilt derivative at the minimum forces the own-slope moment to vanish.

For the radial variation, Lean scales both weights by $t$ and both biases by $t^2$. The outputs scale by $t^2$ exactly, and their row risks are polynomials in $t^2-1$. At $t=1$ the reconstruction contribution to the derivative is nonnegative by the vanished moment, while the penalty contribution is $8\lambda w^4>0$. Fermat's theorem then excludes the hypothetical minimum.

From this directory, with the pinned Lean toolchain and mathlib dependencies available, run

```text
lake build MAISAlignmentFrontier +Mathlib.Analysis.Calculus.ParametricIntegral
lake env lean MAISPhaseSymmetry.lean
```

The checked toolchain, dependency revisions, source hashes, and axiom report are in [verification-phase-symmetry.txt](verification-phase-symmetry.txt).
