# Neural-network Lean project

[发行与依赖审计](../audit/README.md) · [公开论文索引](https://github.com/nuodeng33/open-math-lean-studies/blob/main/NeuralNetworkResearch/papers/README.md)

The current development project keeps imports at the level of proof modules. Lake groups the roots by use.

| Lake target | Content |
| --- | --- |
| `MAISModels` | Real ReLU and the sparse-uniform coordinate and product laws |
| `MAISA4` | Clipping, coherence, reconstruction, sparse coding and regularized phases |
| `MAISA5` | Finite multiplication-table objectives and combinatorial selection |
| `MAISO5` | Radial, limiting-law and face/velocity results |
| `MAISO6` | Square-probe readouts and real quadratic sublevel length |
| `MAISO92` | Single-neuron spectrum obstruction |

`lake build` builds the six groups. Use `lake build +MAISPhaseSymmetry` to build just that Lean module and its imports. Run the independent O5 checkpoint after building its dependencies with `lake env lean --trust=0 O5KernelCheckpoint.lean`. For the direct import table with Python 3.11 or newer, run `python audit_imports.py`; pass `--ref` to inspect a fixed Git revision.

## O4 packing and row efficiency

[Threshold transfer](MAISO4Threshold.lean) proves the joint strict-slack criterion on compact domains with continuous Gram coefficients and loss, plus the right-continuous profile and equality tests. Run `lake build +MAISO4Threshold` and `lake env lean --trust=0 MAISO4Threshold.lean`. The [axiom log](../MAIS-O4/review-logs/MAISO4Threshold-trust0.log) covers seven declarations. The full [root formula](../MAIS-O4/FINITE-ROOT-FORMULA.md) uses a classical proof of the signed perturbation and trace calculation.

| Lean theorem | Verified claim |
| --- | --- |
| [`MAIS.O4Continuation.exists_separated_cooptimum`](MAISO4Continuation.lean) | Strict improvements along an approaching sequence on a compact set have a limiting co-optimum outside the locally stable neighborhood. |
| [`MAIS.O4FirstCap.simplex_clipping_gain`](MAISO4FirstCap.lean) | For the stated affine simplex predictions and the shared sparse-uniform product law, the exact clipping-box probability gives a strictly positive total clipping gain for every $n\ge2$ and $0\le S<1$. |
| [`MAIS.O4FirstCap.affine_simplex_loss`](MAISO4FirstCap.lean) | The affine simplex predictions have loss exactly one coordinate variance under the finite product law. |
| [`MAIS.O4FirstCap.clipped_simplex_loss_lt_variance`](MAISO4FirstCap.lean) | Rectification of the affine simplex predictions gives total loss strictly below one coordinate variance. |
| [`MAIS.O4SimplexEncoder.exists_simplex_encoder`](MAISO4SimplexEncoder.lean) | Projecting the coordinate basis to the zero-sum hyperplane gives the simplex Gram matrix in width $n$. |
| [`MAIS.O4RowEfficiency.sum_rowEfficiency_le_trace`](MAISO4RowEfficiency.lean) | For real matrices with $P^\top=P$, $P^2=P$ and $GP=G$, the sum of the squared diagonal entries of $G$ divided by their row squared norms is at most $\operatorname{tr}P$. Zero rows have efficiency zero. |
| [`MAIS.O4RowEfficiency.sum_rowEfficiency_le_rank`](MAISO4RowEfficiency.lean) | The sum of row efficiencies of any finite real square matrix is at most its rank. The proof projects onto the row space and applies the trace bound. |
| [`MAIS.O4RowEfficiency.sum_outer_rowEfficiency`](MAISO4RowEfficiency.lean) | The row efficiencies of every nonzero one-axis Gram sum to one, with each equal to its share of the squared column lengths. |
| [`MAIS.O4RowEfficiency.corank_one_stress`](MAISO4RowEfficiency.lean) | A symmetric stress annihilated by a map with one-dimensional kernel is its trace times the unit kernel outer product. |
| [`MAIS.O4RowEfficiency.three_edge_determinant_budget`](MAISO4RowEfficiency.lean) | A rank-two three-column correlation determinant bounds the shortage of negative spectral radius by the squared positive correlations when one edge is nonnegative. |
| [`MAIS.O4RowEfficiency.three_edge_negative_radius_sq_le`](MAISO4RowEfficiency.lean) | With two negative correlations the squared negative spectral radius is bounded above by one plus the remaining correlation. |
| [`MAIS.O4RowEfficiency.two_block_quadratic_budget`](MAISO4RowEfficiency.lean) | The kernel-vector inequality for two sign blocks bounds the product of their diagonal coefficients by the square of the cross coefficient. |
| [`MAIS.O4RowEfficiency.dense_frame_min_of_rayleigh`](MAISO4RowEfficiency.lean) and [`dense_frame_max_of_scale`](MAISO4RowEfficiency.lean) | The scalar Rayleigh and scale-stationarity bounds give the frame response range for the dense five-column test at \(c=0.999\). |
| [`MAIS.O4RowEfficiency.balanced_efficiency_correction_le`](MAISO4RowEfficiency.lean) | The signed positive-part and ramp corrections have nonpositive sum over three ordered efficiencies totaling at most two. |
| [`MAIS.O4RowEfficiency.rayleigh_ge_of_positive_eigenvector`](MAISO4RowEfficiency.lean) | For symmetric matrices with nonpositive off-diagonal entries, a positive eigenvector selects a least Rayleigh value. |
| [`MAIS.O4RowEfficiency.collinear_pair_imbalance_le`](MAISO4RowEfficiency.lean) and [`collinear_pair_weighted_imbalance_le`](MAISO4RowEfficiency.lean) | The ordinary and efficiency-weighted imbalance bounds for a collinear pair with arbitrary positive length ratio. |
| [`MAIS.ownUniformLoss_of_threshold`](MAISClipping.lean) and [`MAIS.ownUniformLoss_threshold_gap`](MAISClipping.lean) | The exact uniform own-coordinate risk at an interior ReLU threshold and its factorized excess over the best threshold for slope at least one. |
| [`MAIS.integral_clipped_loss_le_of_affine_control`](MAISClipping.lean) | Jensen's inequality for the convex clipping gain bounds the increase in risk from a mean-preserving score perturbation by the corresponding increase in affine risk. |
| [`MAIS.SparseUniform.all_active_integral_le`](MAISSparseUniform.lean) | The expected nonnegative payoff under the sparse product law is at least the dense payoff weighted by the probability that all coordinates are active. |
| [`MAIS.SparseUniform.integral_le_all_active_add_bound`](MAISSparseUniform.lean) | A payoff bound on the unit cube bounds the complementary contribution by the probability of at least one inactive coordinate times that bound. |
| [`MAIS.SparseUniform.integral_ge_of_component_weights`](MAISSparseUniform.lean) | The common lower comparison factor for both coordinate mixture weights transfers to its $m$-th power on the product law. |
| [`MAIS.SparseUniform.two_coordinate_chord_le`](MAISSparseUniform.lean) | Conditional losses when both coordinates are active or both are inactive control the chord error of a two-coordinate risk polynomial. |
| [`MAIS.O4RowEfficiency.pair_risk_derivative_le`](MAISO4RowEfficiency.lean) | The derivative comparison behind the four-line pair-loss floor holds for ordered normalized coefficients with product at most \(2/3\). |
| [`MAIS.O4RowEfficiency.sum_gain_lt_of_row_budgets`](MAISO4RowEfficiency.lean) | Row-dependent corrections with nonpositive total preserve the strict rank-based gain bound. |
| [`MAIS.O4RowEfficiency.opposite_pair_efficiency_gap`](MAISO4RowEfficiency.lean) | The exact efficiency deficit for the opposite pair of lines at the four-line cap. |
| [`MAIS.O4RowEfficiency.opposite_pair_deficit_ge_at_unit_mean`](MAISO4RowEfficiency.lean) | Equalizing the adjacent squared lengths to one gives a lower bound for the four-line opposite-pair deficit under the stated length bounds. |
| [`MAIS.O4RowEfficiency.donor_efficiency_of_small_deficit`](MAISO4RowEfficiency.lean) | In a three-row rank-two comparison, a low-efficiency row and small total deficit force a high-efficiency partner. |
| [`MAIS.O4RowEfficiency.anisotropy_deficit_charge`](MAISO4RowEfficiency.lean) | Completing the square bounds the weighted anisotropy by a multiple of the projection deficit. |
| [`MAIS.O4RowEfficiency.projector_weighted_imbalance_le`](MAISO4RowEfficiency.lean) | For a planar three-row projector, weighting imbalance by relative row efficiency gives the squared factor one third. |
| [`MAIS.O4RowEfficiency.weighted_projector_near_bonus`](MAISO4RowEfficiency.lean) | The degree-sixteen near-region projector inequality with an eighth-power row correction. |
| [`MAIS.O4RowEfficiency.quartet_gain_lt`](MAISO4RowEfficiency.lean) | For rank at most two, the ordinary row tangents and one strict strengthened tangent imply the total four-row gain bound used at the second packing cap. |
| [`MAIS.O4RowEfficiency.quartet_gain_lt_with_pair_slack`](MAISO4RowEfficiency.lean) | The strict four-row bound also holds when a distinct row absorbs the slack in the strengthened tangent. |
| [`MAIS.O4RowEfficiency.endpoint_pair_mixture_lower`](MAISO4RowEfficiency.lean) | In the sparse-pair estimation bound, normalized endpoint weights $a,b\ge k\ge0$ give a between-component variance factor of at least $k/2$. |
| [`MAIS.O4RowEfficiency.nonpositive_offset_gain_derivative_nonneg`](MAISO4RowEfficiency.lean) | The moment inequalities of the profiled row imply a nonnegative gain derivative at nonpositive offsets. |
| [`MAIS.O4RowEfficiency.inactive_own_input_moment_extensions`](MAISO4RowEfficiency.lean) and [`gain_margin_ge_of_moment_bounds`](MAISO4RowEfficiency.lean) | Past the upper clipping endpoint of the own uniform input, the continued square and cross moments bound the true moments in the directions needed for a lower gain-margin polynomial. |
| [`MAIS.O4RowEfficiency.reciprocal_midpoint_le_average`](MAISO4RowEfficiency.lean) | Equalizing the two positive denominators at fixed sum maximizes the paired reciprocal potential used for affine rows. |
| [`MAIS.O4RowEfficiency.weighted_scale_completion`](MAISO4RowEfficiency.lean) | Completing the common-amplitude square leaves the weighted variance of the independently optimal row amplitudes. |
| [`MAIS.O4RowEfficiency.first_cap_lower`](MAISO4RowEfficiency.lean) | An $(n+1)$-by-$(n+1)$ normalized Gram matrix of rank at most $n$ has cap at least $1/n$. |
| [`MAIS.O4RowEfficiency.first_cap_forces_offdiag`](MAISO4RowEfficiency.lean) | At that cap, every absolute off-diagonal entry of the normalized Gram matrix is exactly $1/n$. |
| [`MAIS.O4FirstCap.frontier_eq_below_first_cap`](MAISO4FirstCap.lean) | For $m\ge n>0$ and $0\le c<1/n$, the exact tied frontier is $(m-n)v$ under the sparse-uniform product law. |
| [`MAIS.O4FirstCap.frontier_lt_at_first_cap`](MAISO4FirstCap.lean) | For $m>n\ge2$ and $0\le S<1$, the tied frontier at $1/n$ is strictly below $(m-n)v$. |
| [`MAIS.O4FirstCap.first_cap_le_of_eq_unrestricted`](MAISO4FirstCap.lean) | Any coherence cap attaining the unrestricted value is at least $1/n$ under those hypotheses. |
| [`MAIS.O4FirstCap.frontier_eq_unrestricted_width_one_iff`](MAISO4FirstCap.lean) | At width one with $m>1$ and $0<S<1$, a cap in $[0,1]$ attains the unrestricted value exactly at $c=1$. |

The modules passed targeted Lake builds and direct Lean checks with `--trust=0`. The theorem axiom reports list `propext`, `Classical.choice` and `Quot.sound`.

The first-cap result connects the tied encoder and clipping calculation to the actual constrained infimum, including the effect of adding zero columns. The optimizer comparisons above the first cap and their interval certificates are recorded in the [O4 audit](../A4-AUDIT.md).

## O6 quadratic probes and slices

| Lean theorem | Verified claim |
| --- | --- |
| [`MAIS.O6SquareProbes.readout_surjective`](MAISO6SquareProbes.lean) | The two signed square probes for each pair of input indices give an explicit right inverse to the output readout map. |
| [`MAIS.O6SquareProbes.exists_zero_column_preserving_readout`](MAISO6SquareProbes.lean) | A nontrivial relation between hidden tables lets one remove an output column without changing the readout, as used in the width-nine occupancy analysis. |
| [`MAIS.O6SquareProbes.positiveReadout_surjective`](MAISO6SquareProbes.lean) | A single positive square probe per input pair spans all output tables via its output weights, as used at the high-width mixed minimizer. |
| [`MAIS.O6QuadraticSlices.diagonalCoefficient`](MAISO6QuadraticSlices.lean) | One diagonal restriction of a two-variable quadratic has leading coefficient at least twice the absolute mixed coefficient in the convention $2dxy$. |
| [`MAIS.O6QuadraticSlices.squareWindow_volume_le`](MAISO6QuadraticSlices.lean) | The real set $\{x:|x^2-h|\le\delta\}$ has Lebesgue volume at most $2\sqrt{2\delta}$ for every $\delta\ge0$. |
| [`MAIS.O6QuadraticSlices.quadraticWindow_volume_le`](MAISO6QuadraticSlices.lean) | For $a\ne0$, the real set $\{x:|ax^2+bx+c|\le\delta\}$ has volume at most $2\sqrt{2\delta/|a|}$ by completing the square and translation invariance. |
| [`MAIS.O6QuadraticSlices.outerProduct_cross_support`](MAISO6QuadraticSlices.lean) | The cross block of a symmetric outer product with diagonal left and right blocks has at most one nonzero entry. |
| [`MAIS.O6QuadraticSlices.compression_cross_support`](MAISO6QuadraticSlices.lean) | The linearized block constraints at a singleton phase force the cross block to vanish away from the singleton. |
| [`MAIS.O6QuadraticSlices.productWindow_slice_volume`](MAISO6QuadraticSlices.lean) | For $x\ne0$, the slice $\{y:|xy+c|\le\delta\}$ has length $2\delta/|x|$ when $\delta\ge0$. |
| [`MAIS.O6FourierShapes.doubled_right_eq`](MAISO6FourierShapes.lean) | The reflected identity for the trace-corrected doubled codes. |
| [`MAIS.O6FourierShapes.mean_plane_defect_det`](MAISO6FourierShapes.lean) | The determinant of the difference between the orthogonal auxiliary and principal mean maps. |
| [`MAIS.O6FourierShapes.doubled_phase_increments_eq_zero`](MAISO6FourierShapes.lean) | The two transverse doubled phase tests determine ratio and angle increments. |

The probe and slice modules passed `lake build MAISO6`. All three modules passed direct `lean --trust=0` checks. The axiom reports list `propext`, `Classical.choice` and `Quot.sound`. The remaining formalization steps for the [high-width proof](../MAIS-O6/HIGH-WIDTH-COUNTEREXAMPLE.md) are product-cube integration and the Gaussian characteristic-function estimate, the regular parameter construction in the existing O6 statement, and the deductions for the local volume exponent. The [upstream O6 problem statement](https://github.com/cslib-community/cslib-frontier/pull/8874) supplies the network and LLC definitions and the theorem for using a certified separation.

## O48 and O49 clipping witnesses

[MAISClipping.lean](MAISClipping.lean) defines the two-feature expectation by
integrating against the four components of the independent sparse-uniform
input law. The components are the atom at `(0,0)`, the two singleton axes,
and the uniform square. The proof evaluates the required real integrals.

| Lean theorem | Verified claim |
| --- | --- |
| `MAIS.mean_prediction_loss` | The error of predicting one sparse-uniform coordinate by its mean equals its variance. |
| `MAIS.clipped_pair_bound` | The clipped opposite projection improves the affine loss by at least `(1-s)·s^4/6`. |
| `MAIS.scaled_pair_expectation`, `MAIS.scaled_pair_optimal_value` | The zero-bias opposite pair has the stated quadratic loss at each nonnegative scale and the stated value at the chosen scale. |
| `MAIS.o48_near_alignment_witness` | Given `2 ≤ k < m` and positive alignment tolerance, an explicit shared-anchor decoder produces the clipped pair predictions. The loss expression for `r = min(k-1,m-k)` pairs is at least `r·(1-s)·s^4/6` below the aligned baseline. |
| `MAIS.o49_block_witness` | With `n > 0` tied opposite pairs and any number of mean-predicted coordinates, actual pair weights and equal biases make the block loss strictly less than both proposed costs. |

The clipping module supplies block calculations. The aligned-optimum and right-limit arguments, and the literal one-neuron local-minimum examples, are checked in the separate O48 modules listed below. The Lean theorems use explicit block loss expressions. The O49
rank-one partition, recovery classification, and high-sparsity optimizer
results remain outside this formalization.

## Replay

With the pinned Lean toolchain on PATH, run these commands in this directory.

```sh
lake exe cache get
lake build
```

[verification.txt](verification.txt) records the local compilation against an
existing build of the same pinned mathlib revision. The replay emits an
`.olean` and prints the dependencies of the headline results.

The [A5 formalization](DECAY.md) is a separate module in the same Lake project.

The [O44(1) quantitative formalization](COHERENCE.md) verifies the planar
frame estimates and pair integral in a third module.

[O48 part (2)](ALIGNMENT.md) has an end-to-end Lean theorem for the literal non-strict local minima at width one. The stronger full-rank classical examples use a different network.

[O48 part (1)](ALIGNMENT-FRONTIER.md) proves the exact baseline and zero positive-width impurity threshold on the full sparse-uniform product law, using the [two-coordinate tilted projector](TILTED-PAIR.md).

[The finite-group cross-entropy objective](DECAY-OBJECTIVE.md) checks the static threshold, unique zero optimum at and above criticality, and attained nonzero minima at positive subcritical decay.

[The accurate coset circuits](COSET-SELECTION.md) verify exact ReLU scores and margins on all S5 multiplication inputs at the common decay, with all 128 gates used. The selection and attraction proofs are given in the manuscript.

[O51 balanced-pair exclusion](PHASE-SYMMETRY.md) treats unequal importance, positive penalty and arbitrary biases in the physical two-feature loss.

[The O49 three-feature certificate](EXTRA-STORAGE.md) integrates all eight supports and certifies that dropping a column loses at the explicit three-feature parameters. [The O45 singleton ray calculation](PLANAR-CODING.md) evaluates its population gain and characterizes diagonal equality; the multiray dictionary conclusions have classical proofs. [The O92 spectral obstruction](O92-SPECTRUM.md) verifies the finite addition table, limiting extremum constraints and the exclusion of a single Fourier class under the named trajectory hypotheses.

The [O5 selection support](MAISSelectionSupport.lean) verifies the ReLU spike correlation and norm for every nontrivial finite group, the finite character-weight comparison under the regular-character identity, and the sign of the scalar loss barrier derivative given the trajectory identity. The [O5 endpoint estimate](MAISSelectionEndpoint.lean) proves the face spectral-gap bound for finite weighted eigenvalue data. [Support compiler evidence](verification-selection-support.txt) · [endpoint compiler evidence](verification-selection-endpoint.txt). The Clarke trajectory, probability and asymptotic arguments are classical.

The [O51 local boundary module](MAISO51LocalBoundary.lean) proves the unique bias minima and sign comparison, exact ReLU moments and clipping correction, rational jet and cubic threshold identity, and the unique interior root of the projected polynomial. The link between that polynomial and the fourth-order coefficient, the fourth- and fifth-order signs, and the stability conclusion remain in the classical proof and Python checker. [O51 compiler evidence](verification-o51-local-boundary.txt).

[O5 kernel verification checkpoint](O5-KERNEL-SCOPE.md) tracks the actual dynamical, finite and measure-theoretic declarations against the end-to-end publication requirement.
