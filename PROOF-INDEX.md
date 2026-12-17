# Original v1 claim to Lean theorem crosswalk

## §1: observable

- `O5ActualProjection.lean`, `MAIS.O5Regular.weight_is_paper_projection`, and `paper_projection`: actual complete finite catalog of nontrivial complex irreducible characters, conjugate pairs as classes, actual relative L²-projection norm on the centered normalized uniform logit table, zero logit convention. Uniform product inner product has the manuscript's normalizing factor; not a substitute probe.

## §2: ReLU existence

- `O5OriginalStatements.lean`, `MAIS.O5OriginalStatements.original_relu_terminal` and `original_relu_normalized_terminal`: each original complete integral Clarke trajectory has eventually zero centered logits or tends to a unit-norm relative logit tensor; no probabilistic hypothesis is needed for this deterministic assertion.
- Parameter convergence via ReLU active-face analytic restrictions: `relu_parameter_limit_of_analytic_slope` (module and declaration namespace `MAIS.O5ReluAnalyticSlope`); exact generic donor supplied at the real endpoint. Nonzero critical endpoint is `terminal_nonzero_parameter`; nonresonant finite descending gate-face spectra and cancellations are `terminalLogits_on_nonresonant_zero_collapse`; resonant normalized physical angle case is `MAIS.O5ResonantEndpoint.terminalLogits_on_resonant_zero_collapse`. Auxiliary relative/resonant estimates connect to the actual trajectory, not substituted ODEs.
- `MAIS.O5OriginalStatements.original_relu_ae_key_stabilization` gives almost-sure eventual equality to the thresholded limiting key set off the countable atom set; `MAIS.O5Native.original_relu_selection` adds the convergence in every event's actual Gaussian key law at genuine real times.

## §3: quantitative non-determinism

- `MAIS.O5OriginalStatements.original_relu_empty_bounds_all_times` keeps both explicit masses at every nonnegative real time and throughout the original strict small-cutoff interval, irrespective of the atom exceptions. `O5OffProbability.lean` checks exact all-off orthant mass, and `O5Quantitative.lean` verifies the explicit Gaussian cube lower bound p1 inside the persistent nonempty basin. These are not approximations or equality claims about the total empty probability.
- `MAIS.O5Native.original_relu_selection` carries the same bounds and non-Dirac conclusion to the actual limiting law at all nonexceptional thresholds in that interval. A fixed measurable choice of complete trajectories is an input, exactly as in the paper.

## §4: quadratic existence and full support

- `MAIS.O5OriginalStatements.original_square_normalized_terminal` gives exact physical normalized terminal dichotomy for each original complete squared-activation path; all rates strictly positive. The certified constructive reduction uses the actual inverse-time polynomial lift and finite Lie-ideal/Taylor-jet dichotomy instead of assuming existence of some arbitrary analytic extension or a fixed leading coefficient. The actual nonzero critical logit case is also included.
- `MAIS.O5Native.original_square_selection` gives actual real-time weight convergence, countable exceptional thresholds, convergence of every event's law, and strict positive limiting mass for each requested subset under the original small positive cutoff. `O5QuadraticAllPatterns.lean` constructs each true strict witness, including the empty-key case; measure support comes from the actual Gaussian-positive open neighborhood and the actual deterministic dynamics.
- In §§2–4, `MAIS.O5OriginalEdgeCases.trivial_group_law` handles the separate trivial-group case directly: actual catalog keys are empty, and the probability law is `dirac ∅` for every seed distribution, every time and every cutoff.

## §5: exact nonabelian example and broader bound

- `MAIS.O5Regular.grouped_physical_rankM_bound` gives the actual arbitrary-width, grouped spectral ceiling `sqrt(class size * width)/degree` for either activation on the original table. No external rank computation or floating certificate is assumed.
- `MAIS.O5Regular.SL2_F512_finite_cutoff_law` gives precisely the delta-empty law at cutoff 1/200 on the original width-one model for both activations. It is universally quantified over every parameter map and probability space, so apply to the Gaussian family at each time separately and the law is constant thereafter (hence its limit equals the same Dirac law). No differential equation needs solving for this example.
- `MAIS.O5OriginalEdgeCases.catalog_degree_charTwo` proves the actual degree ceiling input for any finite characteristic-two field; `prescribed_positive_cutoff_examples` then changes the group to supply the same emptiness at any specified positive cutoff. Does not assert emptiness on an interval adjoining zero for a single fixed group.

None of these theorems claims a distribution on a regime with several competing detectable nonempty classes. The Gaussian laws concern a fixed measurable choice of complete paths, not a prior over path choices or a new global selector-existence theorem.

The Comparator additionally checks `MAIS.O5Regular.catalog`, the existing supporting theorem establishing the irreducible-character catalog with uniqueness-of-degree and weighted sum properties. The Challenge specifies its original statement; the unchanged Solution supplies the proof. It is not an extra paper result or hypothesis.
