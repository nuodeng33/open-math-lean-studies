import LogRank

/-! Verify the axioms and proof dependencies of the public results. -/

open Lean

#print axioms LogRankConjecture.log_lower_bound
#print axioms LogRank.computes_rank_succ
#print axioms LogRank.finite_reduction
#print axioms LogRank.computes_of_covers
#print axioms LogRank.claim_iff_polyCost
#print axioms LogRank.claim_iff_covers
#print axioms LogRank.claim_iff_menus
#print axioms LogRank.claim_iff_width
#print axioms LogRank.claim_iff_half
#print axioms LogRank.menus_iff_half
#print axioms LogRank.menu_gap_of_failed_direction
#print axioms LogRank.MenuObservation.half
#print axioms LogRank.MenuObservation.gap
#print axioms LogRank.balancedRank_drop
#print axioms LogRank.balancedRank_zero
#print axioms LogRank.balanced_direction_of_covers
#print axioms LogRank.computes_balanced_strip_of_covers
#print axioms LogRank.computes_cover_rank
#print axioms LogRank.computes_cover_height
#print axioms LogRank.claim_iff_patch
#print axioms LogRank.SinglePatch.claim
#print axioms LogRank.features_exposes_iff
#print axioms LogRank.Detectable.binomial
#print axioms LogRank.claim_iff_stable
#print axioms LogRank.stable_iff_menus
#print axioms LogRank.claim_iff_dense_drop
#print axioms LogRank.Stable.polynomial_support
#print axioms LogRank.Stable.patch_one_lower
#print axioms LogRank.index_halving_gap
#print axioms LogRank.index_half
#print axioms LogRank.index_half_row_upper
#print axioms LogRank.twin_tradeoff
#print axioms LogRank.rich_rows
#print axioms LogRank.rich_either
#print axioms LogRank.TwinMinor.rows_bound
#print axioms LogRank.count_sums
#print axioms LogRank.TwinMinor.direction_or_large
#print axioms LogRank.TwinMinor.computes_maxOrder
#print axioms LogRank.Stable.patch_no_loss
#print axioms LogRank.Stable.all_degree_obstruction
#print axioms LogRank.claim_iff_cubic
#print axioms LogRank.claim_iff_free_approx
#print axioms LogRank.claim_iff_real_menu
#print axioms LogRank.claim_iff_real_approx
#print axioms LogRank.claim_iff_quarter
#print axioms LogRank.freeMenu_advantage_iff
#print axioms LogRank.RealMenu.independent_approx
#print axioms LogRank.rank_round
#print axioms LogRank.claim_iff_local_basis
#print axioms LogRank.claim_iff_sparse_edits
#print axioms LogRank.claim_iff_linear_approx
#print axioms LogRank.claim_iff_tube
#print axioms LogRank.EuclideanFit.menu
#print axioms LogRank.energy_basis
#print axioms LogRank.Sparse.Edits.direction
#print axioms LogRank.sparse_rank_block
#print axioms LogRank.Stable.no_local_basis
#print axioms LogRank.SparseBasisApprox.drop
#print axioms LogRank.Stable.clipped_barrier
#print axioms LogRank.Greedy.select
#print axioms LogRank.Greedy.strip_of_edits
#print axioms LogRank.Sparse.Edits.greedy_menu
#print axioms LogRank.Stable.greedy_rigidity
#print axioms LogRank.Sparse.Rule.greedy_stable
#print axioms LogRank.Sparse.Rule.greedy_protocol
#print axioms LogRank.ZeroBlock.weighted
#print axioms LogRank.ZeroBlock.half
#print axioms LogRank.ZeroBlock.agreement
#print axioms LogRank.Sparse.Edits.zero_menu
#print axioms LogRank.Sparse.Rule.zero_protocol
#print axioms LogRank.Scores.covered_sum
#print axioms LogRank.Scores.extract
#print axioms LogRank.Ridge.least_squares
#print axioms LogRank.Ridge.score_rank
#print axioms LogRank.Ridge.batch_descent
#print axioms LogRank.polynomial_strip
#print axioms LogRank.AllBatches.menu
#print axioms LogRank.claim_iff_batch
#print axioms LogRank.Sample.host_to_pairs
#print axioms LogRank.Sample.validation
#print axioms LogRank.Sample.large_strip
#print axioms LogRank.Sample.rigid_of_stable
#print axioms LogRank.Sample.Rigid.communication
#print axioms LogRank.claim_iff_fixed_square
#print axioms LogRank.claim_iff_exact_square
#print axioms LogRank.not_claim_iff_rigid
#print axioms LogRank.Caps.cover_step
#print axioms LogRank.Caps.Certificate.menu
#print axioms LogRank.ProductGrowth.small_growth
#print axioms LogRank.ProductGrowth.control_on_support
#print axioms LogRank.SmallProduct.menu
#print axioms LogRank.Stable.product_obstruction
#print axioms LogRank.PolyProduct.claim
#print axioms LogRank.Ridge.kerScore_scale
#print axioms LogRank.kernel_net
#print axioms LogRank.kernel_menu
#print axioms LogRank.Relations.specialize
#print axioms LogRank.Relations.Encoded.of_dim
#print axioms LogRank.Deficit.menu
#print axioms LogRank.Stable.expands
#print axioms LogRank.claim_iff_relations
#print axioms LogRank.claim_iff_product_choice
#print axioms LogRank.ProductGrowth.thick_set
#print axioms LogRank.Relations.Encoded.size
#print axioms LogRank.Exceptional.Locked.expands
#print axioms LogRank.Exceptional.Locked.outside
#print axioms LogRank.Exceptional.outside_of_stable
#print axioms LogRank.Exceptional.pad_thin
#print axioms LogRank.Exceptional.claim_iff_exceptional
#print axioms LogRank.ProductGrowth.maximal_pencil
#print axioms LogRank.ProductGrowth.short_saturation
#print axioms LogRank.ProductGrowth.all_orders
#print axioms LogRank.power_kernel_menu
#print axioms LogRank.measured_menu
#print axioms LogRank.projection_menu
#print axioms LogRank.Stable.projected_expansion
#print axioms LogRank.Expanding.mixed
#print axioms LogRank.not_claim_iff_joint
#print axioms LogRank.Paired.budget_cut
#print axioms LogRank.Paired.square_cut
#print axioms LogRank.Paired.small_loss
#print axioms LogRank.Paired.flag_bound
#print axioms LogRank.Paired.light_of_outside
#print axioms LogRank.Paired.strip_bound
#print axioms LogRank.Paired.band
#print axioms LogRank.Paired.pivot_exists
#print axioms LogRank.Paired.Pivot.product
#print axioms LogRank.Paired.coupled_fill
#print axioms LogRank.Paired.paired_powers
#print axioms LogRank.Paired.rate
#print axioms LogRank.Paired.paired_rate
#print axioms LogRank.Dilute.Bound.product
#print axioms LogRank.Dilute.fiber_lower
#print axioms LogRank.Dilute.rank_mirror
#print axioms LogRank.Dilute.mirror_bound
#print axioms LogRank.Dilute.Keeps.product
#print axioms LogRank.Dilute.many_mirrors
#print axioms LogRank.Dilute.claim_iff_test
#print axioms LogRank.Paired.Pivot.free
#print axioms LogRank.Paired.Least.size
#print axioms LogRank.Paired.universal_of_generators
#print axioms LogRank.Paired.common_of_bound
#print axioms LogRank.Paired.claim_iff_list
#print axioms LogRank.Paired.joint_interval
#print axioms LogRank.Paired.forced_zero
#print axioms LogRank.Positive.Cost.separable
#print axioms LogRank.Positive.Wins.extract
#print axioms LogRank.Positive.Wins.drop
#print axioms LogRank.Positive.claim_iff_scores
#print axioms LogRank.Positive.signed_drop
#print axioms LogRank.Positive.claim_iff_signed
#print axioms LogRank.Positive.Edge.average
#print axioms LogRank.Positive.edge_scores
#print axioms LogRank.Positive.Edge.drop
#print axioms LogRank.Positive.claim_iff_edge
#print axioms LogRank.Positive.symmetric_dual
#print axioms LogRank.Positive.failure_iff_balance
#print axioms LogRank.Unified.Spread.product
#print axioms LogRank.Unified.guarded_power
#print axioms LogRank.Unified.Guard.joint
#print axioms LogRank.Unified.Guard.heavy
#print axioms LogRank.Unified.Guard.lists
#print axioms LogRank.Unified.Combined.special
#print axioms LogRank.Unified.failure_iff_family
#print axioms LogRank.Coupling.supplies
#print axioms LogRank.Coupling.Supply.matching
#print axioms LogRank.Coupling.all_priors
#print axioms LogRank.Coupling.law_heavy
#print axioms LogRank.Coupling.failure_iff_couplings
#print axioms LogRank.Coupling.failure_iff_uniform
#print axioms LogRank.Masking.joint
#print axioms LogRank.Masking.reserve
#print axioms LogRank.Masking.select
#print axioms LogRank.Masking.avoid
#print axioms LogRank.Masking.claim_iff_discount
#print axioms LogRank.Masking.failure_iff_exclusion
#print axioms LogRank.BinaryGrowth.lower
#print axioms LogRank.BinaryGrowth.point_bound
#print axioms LogRank.BinaryGrowth.generated_bits
#print axioms LogRank.BinaryGrowth.gram_fills
#print axioms LogRank.BinaryGrowth.gram_bits
#print axioms LogRank.BinaryGrowth.correction
#print axioms LogRank.BinaryGrowth.inertia_bits
#print axioms LogRank.Weighted.lower
#print axioms LogRank.Weighted.bound
#print axioms LogRank.Weighted.protocol
#print axioms LogRank.Weighted.rectangular
#print axioms LogRank.Weighted.inertia
#print axioms LogRank.SignTest.Feasible.split
#print axioms LogRank.SignTest.rounded
#print axioms LogRank.SignTest.positive_cost
#print axioms LogRank.SignTest.Separates.extract
#print axioms LogRank.SignTest.direction
#print axioms LogRank.SignTest.Available.protocol
#print axioms LogRank.SignTest.Separates.protocol
#print axioms LogRank.OrthogonalBound.make
#print axioms LogRank.OrthogonalBound.piece
#print axioms LogRank.OrthogonalBound.levels
#print axioms LogRank.OrthogonalBound.root_rank
#print axioms LogRank.SparsePhase.cost_piece
#print axioms LogRank.SparsePhase.step
#print axioms LogRank.SparsePhase.finish
#print axioms LogRank.SparsePhase.half
#print axioms LogRank.SparsePhase.root
#print axioms LogRank.Correlation.Calibrated.moment
#print axioms LogRank.Correlation.Calibrated.exceeds
#print axioms LogRank.Correlation.start
#print axioms LogRank.Correlation.All.protocol
#print axioms LogRank.Correlation.power_protocol
#print axioms LogRank.CorrectionPower.size
#print axioms LogRank.CorrectionPower.structure_protocol
#print axioms LogRank.CorrectionPower.result
#print axioms LogRank.CorrectionPower.spectral
#print axioms LogRank.Correlation.Calibrated.mass
#print axioms LogRank.Correlation.Calibrated.strong
#print axioms LogRank.Correlation.alternative
#print axioms LogRank.Correlation.not_claim_iff_packed
#print axioms LogRank.Signal.Scheme.required
#print axioms LogRank.Signal.Rule.protocol
#print axioms LogRank.Signal.claim_iff_signal
#print axioms LogRank.Signal.tilted
#print axioms LogRank.Signal.Opt.mixed
#print axioms LogRank.Signal.Quiet.ratio
#print axioms LogRank.Signal.product_witness
#print axioms LogRank.Signal.EntropyTest.claim
#print axioms LogRank.Signal.Restrained.cost
#print axioms LogRank.Signal.claim_iff_entropy
#print axioms LogRank.Signal.interaction_square
#print axioms LogRank.Signal.profitable_response
#print axioms LogRank.Signal.claim_iff_reverse
#print axioms LogRank.Signal.claim_iff_reciprocal
#print axioms LogRank.Signal.Pays.scale
#print axioms LogRank.Signal.Restrained.protocol_log
#print axioms LogRank.Signal.claim_iff_charge
#print axioms LogRank.Signal.Restrained.proxy_bound
#print axioms LogRank.Signal.Restrained.rank_energy
#print axioms LogRank.Signal.Restrained.rigidity
#print axioms LogRank.Signal.Fits.protocol
#print axioms LogRank.Signal.Fits.observed
#print axioms LogRank.Signal.observed_gap
#print axioms LogRank.Signal.minimal_menu
#print axioms LogRank.Signal.budget_menu
#print axioms LogRank.Signal.claim_iff_budget
#print axioms LogRank.Signal.Quiet.transfer
#print axioms LogRank.Signal.Opt.squared_likelihood
#print axioms LogRank.Signal.Quiet.floor
#print axioms LogRank.Signal.aligned_block
#print axioms LogRank.Signal.Separates.protocol
#print axioms LogRank.Grid.DenseErrors.bound
#print axioms LogRank.Grid.sample
#print axioms LogRank.Grid.Ramsey.protocol
#print axioms LogRank.Grid.claim_iff_test
#print axioms LogRank.Grid.GraphAt.atSize
#print axioms LogRank.Grid.claim_iff_graph
#print axioms LogRank.Grid.GraphAt.direct
#print axioms LogRank.Grid.SquareAt.sharp
#print axioms LogRank.Grid.claim_iff_scale
#print axioms LogRank.Grid.DenseErrors.sample_many
#print axioms LogRank.Grid.Shared.protocol
#print axioms LogRank.Grid.all_layers
#print axioms LogRank.Grid.claim_iff_log_clique
#print axioms LogRank.Grid.claim_iff_every_layer
#print axioms LogRank.Grid.Often.shared
#print axioms LogRank.Grid.fixed_cost
#print axioms LogRank.Grid.failure_fixed
#print axioms LogRank.FourTree.network_rank
#print axioms LogRank.FourTree.influence
#print axioms LogRank.FourTree.batch
#print axioms LogRank.FourTree.spent_moment
#print axioms LogRank.FourTree.refresh_price
#print axioms LogRank.FourTree.panel_price
#print axioms LogRank.FourTree.event_many
#print axioms LogRank.FourTree.construct
#print axioms LogRank.FourTree.rank_ramsey
#print axioms LogRank.FourTree.not_fixed
#print axioms LogRank.FourTree.logarithmic
#print axioms LogRank.FourTree.power_bound
#print axioms LogRank.FourTree.limit_example
#print axioms LogRank.FourTree.graph_rank
#print axioms LogRank.FourTree.pattern_upper
#print axioms LogRank.FourTree.two_color_sample
#print axioms LogRank.FourTree.ramsey_graph
#print axioms LogRank.FourTree.ramsey_power
#print axioms LogRank.FourTree.ramsey_example
#print axioms LogRank.FourTree.near_index
#print axioms LogRank.FourTree.Combines.defect
#print axioms LogRank.FourTree.Combines.ranks
#print axioms LogRank.FourTree.competition
#print axioms LogRank.Queries.Via.upper
#print axioms LogRank.Queries.separation
#print axioms LogRank.Orbit.delta_rank
#print axioms LogRank.Orbit.sensitivity_rank
#print axioms LogRank.Address.Rule.compress
#print axioms LogRank.Address.Free.bound
#print axioms LogRank.Profile.color_vc
#print axioms LogRank.Address.Rule.clusters
#print axioms LogRank.Address.shared
#print axioms LogRank.Address.claim_iff_addresses
#print axioms LogRank.Contexts.Describes.clusters
#print axioms LogRank.Contexts.Supplied.clusters
#print axioms LogRank.Contexts.Selector.selector
#print axioms LogRank.Contexts.Selector.unavoidable
#print axioms LogRank.Contexts.Selector.gap
#print axioms LogRank.Contexts.Selector.prices
#print axioms LogRank.Contexts.Probes.rank_graph
#print axioms LogRank.Contexts.Probes.tradeoff
#print axioms LogRank.Contexts.Probes.barrier

#print axioms LogRank.Compression.crossed_contraction
#print axioms LogRank.Jet.advance
#print axioms LogRank.Square.advance_price
#print axioms LogRank.Square.refit_double
#print axioms LogRank.Rounds.passes
#print axioms LogRank.Rounds.reduce_cost
#print axioms LogRank.Rounds.uniform_protocol
#print axioms LogRank.Rounds.all_caps
#print axioms LogRank.Rounds.subpolynomial
#print axioms LogRank.Jet.crossed_contraction_rank
#print axioms LogRank.Jet.advance_rank
#print axioms LogRank.Rounds.explicit_protocol
#print axioms LogRank.Rounds.power_inequality
#print axioms LogRank.Rounds.rate

#print axioms LogRank.ParityGrid.moment_grid
#print axioms LogRank.ParityGrid.mean_collision
#print axioms LogRank.ParityGrid.hits_moment
#print axioms LogRank.ParityGrid.protocol_price
#print axioms LogRank.ParityGrid.panel_bound
#print axioms LogRank.ParityGrid.defeats
#print axioms LogRank.ParityGrid.tensor_floor
#print axioms LogRank.ParityGrid.tree_protocol
#print axioms LogRank.ParityGrid.critical_depth
#print axioms LogRank.ParityGrid.matched_scales
#print axioms LogRank.ParityGrid.arbitrarily_large
#print axioms LogRank.ParityGrid.necessary_exponent
#print axioms LogRank.ParityGrid.claim_with_floor

#print axioms LogRank.BlockLift.independence
#print axioms LogRank.BlockLift.spectral_lower
#print axioms LogRank.BlockLift.tapes
#print axioms LogRank.BlockLift.depth_lower
#print axioms LogRank.BlockLift.width_upper
#print axioms LogRank.BlockLift.cover_debit
#print axioms LogRank.BlockLift.family_exists
#print axioms LogRank.BlockLift.claim_with_two
#print axioms LogRank.BlockLift.first_budget
#print axioms LogRank.BlockLift.Family.robust_gap
#print axioms LogRank.BlockLift.Family.quadratic
#print axioms LogRank.BlockLift.necessary_two
#print axioms LogRank.BlockLift.beyond_square_price
#print axioms LogRank.BlockLift.weighted_area
#print axioms LogRank.BlockLift.cover_card
#print axioms LogRank.BlockLift.expensive_both
#print axioms LogRank.BlockLift.cheap_twist
#print axioms LogRank.BlockLift.patch_size
#print axioms LogRank.BlockLift.noisy_visible
#print axioms LogRank.BlockLift.many_panels
#print axioms LogRank.BlockLift.switch_exists
#print axioms LogRank.BlockLift.switch_deleted
#print axioms LogRank.BlockLift.stable_family
#print axioms LogRank.BlockLift.unbounded_resistance
#print axioms LogRank.BlockLift.Resistant.gap
#print axioms LogRank.BlockLift.panel_cost
#print axioms LogRank.BlockLift.resists
#print axioms LogRank.BlockLift.switch_profile
#print axioms LogRank.BlockLift.hard_of_resists

#print axioms LogRank.Jet.damp_advance_rank
#print axioms LogRank.Rounds.scaled_passes
#print axioms LogRank.Square.refit_deep
#print axioms LogRank.Rounds.deep_round
#print axioms LogRank.Rounds.deep_protocol
#print axioms LogRank.Rounds.deep_power
#print axioms LogRank.Rounds.deep_uniform

#print axioms LogRank.Jet.crossed_contraction_supported
#print axioms LogRank.Jet.skew_cut_contractive
#print axioms LogRank.Square.refit_deep_fast
#print axioms LogRank.Square.Fast.inverse
#print axioms LogRank.Grade.advance
#print axioms LogRank.Grade.passes
#print axioms LogRank.Grade.recover
#print axioms LogRank.Grade.advance_fit
#print axioms LogRank.Grade.protocol
#print axioms LogRank.Grade.power_bound
#print axioms LogRank.Grade.uniform

#print axioms LogRank.NilTest.blind_projection
#print axioms LogRank.NilTest.failure_at
#print axioms LogRank.NilTest.late_boolean

#print axioms LogRank.NilTest.linear_obstruction
#print axioms LogRank.NilTest.linear_inverse_obstruction
#print axioms LogRank.NilTest.CoversFits.card
#print axioms LogRank.NilTest.CoversInverse.card
#print axioms LogRank.NilTest.covers_range
#print axioms LogRank.NilTest.covers_inverse_range

#print axioms LogRank.NilTest.minimum_iff
#print axioms LogRank.NilTest.min_empty_iff
#print axioms LogRank.NilTest.CoversMin.card
#print axioms LogRank.NilTest.CoversMin.two_mem
#print axioms LogRank.NilTest.min_range

#print axioms LogRank.PairTest.from_two
#print axioms LogRank.PairTest.minimum_to_eleven
#print axioms LogRank.PairTest.one_order_iff
#print axioms LogRank.PairTest.only_two_iff

#print axioms LogRank.Horizon.uniform
#print axioms LogRank.Horizon.power_bound
#print axioms LogRank.Horizon.minimum_cover
#print axioms LogRank.Horizon.minimum_even

#print axioms LogRank.Exchange.common_gap
#print axioms LogRank.Exchange.variable_gaps
#print axioms LogRank.Exchange.uniform_bound
#print axioms LogRank.Exchange.variable_bound

#print axioms LogRank.Gap.linear_iff_clog
#print axioms LogRank.Gap.unbounded
#print axioms LogRank.Gap.logarithmic

#print axioms LogRank.Bands.test_iff
#print axioms LogRank.Bands.moments_iff
#print axioms LogRank.Bands.sharp
#print axioms LogRank.Bands.filtered
#print axioms LogRank.Exchange.square_bound

#print axioms LogRank.Translates.binary
#print axioms LogRank.Translates.optimal
#print axioms LogRank.Translates.price

#print axioms LogRank.Translates.sparse_difference
#print axioms LogRank.Translates.sampled_protocol
#print axioms LogRank.Translates.binary_binomial
#print axioms LogRank.Translates.binary_power
#print axioms LogRank.Translates.comparison

#print axioms LogRank.Spread.inverse
#print axioms LogRank.Spread.coset
#print axioms LogRank.Spread.density
#print axioms LogRank.Spread.protocol_bound
#print axioms LogRank.Spread.derivative_protocol
#print axioms LogRank.Spread.characterization
#print axioms LogRank.Spread.Extended.protocol
#print axioms LogRank.Spread.barrier
#print axioms LogRank.Spread.two_sides
#print axioms LogRank.Spread.lookup_menus
#print axioms LogRank.Spread.coupled_extensions

#print axioms LogRank.Periods.increment
#print axioms LogRank.Periods.prepare
#print axioms LogRank.Periods.union_increment
#print axioms LogRank.Periods.large
#print axioms LogRank.Periods.binary_protocol
#print axioms LogRank.Periods.public_bound
#print axioms LogRank.Periods.generated
#print axioms LogRank.Periods.average
#print axioms LogRank.Periods.average_converse
#print axioms LogRank.Periods.seen_iff
#print axioms LogRank.Periods.visible_protocol
#print axioms LogRank.Periods.all_but
#print axioms LogRank.Periods.claim_iff_observed

#print axioms LogRank.Motion.common_list
#print axioms LogRank.Motion.alternate
#print axioms LogRank.Motion.binary
#print axioms LogRank.Motion.private_action
#print axioms LogRank.Motion.public_gap
#print axioms LogRank.Motion.navigation
#print axioms LogRank.Motion.private_set
#print axioms LogRank.Motion.private_observed
#print axioms LogRank.Motion.mean_private
#print axioms LogRank.Motion.mean_full
#print axioms LogRank.Motion.grows_price
#print axioms LogRank.Switchboard.rank_board
#print axioms LogRank.Switchboard.misses
#print axioms LogRank.Switchboard.Extends.count
#print axioms LogRank.Switchboard.obstruction
#print axioms LogRank.Switchboard.inherited
#print axioms LogRank.Switchboard.Costly.lower
#print axioms LogRank.Switchboard.examples

#print axioms LogRank.Axis.Includes.split
#print axioms LogRank.Axis.Split.quiet
#print axioms LogRank.Axis.Split.uniform
#print axioms LogRank.Axis.panels
#print axioms LogRank.Axis.examples
#print axioms LogRank.Fibre.two_cubes
#print axioms LogRank.Fibre.plan
#print axioms LogRank.Fibre.models
#print axioms LogRank.Fibre.blocked_rate
#print axioms LogRank.Fibre.routing
#print axioms LogRank.Fibre.rare
#print axioms LogRank.Fibre.signed_recovery
#print axioms LogRank.Fibre.all_tables
#print axioms LogRank.Slice.prepare
#print axioms LogRank.Slice.exception
#print axioms LogRank.Slice.containment
#print axioms LogRank.Slice.all_tables
#print axioms LogRank.Slice.examples

#print axioms LogRank.Relay.Typical.protocol
#print axioms LogRank.Relay.typical
#print axioms LogRank.Relay.result
#print axioms LogRank.Relay.copies
#print axioms LogRank.Relay.sparse
#print axioms LogRank.Relay.almost_all
#print axioms LogRank.Relay.uniform
#print axioms LogRank.Relay.stable
#print axioms LogRank.Relay.examples

#print axioms LogRank.Polar.fifteen
#print axioms LogRank.Polar.adaptive
#print axioms LogRank.Polar.local_bound
#print axioms LogRank.Subtable.full
#print axioms LogRank.Subtable.few_fails
#print axioms LogRank.Subtable.hard
#print axioms LogRank.Subtable.compact
#print axioms LogRank.Subtable.claim_iff_one_length
#print axioms LogRank.Polar.shifts

#print axioms LogRank.Evasive.total
#print axioms LogRank.Evasive.maximal
#print axioms LogRank.Evasive.list_of_failure
#print axioms LogRank.Evasive.claim_iff_one_bit
#print axioms LogRank.Evasive.witness
#print axioms LogRank.Evasive.restriction
#print axioms LogRank.Evasive.claim_iff_crowded
#print axioms LogRank.Evasive.claim_iff_observed
#print axioms LogRank.Evasive.claim_iff_either

#print axioms LogRank.Resilient.rate
#print axioms LogRank.Resilient.maximum
#print axioms LogRank.Resilient.general
#print axioms LogRank.Resilient.robust_witness
#print axioms LogRank.Resilient.fractional
#print axioms LogRank.Resilient.persistent
#print axioms LogRank.Resilient.claim_iff_saving

#print axioms LogRank.Condense.trim
#print axioms LogRank.Condense.extend
#print axioms LogRank.Condense.rare
#print axioms LogRank.Condense.robust
#print axioms LogRank.Condense.third

#print axioms LogRank.Tally.pin
#print axioms LogRank.Tally.child
#print axioms LogRank.Tally.tree
#print axioms LogRank.Tally.Miss.cover
#print axioms LogRank.Tally.witness
#print axioms LogRank.Tally.universal
#print axioms LogRank.Tally.claim_iff_tests
#print axioms LogRank.Tally.spectrum
#print axioms LogRank.Tally.necessary
#print axioms LogRank.Tally.quadratic
#print axioms LogRank.Tally.from_observation

#print axioms LogRank.Nested.common
#print axioms LogRank.Nested.short_rare
#print axioms LogRank.Nested.choose_list
#print axioms LogRank.Nested.Good.uniform
#print axioms LogRank.Nested.main
#print axioms LogRank.Nested.Certified.transition
#print axioms LogRank.Nested.successor
#print axioms LogRank.PairedSample.sublists
#print axioms LogRank.FlipTest.pick
#print axioms LogRank.FlipTest.Resistant.signed
#print axioms LogRank.FlipTest.Resistant.unsigned
#print axioms LogRank.FlipTest.severe
#print axioms LogRank.FlipTest.from_observed
#print axioms LogRank.FlipTest.claim_iff_test

#print axioms LogRank.Frontier.sample
#print axioms LogRank.Frontier.down
#print axioms LogRank.Frontier.short_bound
#print axioms LogRank.Frontier.sensitive
#print axioms LogRank.Frontier.interval

#print axioms LogRank.Blend.improved
#print axioms LogRank.Volume.Minors.trace
#print axioms LogRank.Volume.Minors.protocol
#print axioms LogRank.Volume.local_improved
#print axioms LogRank.Volume.Tough.tighten
#print axioms LogRank.Volume.Tough.competition
#print axioms LogRank.Volume.robust_family

#print axioms LogRank.Erasure.RandomSign.protocol
#print axioms LogRank.Erasure.RandomSign.variable_bound
#print axioms LogRank.Erasure.Cube.refutes
#print axioms LogRank.Erasure.Core.changed
#print axioms LogRank.Erasure.persistent
#print axioms LogRank.Erasure.Core.directions
#print axioms LogRank.Erasure.Core.traces
#print axioms LogRank.Erasure.claim_iff_test
#print axioms LogRank.Erasure.claim_iff_half

#print axioms LogRank.Spectrum.Budget.recover
#print axioms LogRank.Spectrum.escape
#print axioms LogRank.Spectrum.frequency
#print axioms LogRank.Spectrum.changed_depth
#print axioms LogRank.Spectrum.sandwich
#print axioms LogRank.Spectrum.joint

#print axioms LogRank.Abundant.Balanced.frequent
#print axioms LogRank.Abundant.Balanced.survives
#print axioms LogRank.Abundant.Even.interactive
#print axioms LogRank.Abundant.Limits.square
#print axioms LogRank.Abundant.persistent

#print axioms LogRank.Cascade.exact_of_edits
#print axioms LogRank.DualBand.frontier
#print axioms LogRank.DualBand.Complete.quarter
#print axioms LogRank.DualBand.values
#print axioms LogRank.Cascade.both

#print axioms LogRank.Tuned.uniform

#print axioms LogRank.TraceCover.claim_iff
#print axioms LogRank.TraceCover.robust

#print axioms LogRank.StatePick.uniform

#print axioms LogRank.ColumnCost.claim_iff_paired
#print axioms LogRank.ColumnCost.claim_iff

#print axioms LogRank.ProductRate.claim_iff
#print axioms LogRank.ProductRate.protocol
#print axioms LogRank.ProductRate.persist

#print axioms LogRank.RootTable.claim_iff
#print axioms LogRank.RootTable.protocol
#print axioms LogRank.RootPrice.cost_floor
#print axioms LogRank.RootSelect.select
#print axioms LogRank.RootTable.Persistent.cost

#print axioms LogRank.BlockFourth.claim_iff
#print axioms LogRank.BlockFourth.protocol
#print axioms LogRank.BlockFourth.Critical.moments
#print axioms LogRank.BlockLimit.separation
#print axioms LogRank.BlockComm.protocol
#print axioms LogRank.BlockMoment.protocol
#print axioms LogRank.BlockFourth.cost

#print axioms LogRank.SwapDual.claim_iff
#print axioms LogRank.SwapBasis.protocol
#print axioms LogRank.SwapBasis.Paired.solve
#print axioms LogRank.SwapDual.all_iff
#print axioms LogRank.SwapSignal.outside
#print axioms LogRank.SwapSignal.Certificate.large

#print axioms LogRank.Weave.uniform
#print axioms LogRank.PhaseGram.rank_finite
#print axioms LogRank.Weave.whole
#print axioms LogRank.PhaseGram.rank_separable

#print axioms LogRank.SlotMix.sharp
#print axioms LogRank.SlotMix.separate
#print axioms LogRank.SlotMove.elementary

#print axioms LogRank.SlotDual.withstand
#print axioms LogRank.SlotMenu.tradeoff
#print axioms LogRank.SlotMenu.exponential

#print axioms LogRank.JointAddress.once
#print axioms LogRank.JointAddress.interval
#print axioms LogRank.JointAddress.example_gap
#print axioms LogRank.JointAddress.separation
#print axioms LogRank.JointAddress.extendPolicy_iff
#print axioms LogRank.JointAddress.release

#print axioms LogRank.ChoiceLocal.fixedLoss
#print axioms LogRank.ChoiceLocal.boundary
#print axioms LogRank.ChoiceTree.subcritical
#print axioms LogRank.ChoiceTree.rank_lower_product
#print axioms LogRank.ChoiceTree.leaf_rank_exact
#print axioms LogRank.ChoiceTree.tower_example
#print axioms LogRank.ChoiceTree.reverse
#print axioms LogRank.ChoiceTree.reverse_all
#print axioms LogRank.ChoiceTree.max_losses_mem

#print axioms LogRank.Tile.both
#print axioms LogRank.Tile.split
#print axioms LogRank.Tile.capture
#print axioms LogRank.Tile.ball
#print axioms LogRank.Tile.sturdy_points
#print axioms LogRank.Mail.lower
#print axioms LogRank.Mail.mirror_lower
#print axioms LogRank.Mail.book_both
#print axioms LogRank.Mail.book_split
#print axioms LogRank.Mail.book
#print axioms LogRank.Mail.book_mirror_half

#print axioms LogRank.Turns.tree_exponent
#print axioms LogRank.Turns.exponent
#print axioms LogRank.Turns.flexible_exponent
#print axioms LogRank.Turns.tree_hard
#print axioms LogRank.Turns.tree_upper
#print axioms LogRank.Turns.hard
#print axioms LogRank.Turns.Universal.both
#print axioms LogRank.Turns.general

#print axioms LogRank.Asym.directional
#print axioms LogRank.Asym.rank_only
#print axioms LogRank.Asym.window
#print axioms LogRank.Asym.sizes
#print axioms LogRank.Asym.uniform
#print axioms LogRank.Asym.uniform_lower

#print axioms LogRank.Refine.leading
#print axioms LogRank.Refine.compare
#print axioms LogRank.Refine.uniform
#print axioms LogRank.Refine.eventual
#print axioms LogRank.Refine.discrete
#print axioms LogRank.Refine.corrected

#print axioms LogRank.Rollover.uniform
#print axioms LogRank.Rollover.leading
#print axioms LogRank.Rollover.corrected
#print axioms LogRank.Ribbon.discrete
#print axioms LogRank.Beacon.masked
#print axioms LogRank.Jet.SharpCross.crossed_contraction_supported
#print axioms LogRank.Ribbon.passes_of_power

#print axioms LogRank.Slope.leading
#print axioms LogRank.Slope.discrete
#print axioms LogRank.Slope.refit
#print axioms LogRank.Grade.DoubleMark.Strong.recover_base
#print axioms LogRank.Square.Fast.DoubleMark.Strong.inverse
#print axioms LogRank.Grade.DoubleMark.recover_base
#print axioms LogRank.Slope.Plan.schedule

#print axioms LogRank.Fork.ranked
#print axioms LogRank.Fork.dispersion
#print axioms LogRank.Fork.Source.walk
#print axioms LogRank.Fork.matched
#print axioms LogRank.Fork.cross
#print axioms LogRank.Fork.Source.low

#print axioms LogRank.Prism.rich
#print axioms LogRank.Prism.tree
#print axioms LogRank.Prism.stage
#print axioms LogRank.Prism.Tree.cost
#print axioms LogRank.Prism.hard

#print axioms LogRank.Halo.amplify
#print axioms LogRank.Halo.Joint.power_read
#print axioms LogRank.Halo.defects
#print axioms LogRank.Halo.cube_log
#print axioms LogRank.Halo.cube_harmonic
#print axioms LogRank.Halo.cube_unit
#print axioms LogRank.Halo.cube_strong
#print axioms LogRank.Halo.walsh_lower
#print axioms LogRank.Halo.cube_rms

#print axioms LogRank.Layers.full_read
#print axioms LogRank.Layers.threshold
#print axioms LogRank.Layers.saturates
#print axioms LogRank.Layers.cube_trace
#print axioms LogRank.Layers.support
#print axioms LogRank.Halo.design

#print axioms LogRank.Shell.trade
#print axioms LogRank.Shell.floor_of_grams
#print axioms LogRank.Shell.noise_all
#print axioms LogRank.Shell.shattered
#print axioms LogRank.Layers.extremal_protocol
#print axioms LogRank.Layers.hard_discount

#print axioms LogRank.Rigid.dichotomy
#print axioms LogRank.Rigid.either_side
#print axioms LogRank.Rigid.clique_protocol
#print axioms LogRank.Layers.Split.bound
#print axioms LogRank.Rigid.full_of_inc

#print axioms LogRank.Readout.cube_competition
#print axioms LogRank.Readout.protocol
#print axioms LogRank.Readout.upper
#print axioms LogRank.Photon.Branch.width
#print axioms LogRank.Photon.easy
#print axioms LogRank.Photon.project_step
#print axioms LogRank.Photon.measured
#print axioms LogRank.Photon.error_charge

#print axioms LogRank.Echo.alternative
#print axioms LogRank.Echo.both
#print axioms LogRank.Echo.projection
#print axioms LogRank.Echo.shift

#print axioms LogRank.Bracket.alternative
#print axioms LogRank.Bracket.multiple
#print axioms LogRank.Bracket.finite
#print axioms LogRank.Bracket.universal

#print axioms LogRank.SpanList.alternative
#print axioms LogRank.SpanList.bases
#print axioms LogRank.SpanList.simultaneously

#print axioms LogRank.Braid.alternative
#print axioms LogRank.Braid.basis
#print axioms LogRank.Braid.tests

#print axioms LogRank.Glide.alternative
#print axioms LogRank.Glide.large
#print axioms LogRank.Glide.choose

#print axioms LogRank.Oracle.alternative
#print axioms LogRank.Oracle.menu
#print axioms LogRank.Latch.basis
#print axioms LogRank.Oracle.tree

#print axioms LogRank.Pledge.alternative
#print axioms LogRank.Pledge.actual
#print axioms LogRank.Pledge.independent

#print axioms LogRank.Precision.leading
#print axioms LogRank.Precision.discrete
#print axioms LogRank.MatchScale.crossed_contraction_supported
#print axioms LogRank.Precision.Run.schedule

#print axioms LogRank.QuadraticScale.leading
#print axioms LogRank.QuadraticScale.discrete
#print axioms LogRank.Grade.LinearRecovery.recover_base
#print axioms LogRank.Square.Fast.Sobolev.inverse
#print axioms LogRank.Square.Fast.Sobolev.product

#print axioms LogRank.ThinRun.leading
#print axioms LogRank.ThinRun.discrete
#print axioms LogRank.Grade.TraceCap.recover_base
#print axioms LogRank.WeightToll.passes

#print axioms LogRank.ArcRun.leading
#print axioms LogRank.ArcRun.discrete
#print axioms LogRank.Square.Fast.Arc.inverse
#print axioms LogRank.Grade.ArcCap.recover_base

private def checkList0 : List (Name × List Name) := [
  (``LogRankConjecture.log_lower_bound, [
    ``LogRank.Computes.rank_le,
    ``LogRank.width_rank,
    ``LogRank.computes_min]),
  (``LogRank.computes_rank_succ, [
    ``LogRank.row_separator,
    ``LogRank.sendLeft]),
  (``LogRank.finite_reduction, [
    ``LogRank.row_card,
    ``LogRank.column_card,
    ``LogRank.pull_protocol]),
  (``LogRank.computes_of_covers, [
    ``LogRank.sendLeft,
    ``LogRank.sendRight]),
  (``LogRank.claim_iff_polyCost, [
    ``LogRank.computes_iff,
    ``LogRank.log_height]),
  (``LogRank.claim_iff_covers, [
    ``LogRank.protocol_width,
    ``LogRank.width_covers,
    ``LogRank.computes_of_covers]),
  (``LogRank.claim_iff_menus, [
    ``LogRank.claim_iff_covers,
    ``LogRank.covers_iff_menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.claim_iff_width, [
    ``LogRank.claim_iff_covers,
    ``LogRank.color_rank_le,
    ``LogRank.protocol_width]),
  (``LogRank.claim_iff_half, [
    ``LogRank.direction_of_covers,
    ``LogRank.rank_cross,
    ``LogRank.HalfRule.compute,
    ``LogRank.Extracts.library,
    ``LogRank.sendLeft,
    ``LogRank.finite_reduction]),
  (``LogRank.menus_iff_half, [
    ``LogRank.claim_iff_menus,
    ``LogRank.claim_iff_half,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.menu_gap_of_failed_direction, [
    ``LogRank.no_cover_iff_gap,
    ``LogRank.direction_of_covers]),
  (``LogRank.MenuObservation.half, [
    ``LogRank.MenuObservation.encode,
    ``LogRank.MenuObservation.decode]),
  (``LogRank.MenuObservation.gap, [
    ``LogRank.MenuObservation.adaptive]),
  (``LogRank.balancedRank_drop, [
    ``LogRank.rank_cross]),
  (``LogRank.balanced_direction_of_covers, [
    ``LogRank.balancedRank_drop,
    ``LogRank.large_block_of_covers]),
  (``LogRank.computes_balanced_strip_of_covers, [
    ``LogRank.balanced_library_of_covers,
    ``LogRank.Library.compute]),
  (``LogRank.computes_cover_rank, [
    ``LogRank.balanced_library_of_covers,
    ``LogRank.Library.compute,
    ``LogRank.balancedRank_zero,
    ``LogRank.Covers.pullInputs]),
  (``LogRank.computes_cover_height, [
    ``LogRank.computes_cover_rank,
    ``LogRank.balancedRank_le]),
  (``LogRank.claim_iff_patch, [
    ``LogRank.PatchRule.half,
    ``LogRank.detectable_of_patches,
    ``LogRank.Exposes.decrease,
    ``LogRank.features_rank,
    ``LogRank.StripLibrary.direction]),
  (``LogRank.SinglePatch.claim, [
    ``LogRank.claim_iff_patch]),
  (``LogRank.features_exposes_iff, [
    ``LogRank.features_separates_one]),
  (``LogRank.Detectable.binomial, [
    ``LogRank.features_rank_binomial,
    ``LogRank.Detectable.full]),
  (``LogRank.claim_iff_stable, [
    ``LogRank.Stable.rank_le_one_of_patch,
    ``LogRank.StableRule.half,
    ``LogRank.stable_block]),
  (``LogRank.stable_iff_menus, [
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.claim_iff_dense_drop, [
    ``LogRank.claim_iff_stable]),
  (``LogRank.Stable.polynomial_support, [
    ``LogRank.Stable.exposed]),
  (``LogRank.Stable.patch_one_lower, [
    ``LogRank.Stable.patch_rank]),
  (``LogRank.index_halving_gap, [
    ``LogRank.index_half_strict]),
  (``LogRank.index_half, [
    ``LogRank.index_rank]),
  (``LogRank.index_half_row_upper, [
    ``LogRank.index_row_prefix]),
  (``LogRank.twin_tradeoff, [
    ``LogRank.TwinMinor.rows_bound,
    ``LogRank.TwinMinor.column_library,
    ``LogRank.TwinMinor.computes_exterior,
    ``LogRank.TwinMinor.exterior,
    ``LogRank.TwinMinor.basis_model]),
  (``LogRank.rich_rows, [
    ``LogRank.packing_exponent,
    ``LogRank.twin_tradeoff])]

private def checkList1 : List (Name × List Name) := [
  (``LogRank.rich_either, [
    ``LogRank.rich_rows]),
  (``LogRank.TwinMinor.rows_bound, [
    ``LogRank.linear_cube_energy,
    ``LogRank.count_sums,
    ``LogRank.TwinMinor.fixed_bound]),
  (``LogRank.count_sums, [
    ``LogRank.cross_energy_sq]),
  (``LogRank.TwinMinor.direction_or_large, [
    ``LogRank.TwinMinor.library_or_large]),
  (``LogRank.TwinMinor.computes_maxOrder, [
    ``LogRank.TwinMinor.column_count]),
  (``LogRank.Stable.patch_no_loss, [
    ``LogRank.Stable.tile_sum,
    ``LogRank.Stable.patch_power,
    ``LogRank.rank_le_features]),
  (``LogRank.Stable.all_degree_obstruction, [
    ``LogRank.Stable.patch_no_loss]),
  (``LogRank.claim_iff_cubic, [
    ``LogRank.Claim.cubic,
    ``LogRank.PolyCubic.quarter,
    ``LogRank.PolyQuarter.claim,
    ``LogRank.rank_round,
    ``LogRank.determinant_error_bound,
    ``LogRank.library_of_freeMenu_lt,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.QuarterRule.messages]),
  (``LogRank.claim_iff_free_approx, [
    ``LogRank.freeMenuMin_lt_iff,
    ``LogRank.RealMenu.thin_of_approx,
    ``LogRank.realMenu_zero_iff]),
  (``LogRank.claim_iff_real_menu, [
    ``LogRank.StripLibrary.direction,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.claim_iff_real_approx, [
    ``LogRank.claim_iff_real_menu,
    ``LogRank.RealMenu.separation]),
  (``LogRank.claim_iff_quarter, [
    ``LogRank.PolyQuarter.claim]),
  (``LogRank.freeMenu_advantage_iff, [
    ``LogRank.freeMenu_adaptive,
    ``LogRank.RealMenu.separation]),
  (``LogRank.RealMenu.independent_approx, [
    ``LogRank.RealMenu.separation]),
  (``LogRank.rank_round, [
    ``LogRank.RealMenu.coordinates,
    ``LogRank.RealMenu.boolean_det_ge_one,
    ``LogRank.splice_estimate]),
  (``LogRank.claim_iff_local_basis, [
    ``LogRank.SparseBasisApprox.drop,
    ``LogRank.few_bad_columns,
    ``LogRank.rank_round_table,
    ``LogRank.Sparse.rank_on_basis,
    ``LogRank.Stable.no_local_basis]),
  (``LogRank.claim_iff_sparse_edits, [
    ``LogRank.Sparse.PolyEdits.claim,
    ``LogRank.Sparse.stable_no_witness,
    ``LogRank.sparse_edit_drop,
    ``LogRank.Sparse.bucket_rank]),
  (``LogRank.claim_iff_linear_approx, [
    ``LogRank.Stable.linear_barrier,
    ``LogRank.trim_budget,
    ``LogRank.squared_det_bound,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.claim_iff_tube, [
    ``LogRank.Stable.no_tube,
    ``LogRank.EuclideanFit.extract,
    ``LogRank.tube_partition_general,
    ``LogRank.small_tube_rank,
    ``LogRank.squared_det_bound_small,
    ``LogRank.Energy.basis_rank]),
  (``LogRank.EuclideanFit.menu, [
    ``LogRank.realMenu_zero_iff,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.EuclideanFit.extracts,
    ``LogRank.Tube.rank_glue]),
  (``LogRank.energy_basis, [
    ``LogRank.Energy.greedy,
    ``LogRank.Energy.step]),
  (``LogRank.Sparse.Edits.direction, [
    ``LogRank.Sparse.edit_inside]),
  (``LogRank.sparse_rank_block, [
    ``LogRank.Sparse.basis,
    ``LogRank.Sparse.bucket_rank]),
  (``LogRank.Stable.no_local_basis, [
    ``LogRank.Stable.no_dense_shrink]),
  (``LogRank.SparseBasisApprox.drop, [
    ``LogRank.rank_round_of_det]),
  (``LogRank.Stable.clipped_barrier, [
    ``LogRank.clipped_block,
    ``LogRank.clipped_basis,
    ``LogRank.clipped_tube,
    ``LogRank.small_tube_rank,
    ``LogRank.tube_partition_general,
    ``LogRank.Energy.basis_rank]),
  (``LogRank.Greedy.select, [
    ``LogRank.Greedy.cost_of_mean,
    ``LogRank.Greedy.rate_step,
    ``LogRank.Greedy.rate_total,
    ``LogRank.Greedy.grow,
    ``LogRank.Greedy.rrank_insert]),
  (``LogRank.Greedy.strip_of_edits, [
    ``LogRank.Greedy.clean,
    ``LogRank.Greedy.select,
    ``LogRank.rank_cross]),
  (``LogRank.Sparse.Edits.greedy_menu, [
    ``LogRank.Sparse.Edits.greedy,
    ``LogRank.Greedy.strip_of_edits,
    ``LogRank.realMenuMin_zero_iff,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Stable.greedy_rigidity, [
    ``LogRank.Sparse.stable_rank_barrier,
    ``LogRank.Greedy.strip_of_edits]),
  (``LogRank.Sparse.Rule.greedy_stable, [
    ``LogRank.Stable.greedy_rigidity]),
  (``LogRank.Sparse.Rule.greedy_protocol, [
    ``LogRank.Sparse.fractional_protocol,
    ``LogRank.Sparse.Edits.greedy,
    ``LogRank.Greedy.strip_of_edits,
    ``LogRank.Sparse.transport_edits,
    ``LogRank.StripStep.compute,
    ``LogRank.finite_reduction,
    ``LogRank.sendLeft,
    ``LogRank.Greedy.rate_step])]

private def checkList2 : List (Name × List Name) := [
  (``LogRank.ZeroBlock.weighted, [
    ``LogRank.ZeroBlock.finish,
    ``LogRank.ZeroBlock.advance,
    ``LogRank.ZeroBlock.survival_weight,
    ``LogRank.Greedy.rrank_insert]),
  (``LogRank.ZeroBlock.half, [
    ``LogRank.ZeroBlock.uniform,
    ``LogRank.ZeroBlock.of_density,
    ``LogRank.ZeroBlock.weighted]),
  (``LogRank.ZeroBlock.agreement, [
    ``LogRank.ZeroBlock.eighth_cost,
    ``LogRank.ZeroBlock.uniform,
    ``LogRank.rank_sub]),
  (``LogRank.Sparse.Edits.zero_menu, [
    ``LogRank.Sparse.exact_block,
    ``LogRank.ZeroBlock.agreement,
    ``LogRank.realMenuMin_zero_iff,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Sparse.Rule.zero_protocol, [
    ``LogRank.Sparse.fractional_protocol,
    ``LogRank.Sparse.Rule.hereditary,
    ``LogRank.ZeroBlock.agreement,
    ``LogRank.Sparse.Edits.zero_extract,
    ``LogRank.rank_cross,
    ``LogRank.finite_reduction,
    ``LogRank.StripStep.compute,
    ``LogRank.sendLeft]),
  (``LogRank.Scores.covered_sum, [
    ``LogRank.Scores.largest,
    ``LogRank.Scores.cramer_sum,
    ``LogRank.Scores.spanner]),
  (``LogRank.Scores.extract, [
    ``LogRank.Scores.covered_sum,
    ``LogRank.Scores.localize,
    ``LogRank.Scores.batch_sum]),
  (``LogRank.Ridge.least_squares, [
    ``LogRank.Ridge.loss_eq]),
  (``LogRank.Ridge.score_rank, [
    ``LogRank.Scores.rank_evaluation,
    ``LogRank.Ridge.numerator_degree,
    ``LogRank.Ridge.eval_numerator,
    ``LogRank.Ridge.degree_det]),
  (``LogRank.Ridge.batch_descent, [
    ``LogRank.Scores.extract,
    ``LogRank.Ridge.common_scale,
    ``LogRank.Ridge.fit_of_score,
    ``LogRank.Ridge.score_rank,
    ``LogRank.Ridge.gram_pos]),
  (``LogRank.polynomial_strip, [
    ``LogRank.Ridge.batch_descent,
    ``LogRank.Energy.basis_rank,
    ``LogRank.rank_round_table]),
  (``LogRank.AllBatches.menu, [
    ``LogRank.polynomial_strip,
    ``LogRank.realMenu_zero_iff,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.AllBatches.extracts]),
  (``LogRank.claim_iff_batch, [
    ``LogRank.batch_of_menu,
    ``LogRank.Stable.no_batch,
    ``LogRank.Ridge.batch_descent,
    ``LogRank.claim_iff_real_menu,
    ``LogRank.claim_iff_stable,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Sample.host_to_pairs, [
    ``LogRank.Sample.fix_code,
    ``LogRank.Sample.leave_free]),
  (``LogRank.Sample.validation, [
    ``LogRank.Sample.design_match,
    ``LogRank.Sample.describe,
    ``LogRank.Sample.description_card,
    ``LogRank.Sample.masked_batch,
    ``LogRank.Ridge.batch_descent,
    ``LogRank.Sample.leave]),
  (``LogRank.Sample.large_strip, [
    ``LogRank.Sample.host_to_pairs,
    ``LogRank.Sample.validation,
    ``LogRank.Sample.frequent_drop,
    ``LogRank.Sample.cross_unmask]),
  (``LogRank.Sample.rigid_of_stable, [
    ``LogRank.Sample.large_strip,
    ``LogRank.Stable.strip_barrier,
    ``LogRank.Sample.fee_cost,
    ``LogRank.Sample.degree_cost]),
  (``LogRank.Sample.Rigid.communication, [
    ``LogRank.computes_iff,
    ``LogRank.Sample.square_of_covers,
    ``LogRank.Computes.covers]),
  (``LogRank.claim_iff_fixed_square, [
    ``LogRank.FixedSquare.claim,
    ``LogRank.Sample.rigid_of_stable,
    ``LogRank.Claim.squares,
    ``LogRank.claim_iff_stable]),
  (``LogRank.claim_iff_exact_square, [
    ``LogRank.claim_iff_square,
    ``LogRank.Sample.Rigid.raise,
    ``LogRank.Sample.toggle_rank,
    ``LogRank.Sample.toggle_cost,
    ``LogRank.Ridge.batch_descent,
    ``LogRank.rank_round_table,
    ``LogRank.rank_cross,
    ``LogRank.Sample.large_strip,
    ``LogRank.Claim.squares]),
  (``LogRank.not_claim_iff_rigid, [
    ``LogRank.claim_iff_exact_square,
    ``LogRank.Sample.Rigid.communication,
    ``LogRank.computes_rank_succ]),
  (``LogRank.Caps.cover_step, [
    ``LogRank.Caps.shifted,
    ``LogRank.Caps.detected,
    ``LogRank.Scores.spanner]),
  (``LogRank.Caps.Certificate.menu, [
    ``LogRank.Caps.cover_step,
    ``LogRank.Caps.accuracy,
    ``LogRank.Caps.Control.refine_many,
    ``LogRank.realMenu_zero_iff,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.ProductGrowth.small_growth, [
    ``LogRank.ProductGrowth.minimize,
    ``LogRank.ProductGrowth.petridis,
    ``LogRank.ProductGrowth.extend,
    ``LogRank.ProductGrowth.increment]),
  (``LogRank.ProductGrowth.control_on_support, [
    ``LogRank.ProductGrowth.small_growth,
    ``LogRank.ProductGrowth.moment_le]),
  (``LogRank.SmallProduct.menu, [
    ``LogRank.ProductGrowth.petridis,
    ``LogRank.Caps.Certificate.menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Stable.product_obstruction, [
    ``LogRank.Stable.exposed,
    ``LogRank.Caps.Certificate.extracts,
    ``LogRank.ProductGrowth.control_on_support,
    ``LogRank.rank_round_table]),
  (``LogRank.PolyProduct.claim, [
    ``LogRank.Stable.product_obstruction,
    ``LogRank.Caps.size_cost,
    ``LogRank.StableRule.half,
    ``LogRank.PolyHalf.claim,
    ``LogRank.Caps.cover_step,
    ``LogRank.ProductGrowth.small_growth]),
  (``LogRank.Ridge.kerScore_scale, [
    ``LogRank.Ridge.split_orthogonal,
    ``LogRank.Ridge.least_squares]),
  (``LogRank.kernel_net, [
    ``LogRank.Scores.spanner,
    ``LogRank.Ridge.kerScore_scale,
    ``LogRank.Ridge.kerScore_rank]),
  (``LogRank.kernel_menu, [
    ``LogRank.kernel_net,
    ``LogRank.rank_round_fraction,
    ``LogRank.Energy.basis_rank]),
  (``LogRank.Relations.specialize, [
    ``LogRank.Relations.detect,
    ``LogRank.Relations.joint_bound])]

private def checkList3 : List (Name × List Name) := [
  (``LogRank.Relations.Encoded.of_dim, [
    ``LogRank.Relations.expand]),
  (``LogRank.Deficit.menu, [
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.Deficit.library,
    ``LogRank.kernel_menu,
    ``LogRank.Relations.Encoded.pencil,
    ``LogRank.Relations.specialize]),
  (``LogRank.Stable.expands, [
    ``LogRank.Sparse.stable_rank_barrier,
    ``LogRank.Stable.small_support,
    ``LogRank.Stable.exposed]),
  (``LogRank.claim_iff_relations, [
    ``LogRank.Claim.relations,
    ``LogRank.PolyChoice.claim,
    ``LogRank.Stable.expands,
    ``LogRank.kernel_menu,
    ``LogRank.flag_product,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.claim_iff_product_choice, [
    ``LogRank.PolyChoice.claim,
    ``LogRank.ProductGrowth.small_growth,
    ``LogRank.Stable.expands]),
  (``LogRank.ProductGrowth.thick_set, [
    ``LogRank.Exposes.decrease]),
  (``LogRank.Relations.Encoded.size, [
    ``LogRank.Scores.rank_evaluation]),
  (``LogRank.Exceptional.Locked.expands, [
    ``LogRank.Deficit.library,
    ``LogRank.kernel_menu]),
  (``LogRank.Exceptional.Locked.outside, [
    ``LogRank.Exceptional.maximum,
    ``LogRank.Exceptional.saves.account,
    ``LogRank.Exceptional.Locked.expands,
    ``LogRank.ProductGrowth.thick_set,
    ``LogRank.Exceptional.layer_upper,
    ``LogRank.Relations.Encoded.size]),
  (``LogRank.Exceptional.outside_of_stable, [
    ``LogRank.Exceptional.Locked.outside,
    ``LogRank.Sparse.stable_rank_barrier]),
  (``LogRank.Exceptional.pad_thin, [
    ``LogRank.Exceptional.pad,
    ``LogRank.rank_restrict_rows]),
  (``LogRank.Exceptional.claim_iff_exceptional, [
    ``LogRank.Exceptional.pad_thin,
    ``LogRank.Exceptional.Locked.outside,
    ``LogRank.Exceptional.Locked.transfer,
    ``LogRank.claim_iff_real_menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.ProductGrowth.maximal_pencil, [
    ``LogRank.ProductGrowth.independent_perturb]),
  (``LogRank.ProductGrowth.short_saturation, [
    ``LogRank.ProductGrowth.maximal_pencil,
    ``LogRank.ProductGrowth.Minimal.steps,
    ``LogRank.ProductGrowth.same_powers]),
  (``LogRank.ProductGrowth.all_orders, [
    ``LogRank.ProductGrowth.short_saturation,
    ``LogRank.ProductGrowth.power_size]),
  (``LogRank.power_kernel_menu, [
    ``LogRank.Ridge.kerScore_expression,
    ``LogRank.net_of_rank,
    ``LogRank.rank_round_fraction]),
  (``LogRank.measured_menu, [
    ``LogRank.Measurement.equations_rank,
    ``LogRank.power_kernel_menu]),
  (``LogRank.projection_menu, [
    ``LogRank.ProductGrowth.all_orders,
    ``LogRank.measured_menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Stable.projected_expansion, [
    ``LogRank.ProductGrowth.all_orders,
    ``LogRank.measured_menu,
    ``LogRank.Exceptional.locked_of_stable]),
  (``LogRank.Expanding.mixed, [
    ``LogRank.filtered_prod]),
  (``LogRank.not_claim_iff_joint, [
    ``LogRank.Stable.projected_expansion,
    ``LogRank.Exceptional.Locked.outside,
    ``LogRank.claim_iff_product_choice,
    ``LogRank.ProductGrowth.maximal_pencil,
    ``LogRank.claim_iff_real_menu]),
  (``LogRank.Paired.budget_cut, [
    ``LogRank.Paired.crossing_bound,
    ``LogRank.Paired.rank_mod]),
  (``LogRank.Paired.square_cut, [
    ``LogRank.Paired.paired_slots,
    ``LogRank.Paired.upper_card]),
  (``LogRank.Paired.small_loss, [
    ``LogRank.Paired.square_cut]),
  (``LogRank.Paired.flag_bound, [
    ``LogRank.Paired.flag_pieces,
    ``LogRank.Paired.paired_slots,
    ``LogRank.Paired.residual_square]),
  (``LogRank.Paired.light_of_outside, [
    ``LogRank.Paired.includes_old,
    ``LogRank.Paired.flag_cost,
    ``LogRank.Paired.flag_bound]),
  (``LogRank.Paired.strip_bound, [
    ``LogRank.Paired.charged_bound,
    ``LogRank.Paired.light_on_strip,
    ``LogRank.Paired.light_of_outside]),
  (``LogRank.Paired.band, [
    ``LogRank.Paired.full_bound,
    ``LogRank.Paired.lower]),
  (``LogRank.Paired.pivot_exists, [
    ``LogRank.Paired.best_partial,
    ``LogRank.Paired.open_fill,
    ``LogRank.Paired.square_from_near]),
  (``LogRank.Paired.Pivot.product, [
    ``LogRank.Paired.Pivot.tilt_out,
    ``LogRank.Paired.SquareLaw.coefficient,
    ``LogRank.Paired.rank_mod,
    ``LogRank.Paired.Lifts.outside]),
  (``LogRank.Paired.coupled_fill, [
    ``LogRank.Paired.pivot_exists,
    ``LogRank.Paired.Pivot.product,
    ``LogRank.Paired.residual_law,
    ``LogRank.Paired.remove_cut]),
  (``LogRank.Paired.paired_powers, [
    ``LogRank.Paired.coupled_fill,
    ``LogRank.ProductGrowth.same_powers])]

private def checkList4 : List (Name × List Name) := [
  (``LogRank.Paired.rate, [
    ``LogRank.Paired.slice_bound,
    ``LogRank.Paired.Rate.tail,
    ``LogRank.Paired.Rate.inside]),
  (``LogRank.Paired.paired_rate, [
    ``LogRank.Paired.coupled_fill,
    ``LogRank.Paired.rate,
    ``LogRank.Paired.Generates.consecutive]),
  (``LogRank.Dilute.fiber_lower, [
    ``LogRank.Dilute.tensor_independent,
    ``LogRank.Dilute.basis_rows]),
  (``LogRank.Dilute.rank_mirror, [
    ``LogRank.Dilute.columns_table,
    ``LogRank.Dilute.fiber_lower]),
  (``LogRank.Dilute.mirror_bound, [
    ``LogRank.Paired.rate,
    ``LogRank.Dilute.Bound.product]),
  (``LogRank.Dilute.Keeps.product, [
    ``LogRank.Dilute.fiber_lower,
    ``LogRank.Sample.many_sections]),
  (``LogRank.Dilute.many_mirrors, [
    ``LogRank.Dilute.mirror_bound,
    ``LogRank.Dilute.keeps_mirror,
    ``LogRank.Dilute.Keeps.product,
    ``LogRank.Dilute.rank_mirror]),
  (``LogRank.Dilute.claim_iff_test, [
    ``LogRank.Dilute.Test.claim,
    ``LogRank.Dilute.test_of_claim,
    ``LogRank.Dilute.many_mirrors,
    ``LogRank.claim_iff_stable,
    ``LogRank.claim_iff_real_menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Paired.Pivot.free, [
    ``LogRank.Paired.Pivot.recover,
    ``LogRank.Paired.Pivot.product,
    ``LogRank.Paired.pair_total,
    ``LogRank.Paired.upper_card]),
  (``LogRank.Paired.Least.size, [
    ``LogRank.Paired.free_generators]),
  (``LogRank.Paired.universal_of_generators, [
    ``LogRank.Paired.Generates.bound]),
  (``LogRank.Paired.common_of_bound, [
    ``LogRank.Paired.bound_minimal,
    ``LogRank.ProductGrowth.Minimal.fill]),
  (``LogRank.Paired.claim_iff_list, [
    ``LogRank.Paired.free_generators,
    ``LogRank.Paired.common_of_bound,
    ``LogRank.Dilute.claim_iff_test,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Paired.joint_interval, [
    ``LogRank.Paired.generator_lower,
    ``LogRank.Paired.Generates.consecutive,
    ``LogRank.Paired.Pivot.free,
    ``LogRank.Paired.product_from_residual]),
  (``LogRank.Paired.forced_zero, [
    ``LogRank.Paired.no_column,
    ``LogRank.Paired.cut_vanishes]),
  (``LogRank.Positive.Cost.separable, [
    ``LogRank.Positive.positive_selection]),
  (``LogRank.Positive.Wins.extract, [
    ``LogRank.Positive.Cost.extract,
    ``LogRank.Positive.Cost.power,
    ``LogRank.Positive.win_score,
    ``LogRank.Positive.score_total]),
  (``LogRank.Positive.Wins.drop, [
    ``LogRank.Positive.Wins.extract,
    ``LogRank.Greedy.strip_of_edits]),
  (``LogRank.Positive.claim_iff_scores, [
    ``LogRank.Positive.PolyScores.claim,
    ``LogRank.Positive.score_of_cover,
    ``LogRank.claim_iff_menus,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.Positive.Wins.drop]),
  (``LogRank.Positive.signed_drop, [
    ``LogRank.Positive.Margin.wins,
    ``LogRank.Positive.matching_margin,
    ``LogRank.Positive.piece_cost,
    ``LogRank.Positive.Wins.drop]),
  (``LogRank.Positive.claim_iff_signed, [
    ``LogRank.Positive.PolyScores.claim,
    ``LogRank.Positive.signed_of_computes,
    ``LogRank.Positive.power_price,
    ``LogRank.Positive.Margin.wins,
    ``LogRank.protocol_width]),
  (``LogRank.Positive.Edge.average, [
    ``LogRank.Positive.Edge.iterate,
    ``LogRank.Positive.Edge.relax,
    ``LogRank.Positive.loss_step]),
  (``LogRank.Positive.edge_scores, [
    ``LogRank.Positive.Edge.average,
    ``LogRank.Positive.total_penalty,
    ``LogRank.Positive.good_point,
    ``LogRank.Positive.Margin.wins]),
  (``LogRank.Positive.Edge.drop, [
    ``LogRank.Positive.edge_scores,
    ``LogRank.Positive.Wins.drop]),
  (``LogRank.Positive.claim_iff_edge, [
    ``LogRank.Paired.claim_iff_list,
    ``LogRank.Positive.Edge.drop,
    ``LogRank.Positive.edge_of_menus,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Positive.symmetric_dual, [
    ``LogRank.Positive.Quiet.symm,
    ``LogRank.Positive.quiet_iff_balanced,
    ``LogRank.Positive.Quiet.normalize]),
  (``LogRank.Positive.failure_iff_balance, [
    ``LogRank.Positive.symmetric_dual,
    ``LogRank.Positive.claim_iff_edge,
    ``LogRank.Positive.Edge.average,
    ``LogRank.Dilute.many_mirrors,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Unified.Spread.product, [
    ``LogRank.Unified.restriction,
    ``LogRank.Sample.sum_sections]),
  (``LogRank.Unified.guarded_power, [
    ``LogRank.Unified.from_stability,
    ``LogRank.Unified.mirrors_with_support,
    ``LogRank.Unified.Spread.product,
    ``LogRank.Dilute.keeps_of_stable]),
  (``LogRank.Unified.Guard.joint, [
    ``LogRank.Unified.Guard.no_witness,
    ``LogRank.Unified.Guard.expands,
    ``LogRank.Unified.Guard.no_seed,
    ``LogRank.Unified.no_product,
    ``LogRank.Exceptional.Locked.outside,
    ``LogRank.projection_library]),
  (``LogRank.Unified.Guard.heavy, [
    ``LogRank.rank_cross,
    ``LogRank.Unified.weighted_area,
    ``LogRank.Unified.cap_small]),
  (``LogRank.Unified.Guard.lists, [
    ``LogRank.Paired.joint_interval,
    ``LogRank.Paired.no_column,
    ``LogRank.Paired.small_list])]

private def checkList5 : List (Name × List Name) := [
  (``LogRank.Unified.failure_iff_family, [
    ``LogRank.Unified.guarded_power,
    ``LogRank.Unified.Guard.joint,
    ``LogRank.Unified.Guard.lists,
    ``LogRank.Unified.Guard.heavy,
    ``LogRank.Positive.symmetric_dual,
    ``LogRank.Positive.Edge.drop,
    ``LogRank.Positive.edge_of_menus,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Coupling.supplies, [
    ``LogRank.Coupling.no_block,
    ``LogRank.Coupling.rank_box,
    ``LogRank.Positive.Edge.drop,
    ``LogRank.Coupling.extend_quiet]),
  (``LogRank.Coupling.Supply.matching, [
    ``LogRank.Coupling.available,
    ``LogRank.Coupling.Packet.fits,
    ``LogRank.Coupling.supply_steps,
    ``LogRank.Coupling.fill,
    ``LogRank.Coupling.complete,
    ``LogRank.Coupling.finish_vote]),
  (``LogRank.Coupling.all_priors, [
    ``LogRank.Coupling.supplies,
    ``LogRank.Coupling.Supply.matching]),
  (``LogRank.Coupling.law_heavy, [
    ``LogRank.Coupling.rank_box,
    ``LogRank.Coupling.prior_card]),
  (``LogRank.Coupling.failure_iff_couplings, [
    ``LogRank.Unified.failure_iff_family,
    ``LogRank.Coupling.law_heavy,
    ``LogRank.Coupling.all_priors,
    ``LogRank.Coupling.Obstructions.uniform_laws,
    ``LogRank.Positive.edge_of_menus,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Coupling.failure_iff_uniform, [
    ``LogRank.Coupling.all_priors,
    ``LogRank.Coupling.UniformLaws.failure,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Masking.joint, [
    ``LogRank.Masking.resolution,
    ``LogRank.Paired.pairs_span,
    ``LogRank.Paired.rank_mod,
    ``LogRank.Paired.blend_product]),
  (``LogRank.Masking.reserve, [
    ``LogRank.Masking.large_thick,
    ``LogRank.Exceptional.Locked.expands]),
  (``LogRank.Masking.select, [
    ``LogRank.Masking.amplification,
    ``LogRank.Masking.joint,
    ``LogRank.Masking.reserve]),
  (``LogRank.Masking.avoid, [
    ``LogRank.Masking.blocked,
    ``LogRank.Masking.Cheap.kill,
    ``LogRank.Masking.select,
    ``LogRank.Coupling.all_priors,
    ``LogRank.Coupling.law_heavy]),
  (``LogRank.Masking.claim_iff_discount, [
    ``LogRank.Masking.strip_discount,
    ``LogRank.Masking.obstruction,
    ``LogRank.Masking.select,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Masking.failure_iff_exclusion, [
    ``LogRank.Masking.avoid,
    ``LogRank.Masking.obstruction,
    ``LogRank.Masking.test_of_claim,
    ``LogRank.Masking.of_failure]),
  (``LogRank.BinaryGrowth.lower, [
    ``LogRank.BinaryGrowth.cost_cut,
    ``LogRank.BinaryGrowth.split_lower,
    ``LogRank.BinaryGrowth.two_sons]),
  (``LogRank.BinaryGrowth.point_bound, [
    ``LogRank.BinaryGrowth.lower,
    ``LogRank.BinaryGrowth.upper,
    ``LogRank.BinaryGrowth.new_line]),
  (``LogRank.BinaryGrowth.generated_bits, [
    ``LogRank.BinaryGrowth.point_bound,
    ``LogRank.BinaryGrowth.unital_fills,
    ``LogRank.computes_row_count]),
  (``LogRank.BinaryGrowth.gram_fills, [
    ``LogRank.BinaryGrowth.gram_square,
    ``LogRank.BinaryGrowth.gram_defect]),
  (``LogRank.BinaryGrowth.gram_bits, [
    ``LogRank.BinaryGrowth.gram_fills,
    ``LogRank.BinaryGrowth.count,
    ``LogRank.computes_row_count]),
  (``LogRank.BinaryGrowth.correction, [
    ``LogRank.BinaryGrowth.rebuilt,
    ``LogRank.BinaryGrowth.rebuild_gram,
    ``LogRank.BinaryGrowth.rebuild_rank]),
  (``LogRank.BinaryGrowth.inertia_bits, [
    ``LogRank.BinaryGrowth.correction,
    ``LogRank.BinaryGrowth.gram_count,
    ``LogRank.BinaryGrowth.point_bound,
    ``LogRank.computes_row_count]),
  (``LogRank.Weighted.lower, [
    ``LogRank.Weighted.combine,
    ``LogRank.BinaryGrowth.cost_cut,
    ``LogRank.Weighted.le_split]),
  (``LogRank.Weighted.bound, [
    ``LogRank.Weighted.linear,
    ``LogRank.Weighted.reduce,
    ``LogRank.BinaryGrowth.new_line]),
  (``LogRank.Weighted.protocol, [
    ``LogRank.Weighted.profiles,
    ``LogRank.Weighted.lower,
    ``LogRank.Weighted.bound,
    ``LogRank.Weighted.mixed_powers,
    ``LogRank.Weighted.tuning,
    ``LogRank.Weighted.pay,
    ``LogRank.computes_row_count]),
  (``LogRank.Weighted.rectangular, [
    ``LogRank.Weighted.corrected,
    ``LogRank.Weighted.square_space,
    ``LogRank.Weighted.protocol]),
  (``LogRank.Weighted.inertia, [
    ``LogRank.BinaryGrowth.correction,
    ``LogRank.Weighted.defect_gram,
    ``LogRank.Weighted.with_correction]),
  (``LogRank.SignTest.Feasible.split, [
    ``LogRank.SignTest.fourth,
    ``LogRank.SignTest.cross,
    ``LogRank.SignTest.tail_ball]),
  (``LogRank.SignTest.rounded, [
    ``LogRank.SignTest.residual_estimate,
    ``LogRank.SignTest.Feasible.split,
    ``LogRank.SignTest.scalar]),
  (``LogRank.SignTest.positive_cost, [
    ``LogRank.SignTest.rounded]),
  (``LogRank.SignTest.Separates.extract, [
    ``LogRank.SignTest.positive_cost,
    ``LogRank.SignTest.scores,
    ``LogRank.Positive.Wins.extract]),
  (``LogRank.SignTest.direction, [
    ``LogRank.SignTest.Separates.extract,
    ``LogRank.Greedy.strip_of_edits,
    ``LogRank.SignTest.inside]),
  (``LogRank.SignTest.Available.protocol, [
    ``LogRank.SignTest.direction,
    ``LogRank.SignTest.class_levels,
    ``LogRank.finite_reduction,
    ``LogRank.Extracts.compute]),
  (``LogRank.SignTest.Separates.protocol, [
    ``LogRank.SignTest.Available.protocol,
    ``LogRank.SignTest.positive_cost])]

private def checkList6 : List (Name × List Name) := [
  (``LogRank.OrthogonalBound.make, [
    ``LogRank.Ridge.split_orthogonal,
    ``LogRank.OrthogonalBound.trace]),
  (``LogRank.OrthogonalBound.piece, [
    ``LogRank.OrthogonalBound.make,
    ``LogRank.OrthogonalBound.good,
    ``LogRank.OrthogonalBound.table_rank]),
  (``LogRank.OrthogonalBound.levels, [
    ``LogRank.OrthogonalBound.piece,
    ``LogRank.OrthogonalBound.phase,
    ``LogRank.SignTest.direction,
    ``LogRank.SignTest.rounded,
    ``LogRank.SignTest.fourth,
    ``LogRank.Greedy.strip_of_edits,
    ``LogRank.StripStep.compute]),
  (``LogRank.OrthogonalBound.root_rank, [
    ``LogRank.OrthogonalBound.levels,
    ``LogRank.OrthogonalBound.scale,
    ``LogRank.OrthogonalBound.protocol,
    ``LogRank.SignTest.positive_cost,
    ``LogRank.Extracts.compute]),
  (``LogRank.SparsePhase.cost_piece, [
    ``LogRank.OrthogonalBound.make,
    ``LogRank.SparsePhase.trim,
    ``LogRank.SignTest.negative_cost,
    ``LogRank.SignTest.rounded]),
  (``LogRank.SparsePhase.step, [
    ``LogRank.SparsePhase.cost_piece,
    ``LogRank.SparsePhase.penalty,
    ``LogRank.SparsePhase.floor_price,
    ``LogRank.Positive.Cost.extract]),
  (``LogRank.SparsePhase.finish, [
    ``LogRank.SparsePhase.step,
    ``LogRank.SparsePhase.pay]),
  (``LogRank.SparsePhase.half, [
    ``LogRank.SparsePhase.finish,
    ``LogRank.SignTest.split_sides,
    ``LogRank.Greedy.strip_of_edits,
    ``LogRank.StripStep.compute]),
  (``LogRank.SparsePhase.root, [
    ``LogRank.SparsePhase.protocol,
    ``LogRank.SparsePhase.levels,
    ``LogRank.SparsePhase.half,
    ``LogRank.SparsePhase.step,
    ``LogRank.SignTest.rounded,
    ``LogRank.SignTest.fourth,
    ``LogRank.OrthogonalBound.make,
    ``LogRank.OrthogonalBound.scale,
    ``LogRank.Extracts.compute]),
  (``LogRank.Correlation.Calibrated.moment, [
    ``LogRank.Correlation.weak,
    ``LogRank.Correlation.cutoff]),
  (``LogRank.Correlation.Calibrated.exceeds, [
    ``LogRank.Correlation.force,
    ``LogRank.OrthogonalBound.make,
    ``LogRank.Correlation.Calibrated.many,
    ``LogRank.Correlation.Calibrated.bound,
    ``LogRank.Correlation.gap_mem]),
  (``LogRank.Correlation.start, [
    ``LogRank.Correlation.Best.calibrated,
    ``LogRank.Correlation.Best.large,
    ``LogRank.Correlation.Calibrated.exceeds,
    ``LogRank.Correlation.hilbert_pull]),
  (``LogRank.Correlation.All.protocol, [
    ``LogRank.Correlation.Local.patch,
    ``LogRank.Correlation.start,
    ``LogRank.SparsePhase.finish,
    ``LogRank.SparsePhase.levels,
    ``LogRank.SignTest.split_sides,
    ``LogRank.Greedy.strip_of_edits,
    ``LogRank.Extracts.compute]),
  (``LogRank.Correlation.power_protocol, [
    ``LogRank.Correlation.All.protocol,
    ``LogRank.Correlation.Power.all,
    ``LogRank.Correlation.Calibrated.exceeds]),
  (``LogRank.CorrectionPower.size, [
    ``LogRank.CorrectionPower.tame,
    ``LogRank.Weighted.bound,
    ``LogRank.Weighted.mixed_powers]),
  (``LogRank.CorrectionPower.structure_protocol, [
    ``LogRank.CorrectionPower.size,
    ``LogRank.Correlation.All.protocol,
    ``LogRank.Correlation.Calibrated.exceeds]),
  (``LogRank.CorrectionPower.result, [
    ``LogRank.CorrectionPower.rectangular,
    ``LogRank.CorrectionPower.knob_price,
    ``LogRank.CorrectionPower.structure_protocol,
    ``LogRank.Weighted.corrected,
    ``LogRank.SparsePhase.step,
    ``LogRank.SignTest.rounded]),
  (``LogRank.CorrectionPower.spectral, [
    ``LogRank.CorrectionPower.signed_gram,
    ``LogRank.BinaryGrowth.correction,
    ``LogRank.Weighted.defect_gram,
    ``LogRank.Weighted.corrected,
    ``LogRank.Correlation.All.protocol,
    ``LogRank.SignTest.rounded]),
  (``LogRank.Correlation.Calibrated.mass, [
    ``LogRank.Correlation.Calibrated.full,
    ``LogRank.Correlation.masked_rank,
    ``LogRank.Correlation.Calibrated.subrank,
    ``LogRank.Correlation.Calibrated.moment,
    ``LogRank.OrthogonalBound.make]),
  (``LogRank.Correlation.Calibrated.strong, [
    ``LogRank.Correlation.Calibrated.mass,
    ``LogRank.Correlation.Calibrated.lower_order,
    ``LogRank.ProductGrowth.small_growth,
    ``LogRank.Unified.from_stability]),
  (``LogRank.Correlation.alternative, [
    ``LogRank.Correlation.Calibrated.strong,
    ``LogRank.Correlation.Optimum.stable,
    ``LogRank.Correlation.Optimum.cal,
    ``LogRank.Correlation.Optimum.large,
    ``LogRank.Correlation.maximize,
    ``LogRank.Stable.large_joint]),
  (``LogRank.Correlation.not_claim_iff_packed, [
    ``LogRank.Correlation.alternative,
    ``LogRank.Correlation.price_bound,
    ``LogRank.Sparse.PolyEdits.claim,
    ``LogRank.not_claim_iff_joint,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Signal.Scheme.required, [
    ``LogRank.Signal.single,
    ``LogRank.Signal.Law.lower,
    ``LogRank.Signal.rectangle,
    ``LogRank.Positive.Cost.separable,
    ``LogRank.Signal.Accurate.lower]),
  (``LogRank.Signal.Rule.protocol, [
    ``LogRank.Signal.Admits.excludes,
    ``LogRank.Signal.Scheme.required,
    ``LogRank.Correlation.Best.calibrated,
    ``LogRank.Signal.extract,
    ``LogRank.Greedy.strip_of_edits,
    ``LogRank.StripStep.compute]),
  (``LogRank.Signal.claim_iff_signal, [
    ``LogRank.Signal.leaf_cost,
    ``LogRank.Signal.of_protocol,
    ``LogRank.Signal.Rule.protocol,
    ``LogRank.Signal.price,
    ``LogRank.SignTest.split_sides,
    ``LogRank.Extracts.compute]),
  (``LogRank.Signal.tilted, [
    ``LogRank.Signal.discounted,
    ``LogRank.Signal.Discount.multiply,
    ``LogRank.Signal.Discount.left,
    ``LogRank.Signal.Discount.right,
    ``LogRank.Signal.layer,
    ``LogRank.Signal.price_total]),
  (``LogRank.Signal.Opt.mixed, [
    ``LogRank.Signal.gibbs_unique,
    ``LogRank.Signal.priceAt_eq,
    ``LogRank.Signal.Law.relative_pos]),
  (``LogRank.Signal.Quiet.ratio, [
    ``LogRank.Signal.Quiet.kept,
    ``LogRank.Signal.Opt.variation_bound,
    ``LogRank.Signal.Opt.row_identity]),
  (``LogRank.Signal.product_witness, [
    ``LogRank.Signal.quiet,
    ``LogRank.Signal.tilted,
    ``LogRank.Signal.optimize,
    ``LogRank.Signal.Quiet.ratio,
    ``LogRank.Signal.gibbs_unique,
    ``LogRank.Signal.Opt.budget,
    ``LogRank.Signal.cross]),
  (``LogRank.Signal.EntropyTest.claim, [
    ``LogRank.Signal.product_witness,
    ``LogRank.Correlation.family_of_failure,
    ``LogRank.Correlation.Calibrated.strong,
    ``LogRank.Sparse.PolyEdits.claim]),
  (``LogRank.Signal.Restrained.cost, [
    ``LogRank.Signal.condition_relative,
    ``LogRank.Signal.interaction_eq,
    ``LogRank.Signal.residual_expect,
    ``LogRank.Signal.Restrained.discount]),
  (``LogRank.Signal.claim_iff_entropy, [
    ``LogRank.Signal.EntropyTest.claim,
    ``LogRank.Signal.Restrained.protocol,
    ``LogRank.Signal.Restrained.cost,
    ``LogRank.Signal.leaf_cost,
    ``LogRank.Signal.Quiet.ratio,
    ``LogRank.Signal.product_witness,
    ``LogRank.Signal.layer,
    ``LogRank.Signal.tilted,
    ``LogRank.Correlation.family_of_failure])]

private def checkList7 : List (Name × List Name) := [
  (``LogRank.Signal.interaction_square, [
    ``LogRank.Signal.offset_left,
    ``LogRank.Signal.offset_right,
    ``LogRank.Signal.interaction_eq]),
  (``LogRank.Signal.profitable_response, [
    ``LogRank.Signal.transform_identity,
    ``LogRank.Signal.response_avg]),
  (``LogRank.Signal.claim_iff_reverse, [
    ``LogRank.Signal.claim_iff_entropy,
    ``LogRank.Signal.restrained_iff_transform,
    ``LogRank.Signal.transform_reverse,
    ``LogRank.Signal.transform_le_iff]),
  (``LogRank.Signal.claim_iff_reciprocal, [
    ``LogRank.Signal.claim_iff_entropy,
    ``LogRank.Signal.peak,
    ``LogRank.Signal.Peak.left_eq,
    ``LogRank.Signal.Peak.right_eq,
    ``LogRank.Signal.Reciprocal.reverse,
    ``LogRank.Signal.tilted_reverse,
    ``LogRank.Signal.optimize]),
  (``LogRank.Signal.Restrained.protocol_log, [
    ``LogRank.Signal.tree_on,
    ``LogRank.Signal.work_split,
    ``LogRank.Signal.condition_relative,
    ``LogRank.Signal.Restrained.lower,
    ``LogRank.Signal.Restrained.test]),
  (``LogRank.Signal.claim_iff_charge, [
    ``LogRank.Signal.pays_of_computes,
    ``LogRank.Signal.tree_on,
    ``LogRank.Signal.Restrained.test,
    ``LogRank.Signal.atom_value,
    ``LogRank.Signal.offset_right,
    ``LogRank.Signal.interaction_eq,
    ``LogRank.Signal.EntropyTest.claim]),
  (``LogRank.Signal.Restrained.proxy_bound, [
    ``LogRank.Signal.Restrained.quadratic,
    ``LogRank.Signal.row_projector,
    ``LogRank.Signal.Restrained.factor,
    ``LogRank.Signal.quadratic_fee,
    ``LogRank.Signal.opposite_entropy,
    ``LogRank.Signal.centered_fee,
    ``LogRank.OrthogonalBound.make]),
  (``LogRank.Signal.Restrained.rank_energy, [
    ``LogRank.Signal.Restrained.proxy_bound,
    ``LogRank.Signal.residual_rank,
    ``LogRank.Signal.interaction_square]),
  (``LogRank.Signal.Restrained.rigidity, [
    ``LogRank.Signal.Restrained.proxy_bound,
    ``LogRank.Signal.Restrained.test]),
  (``LogRank.Signal.Fits.protocol, [
    ``LogRank.Signal.UniformTest.levels,
    ``LogRank.Signal.UniformTest.direction,
    ``LogRank.Signal.UniformTest.patch,
    ``LogRank.Signal.Fits.incompatible,
    ``LogRank.Signal.Fits.transfer,
    ``LogRank.Signal.Pays.transfer,
    ``LogRank.Signal.Lifted.remainder_le,
    ``LogRank.Signal.lift_law,
    ``LogRank.Signal.normalize_likelihood,
    ``LogRank.Signal.scaled_loss,
    ``LogRank.Signal.Restrained.rigidity,
    ``LogRank.Signal.quiet]),
  (``LogRank.Signal.Fits.observed, [
    ``LogRank.Signal.Fits.protocol,
    ``LogRank.MenuObservation.encode,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Signal.observed_gap, [
    ``LogRank.Signal.fits_of_colors,
    ``LogRank.computes_cover_height,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Signal.minimal_menu, [
    ``LogRank.Signal.Fits.menu,
    ``LogRank.Signal.Fits.protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Signal.budget_menu, [
    ``LogRank.Signal.fits_of_menus,
    ``LogRank.computes_cover_height,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Signal.claim_iff_budget, [
    ``LogRank.Signal.Fits.protocol,
    ``LogRank.Signal.fits_of_computes,
    ``LogRank.Signal.Restrained.rigidity]),
  (``LogRank.Signal.Quiet.transfer, [
    ``LogRank.Signal.Lifted.move_relative,
    ``LogRank.Signal.difference_move,
    ``LogRank.Signal.mean_log_le,
    ``LogRank.Signal.transform_le_iff]),
  (``LogRank.Signal.Opt.squared_likelihood, [
    ``LogRank.Signal.transform_le_iff,
    ``LogRank.Signal.tilted,
    ``LogRank.Signal.Opt.line]),
  (``LogRank.Signal.Quiet.floor, [
    ``LogRank.Signal.Restrained.rank_energy,
    ``LogRank.Signal.Quiet.energy_le]),
  (``LogRank.Signal.aligned_block, [
    ``LogRank.Signal.Quiet.floor,
    ``LogRank.Signal.Opt.squared_likelihood,
    ``LogRank.Signal.choose_core,
    ``LogRank.Signal.retain_set,
    ``LogRank.Signal.Quiet.regular,
    ``LogRank.Signal.Quiet.restrict_ratio,
    ``LogRank.Signal.Quiet.transfer,
    ``LogRank.Signal.Regular.signed,
    ``LogRank.Signal.Regular.backed]),
  (``LogRank.Signal.Separates.protocol, [
    ``LogRank.Signal.UniformTest.levels,
    ``LogRank.Signal.Separates.transfer,
    ``LogRank.Signal.Separates.excludes,
    ``LogRank.Signal.aligned_block,
    ``LogRank.Signal.Aligned.rigidity,
    ``LogRank.Signal.Restrained.proxy_bound]),
  (``LogRank.Grid.DenseErrors.bound, [
    ``LogRank.Grid.DenseErrors.shrink,
    ``LogRank.Grid.DenseErrors.slow,
    ``LogRank.Grid.many_hits,
    ``LogRank.Grid.avg_cons,
    ``LogRank.Grid.keep_pow]),
  (``LogRank.Grid.sample, [
    ``LogRank.Grid.DenseErrors.bound,
    ``LogRank.Grid.expected,
    ``LogRank.Grid.avg_reindex,
    ``LogRank.Grid.avg_list,
    ``LogRank.Grid.select_lists,
    ``LogRank.Grid.union_price]),
  (``LogRank.Grid.Ramsey.protocol, [
    ``LogRank.Grid.Ramsey.direction,
    ``LogRank.Grid.Ramsey.patch,
    ``LogRank.Grid.dense_of_best,
    ``LogRank.Grid.sample,
    ``LogRank.Correlation.maximize,
    ``LogRank.Correlation.Optimum.err,
    ``LogRank.SignTest.split_sides,
    ``LogRank.finite_reduction]),
  (``LogRank.Grid.claim_iff_test, [
    ``LogRank.Grid.AtSize.protocol,
    ``LogRank.Grid.Ramsey.protocol,
    ``LogRank.Grid.menus_test,
    ``LogRank.Grid.ramsey_of_menus,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.Grid.sample]),
  (``LogRank.Grid.GraphAt.atSize, [
    ``LogRank.Grid.diagonal_list,
    ``LogRank.Dilute.rank_mirror,
    ``LogRank.rank_pullInputs,
    ``LogRank.color_rank_le]),
  (``LogRank.Grid.claim_iff_graph, [
    ``LogRank.Grid.menus_graph,
    ``LogRank.Grid.diagonal_clique,
    ``LogRank.Grid.GraphAt.atSize,
    ``LogRank.Grid.Ramsey.protocol,
    ``LogRank.Grid.sample,
    ``LogRank.Grid.Test.claim,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Grid.GraphAt.direct, [
    ``LogRank.Grid.SquareAt.direct_protocol,
    ``LogRank.Grid.AtCap.protocol,
    ``LogRank.Grid.SquareAt.extract,
    ``LogRank.Grid.sample,
    ``LogRank.SignTest.split_sides,
    ``LogRank.StripStep.compute]),
  (``LogRank.Grid.SquareAt.sharp, [
    ``LogRank.Grid.SquareAt.levels,
    ``LogRank.Grid.SquareAt.step,
    ``LogRank.Grid.SquareAt.extract,
    ``LogRank.Grid.SquareAt.patch,
    ``LogRank.SparsePhase.finish,
    ``LogRank.CorrectionPower.height_dyadic,
    ``LogRank.Grid.AtCap.direction]),
  (``LogRank.Grid.claim_iff_scale, [
    ``LogRank.Grid.GraphTest.scale_test,
    ``LogRank.Grid.ScaleTest.claim,
    ``LogRank.Grid.CliqueAt.sharp,
    ``LogRank.Grid.CliqueAt.square,
    ``LogRank.Grid.target_price,
    ``LogRank.Grid.SquareAt.sharp,
    ``LogRank.Grid.scale_bound,
    ``LogRank.Grid.sample,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Grid.DenseErrors.sample_many, [
    ``LogRank.Grid.DenseErrors.parallel,
    ``LogRank.Grid.avg_power,
    ``LogRank.Grid.DenseErrors.bound,
    ``LogRank.Grid.expected,
    ``LogRank.Grid.many_price,
    ``LogRank.Grid.select_point,
    ``LogRank.Grid.hit_one]),
  (``LogRank.Grid.Shared.protocol, [
    ``LogRank.Grid.Shared.forces,
    ``LogRank.Grid.same_word,
    ``LogRank.Grid.DenseErrors.sample_many,
    ``LogRank.Dilute.rank_mirror,
    ``LogRank.Grid.AtCap.protocol,
    ``LogRank.Grid.Shared.extract]),
  (``LogRank.Grid.all_layers, [
    ``LogRank.Grid.clique_from_menus,
    ``LogRank.Grid.same_class,
    ``LogRank.covers_iff_menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover])]

private def checkList8 : List (Name × List Name) := [
  (``LogRank.Grid.claim_iff_log_clique, [
    ``LogRank.Grid.all_layers,
    ``LogRank.Grid.EveryLayer.restrict,
    ``LogRank.Grid.LogClique.claim,
    ``LogRank.Grid.depth_poly,
    ``LogRank.Grid.at_log,
    ``LogRank.Grid.log_side,
    ``LogRank.Grid.Shared.protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Grid.claim_iff_every_layer, [
    ``LogRank.Grid.all_layers,
    ``LogRank.Grid.LogClique.claim,
    ``LogRank.Grid.DenseErrors.sample_many,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Grid.Often.shared, [
    ``LogRank.Grid.Exponent.pull,
    ``LogRank.Grid.Exponent.shared,
    ``LogRank.Grid.conjunction_rank,
    ``LogRank.Grid.common_iff,
    ``LogRank.Grid.place_order,
    ``LogRank.Dilute.rank_table]),
  (``LogRank.Grid.fixed_cost, [
    ``LogRank.Grid.protocol_of_often,
    ``LogRank.Grid.window_price,
    ``LogRank.Grid.Often.shared,
    ``LogRank.Grid.Shared.protocol]),
  (``LogRank.Grid.failure_fixed, [
    ``LogRank.Grid.FixedClique.claim,
    ``LogRank.Grid.fixed_cost,
    ``LogRank.Grid.DenseErrors.sample_many]),
  (``LogRank.FourTree.network_rank, [
    ``LogRank.FourTree.liftGate_rank,
    ``LogRank.FourTree.liftGate_eq,
    ``LogRank.Grid.meet_rank,
    ``LogRank.Dilute.rank_table,
    ``LogRank.rank_sub]),
  (``LogRank.FourTree.influence, [
    ``LogRank.FourTree.bias_succ,
    ``LogRank.FourTree.avg_quad,
    ``LogRank.FourTree.gate_sign,
    ``LogRank.FourTree.avg_pair,
    ``LogRank.FourTree.contraction,
    ``LogRank.FourTree.extend_one,
    ``LogRank.FourTree.corners]),
  (``LogRank.FourTree.batch, [
    ``LogRank.FourTree.acceptance,
    ``LogRank.FourTree.influence]),
  (``LogRank.FourTree.spent_moment, [
    ``LogRank.FourTree.leaf_cost,
    ``LogRank.FourTree.used_size,
    ``LogRank.FourTree.avg_pi,
    ``LogRank.FourTree.half_power]),
  (``LogRank.FourTree.refresh_price, [
    ``LogRank.FourTree.success_change,
    ``LogRank.FourTree.batch,
    ``LogRank.FourTree.product_price,
    ``LogRank.FourTree.whole_power]),
  (``LogRank.FourTree.panel_price, [
    ``LogRank.FourTree.trade_twice,
    ``LogRank.FourTree.panel_change,
    ``LogRank.FourTree.refresh_price,
    ``LogRank.FourTree.spent_moment,
    ``LogRank.FourTree.column_step,
    ``LogRank.FourTree.extend_column]),
  (``LogRank.FourTree.event_many, [
    ``LogRank.FourTree.event_price,
    ``LogRank.Grid.avg_reindex,
    ``LogRank.Grid.avg_power,
    ``LogRank.FourTree.panel_price]),
  (``LogRank.FourTree.construct, [
    ``LogRank.FourTree.event_many,
    ``LogRank.FourTree.event_full,
    ``LogRank.FourTree.avoid,
    ``LogRank.FourTree.bothWays_rank,
    ``LogRank.FourTree.source_rank,
    ``LogRank.FourTree.network_rank,
    ``LogRank.Grid.conjunction_rank,
    ``LogRank.Grid.common_iff]),
  (``LogRank.FourTree.rank_ramsey, [
    ``LogRank.FourTree.small_rank,
    ``LogRank.FourTree.label_graph,
    ``LogRank.FourTree.construct,
    ``LogRank.FourTree.graph_price,
    ``LogRank.FourTree.copies_price,
    ``LogRank.FourTree.copies_bounds,
    ``LogRank.FourTree.rank_bits,
    ``LogRank.FourTree.panel_price,
    ``LogRank.FourTree.contraction]),
  (``LogRank.FourTree.not_fixed, [
    ``LogRank.FourTree.graph_family,
    ``LogRank.FourTree.gap_at,
    ``LogRank.FourTree.exponential_gap,
    ``LogRank.FourTree.rank_ramsey]),
  (``LogRank.FourTree.logarithmic, [
    ``LogRank.FourTree.quotient_height,
    ``LogRank.FourTree.graph_family,
    ``LogRank.FourTree.rank_ramsey]),
  (``LogRank.FourTree.power_bound, [
    ``LogRank.FourTree.depth_growth,
    ``LogRank.FourTree.beats_polynomial,
    ``LogRank.FourTree.sharpen_rate,
    ``LogRank.FourTree.lower_exponent,
    ``LogRank.FourTree.window_depth,
    ``LogRank.FourTree.rank_ramsey,
    ``LogRank.FourTree.trade_twice,
    ``LogRank.FourTree.corners]),
  (``LogRank.FourTree.limit_example, [
    ``LogRank.FourTree.power_bound,
    ``LogRank.FourTree.construct]),
  (``LogRank.FourTree.graph_rank, [
    ``LogRank.FourTree.agree_rank,
    ``LogRank.FourTree.directed_rank,
    ``LogRank.Grid.meet_rank,
    ``LogRank.FourTree.liftGate_eq]),
  (``LogRank.FourTree.pattern_upper, [
    ``LogRank.FourTree.vertex_bound,
    ``LogRank.FourTree.vertex_step,
    ``LogRank.FourTree.extend_pattern,
    ``LogRank.FourTree.old_graph,
    ``LogRank.FourTree.request_bound,
    ``LogRank.FourTree.trade_twice,
    ``LogRank.FourTree.spent_moment,
    ``LogRank.FourTree.test_price,
    ``LogRank.FourTree.contraction]),
  (``LogRank.FourTree.two_color_sample, [
    ``LogRank.FourTree.embedding_pattern,
    ``LogRank.FourTree.pattern_upper,
    ``LogRank.Grid.avg_reindex,
    ``LogRank.FourTree.detect,
    ``LogRank.FourTree.pattern_full,
    ``LogRank.Grid.select_point]),
  (``LogRank.FourTree.ramsey_graph, [
    ``LogRank.FourTree.sample_graph,
    ``LogRank.FourTree.graph_rank,
    ``LogRank.FourTree.two_color_sample,
    ``LogRank.FourTree.agree_price,
    ``LogRank.FourTree.subset_price,
    ``LogRank.FourTree.factorial_price,
    ``LogRank.FourTree.halfSize_price]),
  (``LogRank.FourTree.ramsey_power, [
    ``LogRank.FourTree.ramsey_gap,
    ``LogRank.FourTree.ramsey_graph,
    ``LogRank.FourTree.factor_growth,
    ``LogRank.FourTree.beats_polynomial,
    ``LogRank.FourTree.pattern_upper,
    ``LogRank.FourTree.corners]),
  (``LogRank.FourTree.ramsey_example, [
    ``LogRank.FourTree.ramsey_power,
    ``LogRank.FourTree.two_color_sample]),
  (``LogRank.FourTree.near_index, [
    ``LogRank.FourTree.diagonal_cost,
    ``LogRank.FourTree.diagonal_shortage,
    ``LogRank.computes_min,
    ``LogRank.Computes.covers,
    ``LogRank.computes_direct]),
  (``LogRank.FourTree.Combines.defect, [
    ``LogRank.FourTree.Combines.count,
    ``LogRank.FourTree.cell_index,
    ``LogRank.Grid.same_class,
    ``LogRank.MenuObservation.gap,
    ``LogRank.no_cover_iff_gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.FourTree.Combines.ranks, [
    ``LogRank.FourTree.Combines.messages,
    ``LogRank.FourTree.Combines.count,
    ``LogRank.SparsePhase.root]),
  (``LogRank.FourTree.competition, [
    ``LogRank.FourTree.ramsey_power,
    ``LogRank.FourTree.near_index,
    ``LogRank.FourTree.stable_menus,
    ``LogRank.rect_adaptive,
    ``LogRank.FourTree.Combines.defect,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Queries.Via.upper, [
    ``LogRank.Queries.Via.simulate,
    ``LogRank.Queries.compose,
    ``LogRank.Queries.graft_eval,
    ``LogRank.Queries.graft_depth,
    ``LogRank.SparsePhase.root]),
  (``LogRank.Queries.separation, [
    ``LogRank.Queries.high_rank,
    ``LogRank.Queries.questions_lower,
    ``LogRank.Queries.single,
    ``LogRank.Queries.binary_queries,
    ``LogRank.Queries.Via.upper,
    ``LogRank.FourTree.competition,
    ``LogRank.FourTree.pattern_upper,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Orbit.delta_rank, [
    ``LogRank.rank_cross,
    ``LogRank.Orbit.difference_rank,
    ``LogRank.Orbit.difference_eval]),
  (``LogRank.Orbit.sensitivity_rank, [
    ``LogRank.Orbit.curve_deg,
    ``LogRank.Orbit.delta_rank,
    ``LogRank.Orbit.curve_range,
    ``LogRank.Orbit.endpoint,
    ``LogRank.Orbit.sensitivity,
    ``Polynomial.Chebyshev.T_derivative_eq_U,
    ``Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one])]

private def checkList9 : List (Name × List Name) := [
  (``LogRank.Address.Rule.compress, [
    ``LogRank.Address.cut_exists,
    ``LogRank.Address.crossed_iff,
    ``LogRank.Address.side_test,
    ``LogRank.Address.crossed_rank,
    ``LogRank.Address.has_trigger,
    ``LogRank.Dilute.rank_table,
    ``LogRank.row_separator]),
  (``LogRank.Address.Free.bound, [
    ``LogRank.Address.Free.rank,
    ``LogRank.Address.probe_hits,
    ``LogRank.Address.response_flip,
    ``LogRank.Orbit.sensitivity_rank]),
  (``LogRank.Profile.color_vc, [
    ``LogRank.Profile.small_size,
    ``LogRank.Profile.color,
    ``LogRank.Profile.choose_side,
    ``LogRank.Profile.split_count,
    ``LogRank.Profile.extend,
    ``LogRank.Profile.same_side]),
  (``LogRank.Address.Rule.clusters, [
    ``LogRank.Address.Rule.compress,
    ``LogRank.Address.free_set,
    ``LogRank.Address.Free.bound,
    ``LogRank.Profile.color_vc,
    ``LogRank.Address.class_price]),
  (``LogRank.Address.shared, [
    ``LogRank.Address.Realizes.clusters,
    ``LogRank.Address.Clusters.common,
    ``LogRank.Grid.same_class]),
  (``LogRank.Address.claim_iff_addresses, [
    ``LogRank.Address.of_menus,
    ``LogRank.Address.of_cover,
    ``LogRank.Address.Clusters.realizes,
    ``LogRank.Address.ModelTest.layers,
    ``LogRank.Address.shared,
    ``LogRank.Grid.claim_iff_every_layer,
    ``LogRank.Grid.Shared.protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Contexts.Describes.clusters, [
    ``LogRank.Contexts.compress,
    ``LogRank.Contexts.common_gate,
    ``LogRank.Contexts.dimension,
    ``LogRank.Address.Free.bound,
    ``LogRank.Profile.color_vc,
    ``LogRank.Orbit.sensitivity_rank,
    ``LogRank.Dilute.rank_table]),
  (``LogRank.Contexts.Supplied.clusters, [
    ``LogRank.Contexts.combine,
    ``LogRank.Contexts.Supplied.response_bound,
    ``LogRank.Contexts.supply_entry,
    ``LogRank.Contexts.Changes.clusters,
    ``LogRank.Contexts.match_rank,
    ``LogRank.Contexts.match_trigger,
    ``LogRank.Contexts.shift_rank,
    ``LogRank.Contexts.Describes.clusters]),
  (``LogRank.Contexts.Selector.selector, [
    ``LogRank.Contexts.Selector.response_lower,
    ``LogRank.Contexts.Selector.describes,
    ``LogRank.Contexts.Selector.lower,
    ``LogRank.Contexts.Selector.upper,
    ``LogRank.Contexts.Selector.single_query]),
  (``LogRank.Contexts.Selector.unavoidable, [
    ``LogRank.Contexts.Selector.forced,
    ``LogRank.Contexts.Selector.uses_data,
    ``LogRank.Contexts.Selector.read_control]),
  (``LogRank.Contexts.Selector.gap, [
    ``LogRank.Contexts.Selector.unavoidable,
    ``LogRank.Contexts.Selector.costly,
    ``LogRank.Contexts.Selector.upper,
    ``LogRank.Contexts.Selector.joint_matches,
    ``LogRank.Contexts.Selector.joint_describes,
    ``LogRank.Contexts.Selector.joint_cost]),
  (``LogRank.Contexts.Selector.prices, [
    ``LogRank.Contexts.Selector.bill,
    ``LogRank.Contexts.Selector.column_hits,
    ``LogRank.Contexts.Selector.encode_test,
    ``LogRank.Contexts.Selector.patterns,
    ``LogRank.Contexts.Selector.label_classes,
    ``LogRank.code_columns]),
  (``LogRank.Contexts.Probes.rank_graph, [
    ``LogRank.Contexts.Probes.miss_rank,
    ``LogRank.Contexts.Probes.blocked_rank,
    ``LogRank.rank_sub]),
  (``LogRank.Contexts.Probes.tradeoff, [
    ``LogRank.Contexts.Selector.bill,
    ``LogRank.Contexts.Probes.one_side,
    ``LogRank.Contexts.Probes.volume,
    ``LogRank.Contexts.Probes.capacity,
    ``LogRank.Contexts.Probes.box,
    ``LogRank.Contexts.Probes.projected,
    ``LogRank.Contexts.Selector.patterns]),
  (``LogRank.Contexts.Probes.barrier, [
    ``LogRank.Contexts.Probes.two,
    ``LogRank.Contexts.Probes.rank_graph,
    ``LogRank.Contexts.Probes.short,
    ``LogRank.Contexts.Probes.finish,
    ``LogRank.Contexts.Probes.final_read,
    ``LogRank.Contexts.Probes.dichotomy,
    ``LogRank.Contexts.Probes.tradeoff,
    ``LogRank.Contexts.Selector.upper,
    ``LogRank.Contexts.Selector.describes,
    ``LogRank.sendLeft,
    ``LogRank.sendRight]),
  (``LogRank.Literals.claim_iff_paired, [
    ``LogRank.Literals.of_protocol,
    ``LogRank.Literals.units,
    ``LogRank.Literals.UnitFit.paired,
    ``LogRank.Literals.SmallFit.cover,
    ``LogRank.Literals.Fit.guards,
    ``LogRank.Literals.increase,
    ``LogRank.Literals.hull,
    ``LogRank.Profile.color_vc,
    ``LogRank.claim_iff_covers]),
  (``LogRank.Literals.short_signed, [
    ``LogRank.Literals.maximal,
    ``LogRank.Literals.Free.card,
    ``LogRank.Literals.length_bound,
    ``LogRank.Literals.read_sums,
    ``LogRank.Literals.encode_sums,
    ``LogRank.Literals.signed,
    ``LogRank.Literals.swap_member,
    ``LogRank.Literals.split_signs,
    ``LogRank.Scores.column_read]),
  (``LogRank.Literals.column_bound, [
    ``LogRank.Literals.shrink,
    ``LogRank.Literals.descend,
    ``LogRank.Literals.lost,
    ``LogRank.Literals.separate,
    ``LogRank.Literals.Full.extend_two,
    ``LogRank.Profile.choose_side,
    ``LogRank.Profile.small_size]),
  (``LogRank.Literals.examples, [
    ``LogRank.Literals.table_rank,
    ``LogRank.Literals.cheap,
    ``LogRank.Literals.Separates.full,
    ``LogRank.Literals.exists_family,
    ``LogRank.Literals.project_count,
    ``LogRank.Literals.overwrite,
    ``LogRank.sendLeft,
    ``LogRank.sendRight]),
  (``LogRank.Literals.every_signed, [
    ``LogRank.Literals.split_signs,
    ``LogRank.Literals.Fit.guards,
    ``LogRank.Literals.Free.card,
    ``LogRank.Literals.direct,
    ``LogRank.Literals.actual,
    ``LogRank.Literals.column_bound]),
  (``LogRank.Literals.not_pinned, [
    ``LogRank.Literals.examples_gap,
    ``LogRank.Literals.examples,
    ``LogRank.Literals.obstruction,
    ``LogRank.Literals.cubic_small,
    ``LogRank.Literals.example_height,
    ``LogRank.Literals.column_bound]),
  (``LogRank.Literals.examples_gap, [
    ``LogRank.Literals.obstruction,
    ``LogRank.Literals.of_protocol,
    ``LogRank.Literals.examples]),
  (``LogRank.Literals.represent, [
    ``LogRank.Literals.constant_law,
    ``LogRank.Literals.local_pin,
    ``LogRank.Literals.detect,
    ``LogRank.Literals.slice,
    ``LogRank.Literals.Preserves.row]),
  (``LogRank.Literals.Rigid.restrict, [
    ``LogRank.Literals.to_pins,
    ``LogRank.Literals.NearAffine.preserves,
    ``LogRank.Literals.small_quad]),
  (``LogRank.Literals.obtain_hash, [
    ``LogRank.Literals.size_limit,
    ``LogRank.Literals.pivot,
    ``LogRank.Literals.recover,
    ``LogRank.Literals.firstDiff_ne]),
  (``LogRank.Literals.rigid_full, [
    ``LogRank.Literals.lookup_rank,
    ``LogRank.Literals.lookup_protocol,
    ``LogRank.Literals.Hashes.full,
    ``LogRank.Literals.index_final,
    ``LogRank.Literals.glue_records,
    ``LogRank.Literals.share,
    ``LogRank.Literals.index_advance,
    ``LogRank.Literals.obtain_hash,
    ``LogRank.Literals.represent,
    ``LogRank.sendLeft,
    ``LogRank.sendRight]),
  (``LogRank.Literals.not_affine, [
    ``LogRank.Literals.scale,
    ``LogRank.Literals.cubic_small,
    ``LogRank.Literals.rigid_full,
    ``LogRank.Literals.Rigid.restrict,
    ``LogRank.Literals.NearAffine.preserves,
    ``LogRank.Literals.obstruction,
    ``LogRank.Literals.column_bound]),
  (``LogRank.Literals.scale, [
    ``LogRank.Literals.of_protocol,
    ``LogRank.Literals.rigid_full,
    ``LogRank.Literals.obstruction]),
  (``LogRank.Panels.claim_iff_either, [
    ``LogRank.Panels.one_menu,
    ``LogRank.Panels.one_cover,
    ``LogRank.Panels.of_cover,
    ``LogRank.Panels.Family.protocol,
    ``LogRank.Panels.Family.rounds,
    ``LogRank.Panels.Switches.step,
    ``LogRank.Panels.Family.split,
    ``LogRank.rank_cross,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Panels.change_color, [
    ``LogRank.Panels.one_cover,
    ``LogRank.covers_iff_menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Panels.charge_each, [
    ``LogRank.Panels.one_menu,
    ``LogRank.Signal.fits_of_computes,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Panels.gap_of_charge, [
    ``LogRank.Panels.one_cover,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover])]

private def checkList10 : List (Name × List Name) := [
  (``LogRank.Panels.one_observation, [
    ``LogRank.Panels.one_cover,
    ``LogRank.MenuObservation.decode,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Paths.Iso.scaled, [
    ``LogRank.Paths.Iso.probe,
    ``LogRank.Paths.Iso.preserve,
    ``LogRank.Correlation.trace_bound]),
  (``LogRank.Paths.isometry, [
    ``LogRank.Paths.Causal.after_step,
    ``LogRank.Paths.Causal.first,
    ``LogRank.Paths.words_sum]),
  (``LogRank.Paths.path_rate, [
    ``LogRank.Paths.isometry,
    ``LogRank.Paths.Iso.log_bound,
    ``LogRank.Paths.Iso.scaled,
    ``LogRank.Paths.jensen2]),
  (``LogRank.Paths.compare, [
    ``LogRank.Paths.path_rate,
    ``LogRank.Paths.coin_iso,
    ``LogRank.Paths.mask_rank,
    ``LogRank.Paths.same_sign,
    ``LogRank.Paths.Valid.causal]),
  (``LogRank.Paths.transfer, [
    ``LogRank.Paths.compare,
    ``LogRank.Paths.realized,
    ``LogRank.Paths.valid_prediction,
    ``LogRank.Paths.marginal,
    ``LogRank.Paths.signed_rank,
    ``LogRank.Paths.Iso.scaled,
    ``LogRank.Correlation.trace_bound]),
  (``LogRank.Saddle.bounded_slope, [
    ``LogRank.Saddle.initial_degree,
    ``LogRank.Saddle.initial_bound,
    ``LogRank.Saddle.remainder,
    ``LogRank.Saddle.end_upper,
    ``LogRank.Saddle.arg_derivative,
    ``Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one]),
  (``LogRank.Saddle.interval, [
    ``LogRank.Saddle.max_value,
    ``LogRank.Saddle.probe_bound,
    ``LogRank.Saddle.bounded_slope,
    ``LogRank.Saddle.charge_rank,
    ``LogRank.Saddle.flat_energy]),
  (``LogRank.Saddle.turn_profit, [
    ``LogRank.Saddle.advance,
    ``LogRank.Saddle.conserve,
    ``LogRank.Saddle.telescopes,
    ``LogRank.Saddle.turn_level,
    ``LogRank.Saddle.square_avg]),
  (``LogRank.Saddle.shift_bound, [
    ``LogRank.Saddle.no_loss,
    ``LogRank.Saddle.reward,
    ``LogRank.Saddle.upper,
    ``LogRank.Saddle.mean_energy,
    ``LogRank.Saddle.admissible,
    ``LogRank.Saddle.turn_profit,
    ``LogRank.Saddle.le_potential,
    ``LogRank.Saddle.bounded_slope]),
  (``LogRank.Saddle.factor_controls, [
    ``LogRank.Saddle.interval,
    ``LogRank.Saddle.shift_bound,
    ``LogRank.Saddle.dot_pair,
    ``LogRank.Saddle.regroup]),
  (``LogRank.Saddle.controls, [
    ``LogRank.Saddle.factor,
    ``LogRank.Scores.largest,
    ``LogRank.Saddle.factor_controls,
    ``LogRank.Saddle.row_same,
    ``LogRank.Saddle.col_same,
    ``LogRank.Saddle.full_injective,
    ``LogRank.Saddle.mean_energy,
    ``LogRank.Saddle.conserve]),
  (``LogRank.Saddle.flow, [
    ``LogRank.Saddle.controls,
    ``LogRank.Saddle.Controls.move,
    ``LogRank.Saddle.account,
    ``LogRank.Saddle.interval,
    ``LogRank.Saddle.shift_bound,
    ``LogRank.Saddle.admissible,
    ``LogRank.Saddle.conserve,
    ``LogRank.Saddle.bounded_slope,
    ``Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one]),
  (``LogRank.Saddle.drop, [
    ``LogRank.Saddle.local_diff,
    ``LogRank.Saddle.local_bill,
    ``LogRank.Saddle.excess_bound,
    ``LogRank.Saddle.root_id,
    ``LogRank.Saddle.avg_void]),
  (``LogRank.Saddle.Pieces.entropy, [
    ``LogRank.Saddle.Pieces.tangent,
    ``LogRank.Saddle.piece_charge,
    ``LogRank.Saddle.piece_tangent,
    ``LogRank.Saddle.Pieces.mean,
    ``LogRank.Signal.portion]),
  (``LogRank.Saddle.width_flow, [
    ``LogRank.Saddle.relative,
    ``LogRank.Saddle.pieces,
    ``LogRank.Saddle.normalize,
    ``LogRank.Saddle.Pieces.pay,
    ``LogRank.Saddle.drop,
    ``LogRank.Saddle.Relative.move,
    ``LogRank.Saddle.account]),
  (``LogRank.Saddle.Violation.both, [
    ``LogRank.Saddle.Violation.cost,
    ``LogRank.Saddle.width_flow,
    ``LogRank.Panels.one_cover,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Saddle.Violation.observed, [
    ``LogRank.Saddle.width_flow,
    ``LogRank.Panels.gap_each,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Saddle.menu_budget, [
    ``LogRank.Saddle.relative,
    ``LogRank.Saddle.Pieces.entropy,
    ``LogRank.Panels.one_menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Saddle.gap_head, [
    ``LogRank.Saddle.avg_head,
    ``LogRank.Saddle.init_mix,
    ``LogRank.Saddle.suff_mix,
    ``LogRank.Saddle.avg_swap]),
  (``LogRank.Saddle.gap_two, [
    ``LogRank.Saddle.mix_left,
    ``LogRank.Saddle.mix_right,
    ``LogRank.Saddle.avg_bit,
    ``LogRank.Saddle.Relative.pay]),
  (``LogRank.Saddle.shift_gap, [
    ``LogRank.Saddle.shift_head_gap,
    ``LogRank.Saddle.shift_tail_eq,
    ``LogRank.Saddle.gap_head,
    ``LogRank.Saddle.gap_two,
    ``LogRank.Saddle.shift_fair,
    ``LogRank.Saddle.hits_head]),
  (``LogRank.Saddle.shift_upper, [
    ``LogRank.Saddle.shift_fair,
    ``LogRank.Saddle.shift_fair_left,
    ``LogRank.Saddle.Relative.bound]),
  (``LogRank.Saddle.example_rank, [
    ``LogRank.Saddle.shift_rank,
    ``LogRank.Contexts.add_rank]),
  (``LogRank.Saddle.example_range, [
    ``LogRank.Saddle.hits_bound]),
  (``LogRank.Saddle.example_width, [
    ``LogRank.Saddle.relative,
    ``LogRank.Saddle.shift_gap,
    ``LogRank.Saddle.shift_upper,
    ``LogRank.Saddle.example_constraint,
    ``LogRank.Saddle.pair_point]),
  (``LogRank.Saddle.real_barrier, [
    ``LogRank.Saddle.no_relative,
    ``LogRank.Saddle.example_constraint,
    ``LogRank.Saddle.example_range,
    ``LogRank.Saddle.example_rank,
    ``LogRank.Saddle.controls,
    ``LogRank.Saddle.relative,
    ``LogRank.Saddle.fee_small,
    ``LogRank.FourTree.beats_polynomial]),
  (``LogRank.Saddle.assess_le, [
    ``LogRank.Saddle.assess_head,
    ``LogRank.Saddle.gap_head,
    ``LogRank.Saddle.assessOne_le,
    ``LogRank.Saddle.gap_two]),
  (``LogRank.Saddle.test_bound, [
    ``LogRank.Saddle.assess_le,
    ``LogRank.Saddle.price_floor,
    ``LogRank.Signal.portion]),
  (``LogRank.Saddle.test_row, [
    ``LogRank.Saddle.table_reflect,
    ``LogRank.Saddle.hits_second,
    ``LogRank.SignTest.second]),
  (``LogRank.Saddle.test_large, [
    ``LogRank.Saddle.row_err,
    ``LogRank.Saddle.cost_poly,
    ``LogRank.Saddle.mirror,
    ``LogRank.Saddle.hits_fourth,
    ``LogRank.SignTest.fourth,
    ``LogRank.SignTest.second]),
  (``LogRank.Saddle.robust_barrier, [
    ``LogRank.Saddle.robust_constraint,
    ``LogRank.Saddle.test_large,
    ``LogRank.Saddle.test_bound,
    ``LogRank.Saddle.relative,
    ``LogRank.Saddle.fee_small])]

private def checkList11 : List (Name × List Name) := [
  (``LogRank.Saddle.robust_width, [
    ``LogRank.Saddle.relative,
    ``LogRank.Saddle.robust_constraint]),
  (``LogRank.Saddle.blend_relative, [
    ``LogRank.Saddle.avg_tangent,
    ``LogRank.Saddle.blend_pay,
    ``LogRank.Saddle.blend_mean,
    ``LogRank.Signal.portion]),
  (``LogRank.Saddle.public_menu, [
    ``LogRank.Saddle.public_depth,
    ``LogRank.Saddle.blend_relative,
    ``LogRank.Saddle.relative,
    ``LogRank.Panels.one_menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Saddle.word_criterion, [
    ``LogRank.Saddle.cheap_words,
    ``LogRank.Saddle.score_bound,
    ``LogRank.Saddle.avg_tangent,
    ``LogRank.Saddle.assess_le,
    ``LogRank.claim_iff_polyCost]),
  (``LogRank.Saddle.Samples.cost, [
    ``LogRank.Saddle.public_depth,
    ``LogRank.Saddle.robust_constraint]),
  (``LogRank.Saddle.sampling_barrier, [
    ``LogRank.Saddle.public_width,
    ``LogRank.Saddle.blend_relative,
    ``LogRank.Saddle.robust_barrier,
    ``LogRank.claim_iff_polyCost]),
  (``LogRank.Saddle.retained_mass, [
    ``LogRank.Saddle.score_cheap,
    ``LogRank.Saddle.score_trade,
    ``LogRank.Saddle.quad_bound,
    ``LogRank.Saddle.test_large,
    ``LogRank.Saddle.score_bound,
    ``LogRank.SignTest.fourth]),
  (``LogRank.Saddle.Samples.high_cost, [
    ``LogRank.Saddle.Samples.tail,
    ``LogRank.Saddle.retained_mass,
    ``LogRank.Saddle.picked_price,
    ``LogRank.Saddle.public_depth]),
  (``LogRank.Saddle.high_rank_mass, [
    ``LogRank.Saddle.Samples.tail,
    ``LogRank.Saddle.fee_small,
    ``LogRank.claim_iff_polyCost]),
  (``LogRank.Corners.Test.square, [
    ``LogRank.Corners.Test.cross,
    ``LogRank.Corners.Test.pay]),
  (``LogRank.Corners.by_relative, [
    ``LogRank.Corners.bill_identity,
    ``LogRank.Corners.deficit,
    ``LogRank.Saddle.Relative.pay]),
  (``LogRank.Corners.by_controls, [
    ``LogRank.Corners.bill_identity,
    ``LogRank.Corners.deficit,
    ``LogRank.Saddle.Controls.pay]),
  (``LogRank.Corners.Sparse.total, [
    ``LogRank.Corners.few_exceptions,
    ``LogRank.Corners.select_both,
    ``LogRank.Corners.incoming]),
  (``LogRank.Corners.Uniform.claim, [
    ``LogRank.Corners.Fits.square,
    ``LogRank.Corners.Test.square,
    ``LogRank.Corners.Sparse.total,
    ``LogRank.Corners.cut_size,
    ``LogRank.Grid.Test.claim,
    ``LogRank.Grid.AtSize.protocol]),
  (``LogRank.Corners.from_protocol, [
    ``LogRank.Literals.units]),
  (``LogRank.Corners.row_loss, [
    ``LogRank.Corners.pure,
    ``LogRank.Corners.avg_chord]),
  (``LogRank.Corners.col_loss, [
    ``LogRank.Corners.pure,
    ``LogRank.Corners.avg_chord]),
  (``LogRank.Corners.from_tree, [
    ``LogRank.Corners.from_protocol,
    ``LogRank.Corners.binary_test,
    ``LogRank.Corners.binary_sparse,
    ``LogRank.Corners.code_limited,
    ``LogRank.Corners.loss_off,
    ``LogRank.Corners.loss_self,
    ``LogRank.Corners.row_loss,
    ``LogRank.Corners.col_loss,
    ``LogRank.Saddle.Pieces.entropy,
    ``LogRank.Saddle.Pieces.pay]),
  (``LogRank.Corners.from_menu, [
    ``LogRank.Corners.from_tree,
    ``LogRank.Panels.one_menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Corners.claim_iff_uniform, [
    ``LogRank.Corners.from_tree,
    ``LogRank.Corners.Uniform.claim,
    ``LogRank.Corners.by_relative,
    ``LogRank.Corners.Test.cross,
    ``LogRank.Corners.select_both,
    ``LogRank.Grid.Test.claim]),
  (``LogRank.Corners.row_convex, [
    ``LogRank.Saddle.shift_bound,
    ``LogRank.Corners.center_ends,
    ``LogRank.Corners.center_fixed]),
  (``LogRank.Corners.col_concave, [
    ``LogRank.Saddle.shift_bound,
    ``LogRank.Corners.polar_ends]),
  (``LogRank.Corners.row_lipschitz, [
    ``LogRank.Corners.row_convex,
    ``LogRank.Corners.beyond_good,
    ``LogRank.Corners.back_bar,
    ``LogRank.Saddle.range_U]),
  (``LogRank.Corners.col_lipschitz, [
    ``LogRank.Corners.col_concave,
    ``LogRank.Corners.beyond_polar,
    ``LogRank.Corners.back_bound]),
  (``LogRank.Corners.inside_controls, [
    ``LogRank.Corners.gain_half,
    ``LogRank.Saddle.shift_bound,
    ``LogRank.Saddle.dot_pair]),
  (``LogRank.Corners.interior, [
    ``LogRank.Corners.by_controls,
    ``LogRank.Corners.endpoint_bound,
    ``LogRank.Corners.inside_invariant]),
  (``LogRank.Corners.ready, [
    ``LogRank.Corners.row_inside,
    ``LogRank.Corners.col_inside,
    ``LogRank.Corners.other,
    ``LogRank.Corners.inside_invariant,
    ``LogRank.Corners.inside_controls,
    ``LogRank.Saddle.factor,
    ``LogRank.Saddle.shift_bound,
    ``LogRank.Saddle.full_injective,
    ``Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one]),
  (``LogRank.Corners.combine, [
    ``LogRank.Corners.relative_range,
    ``LogRank.Corners.complement,
    ``LogRank.Saddle.Relative.pay]),
  (``LogRank.Corners.small_entropy, [
    ``LogRank.Corners.ent_bound,
    ``LogRank.Signal.portion,
    ``LogRank.Corners.scale_pos]),
  (``LogRank.Corners.claim_iff_together, [
    ``LogRank.Corners.ready_tree,
    ``LogRank.Corners.both_sparse,
    ``LogRank.Corners.small_entropy,
    ``LogRank.Corners.combine,
    ``LogRank.Corners.change,
    ``LogRank.Corners.Uniform.claim]),
  (``LogRank.Corners.obstruction_iff, [
    ``LogRank.Corners.claim_iff_uniform,
    ``LogRank.Corners.ready,
    ``LogRank.Corners.far_iff,
    ``LogRank.Saddle.shift_bound]),
  (``LogRank.Corners.big_gap, [
    ``LogRank.Corners.strong,
    ``LogRank.Corners.variance_chord,
    ``LogRank.Corners.energy_lost,
    ``LogRank.Corners.level_loss,
    ``LogRank.Saddle.reward,
    ``LogRank.Saddle.upper])]

private def checkList12 : List (Name × List Name) := [
  (``LogRank.Corners.pack, [
    ``LogRank.Corners.select_both,
    ``LogRank.Corners.ball_size,
    ``LogRank.Corners.weight_id,
    ``LogRank.Corners.weight_row]),
  (``LogRank.Corners.no_uniform_raw, [
    ``LogRank.Corners.scale_pack,
    ``LogRank.Corners.raw_far,
    ``LogRank.Corners.raw_gap,
    ``LogRank.Corners.big_gap,
    ``LogRank.Corners.pack,
    ``LogRank.Corners.rate_large,
    ``LogRank.Corners.lookup_rank,
    ``LogRank.Corners.raw_ready,
    ``LogRank.FourTree.beats_polynomial]),
  (``LogRank.Corners.chosen_ready, [
    ``LogRank.Corners.packet_bin,
    ``LogRank.Corners.combine,
    ``LogRank.Corners.change,
    ``LogRank.Saddle.Pieces.pay]),
  (``LogRank.Corners.OnLaws.ready, [
    ``LogRank.Corners.OnLaws.controls,
    ``LogRank.Corners.OnLaws.row_eq,
    ``LogRank.Corners.OnLaws.col_eq]),
  (``LogRank.Corners.contrast, [
    ``LogRank.Corners.raw_far,
    ``LogRank.Corners.raw_invariant,
    ``LogRank.Corners.raw_ready,
    ``LogRank.Corners.local_invariant,
    ``LogRank.Corners.local_ready,
    ``LogRank.Corners.local_sparse,
    ``LogRank.Corners.local_agree,
    ``LogRank.Corners.both_sparse,
    ``LogRank.Corners.short_lookup,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Charts.minor_of_basis, [
    ``LogRank.Charts.small_minors]),
  (``LogRank.Charts.Bounded.cube, [
    ``LogRank.Charts.Realize.compare,
    ``LogRank.Charts.Realize.dominate,
    ``LogRank.Charts.Realize.extreme,
    ``LogRank.Charts.linear_sum]),
  (``LogRank.Charts.threshold_code, [
    ``LogRank.Charts.threshold_size,
    ``LogRank.Charts.realize_sub,
    ``LogRank.Charts.different,
    ``LogRank.Charts.exclude,
    ``LogRank.Charts.walsh_size,
    ``LogRank.Charts.walsh_gram,
    ``LogRank.Charts.Bounded.cube,
    ``LogRank.Profile.color_vc]),
  (``LogRank.Charts.chart, [
    ``LogRank.Charts.minor_of_basis,
    ``LogRank.Scores.cramer_sum,
    ``LogRank.Scores.largest]),
  (``LogRank.Charts.Chart.round, [
    ``LogRank.Charts.encode,
    ``LogRank.Charts.threshold_code,
    ``LogRank.Charts.grid_exists]),
  (``LogRank.Charts.Chart.classes, [
    ``LogRank.Charts.bits_small,
    ``LogRank.Charts.small_payment,
    ``LogRank.Charts.near_square,
    ``LogRank.Charts.Chart.round]),
  (``LogRank.Charts.Chart.keep, [
    ``LogRank.Charts.Chart.classes,
    ``LogRank.Charts.select_part,
    ``LogRank.Charts.row_split,
    ``LogRank.Charts.col_split]),
  (``LogRank.Charts.remainder_nonneg, [
    ``LogRank.Corners.big_gap,
    ``LogRank.Charts.row_split]),
  (``LogRank.Charts.Chart.ready, [
    ``LogRank.Corners.inside_controls,
    ``LogRank.Saddle.shift_bound,
    ``LogRank.Corners.endpoint_bound]),
  (``LogRank.Charts.necessary, [
    ``LogRank.Corners.obstruction_iff,
    ``LogRank.Charts.chart,
    ``LogRank.Charts.Chart.ready,
    ``LogRank.Charts.Chart.keep,
    ``LogRank.Charts.pay_extra,
    ``LogRank.Charts.walsh_gram,
    ``LogRank.Profile.color_vc]),
  (``LogRank.Walsh.xor_rank, [
    ``LogRank.Walsh.diagonalize,
    ``LogRank.Walsh.square,
    ``LogRank.Charts.walsh_gram,
    ``LogRank.Walsh.add_char,
    ``LogRank.Walsh.cancel]),
  (``LogRank.Walsh.full, [
    ``LogRank.Walsh.integer_char,
    ``LogRank.Walsh.invert]),
  (``LogRank.Walsh.support_eq, [
    ``LogRank.Walsh.spectrum]),
  (``LogRank.Walsh.Multiple.part, [
    ``LogRank.Walsh.split,
    ``LogRank.Walsh.char_bit]),
  (``LogRank.Walsh.depth, [
    ``LogRank.Walsh.Multiple.large,
    ``LogRank.Walsh.Multiple.two,
    ``LogRank.Walsh.Multiple.part,
    ``LogRank.Walsh.split_size,
    ``LogRank.Walsh.xor_rank,
    ``LogRank.Walsh.support_eq,
    ``LogRank.Walsh.full,
    ``LogRank.Walsh.lower]),
  (``LogRank.Walsh.bias_split, [
    ``LogRank.Walsh.total_add,
    ``LogRank.Walsh.head_le,
    ``LogRank.Walsh.tail_eq]),
  (``LogRank.Walsh.pairing, [
    ``LogRank.Walsh.Piece.has]),
  (``LogRank.Walsh.selected, [
    ``LogRank.Walsh.selected_zero,
    ``LogRank.Walsh.combine,
    ``LogRank.Walsh.bias_split,
    ``LogRank.Walsh.det_step,
    ``LogRank.Walsh.shear_volume,
    ``LogRank.Walsh.pairing,
    ``LogRank.Walsh.triangular,
    ``LogRank.Walsh.cons_char]),
  (``LogRank.Walsh.bias_rank, [
    ``LogRank.Walsh.depth,
    ``LogRank.Walsh.selected,
    ``LogRank.Walsh.gram,
    ``LogRank.Walsh.det_integral,
    ``LogRank.Walsh.price_bound,
    ``LogRank.Walsh.bias_bound]),
  (``LogRank.Walsh.score_rank, [
    ``LogRank.Walsh.row_rank,
    ``LogRank.Walsh.translate_rank,
    ``LogRank.Walsh.bias_rank,
    ``LogRank.Walsh.row_abs,
    ``LogRank.Walsh.row_bound]),
  (``LogRank.Walsh.xor_sampler, [
    ``LogRank.Walsh.necessary_rank,
    ``LogRank.Walsh.paid_row,
    ``LogRank.Walsh.unpaid,
    ``LogRank.Saddle.row_lower,
    ``LogRank.Walsh.bias_rank,
    ``LogRank.Walsh.translate_rank]),
  (``LogRank.Angle.charge, [
    ``LogRank.Angle.trace_cauchy,
    ``LogRank.Angle.mass_drop,
    ``LogRank.Angle.inverse_range,
    ``LogRank.Angle.inherits,
    ``LogRank.Angle.decompose]),
  (``LogRank.Angle.split_axes, [
    ``LogRank.Angle.balanced,
    ``LogRank.Angle.on_range,
    ``LogRank.Angle.decompose,
    ``LogRank.Angle.inverse_range,
    ``LogRank.Angle.root_exists]),
  (``LogRank.Angle.mismatch, [
    ``LogRank.Angle.root_variance,
    ``LogRank.Angle.monotone_root,
    ``LogRank.Angle.test_cs,
    ``LogRank.Angle.variance]),
  (``LogRank.Angle.factor_gap, [
    ``LogRank.Angle.charge,
    ``LogRank.Angle.trace_gap,
    ``LogRank.Angle.mismatch,
    ``LogRank.Angle.split_axes,
    ``LogRank.Angle.wedge,
    ``LogRank.Angle.root_exists]),
  (``LogRank.Angle.coupled, [
    ``LogRank.Angle.factor_gap,
    ``LogRank.Angle.block_pos,
    ``LogRank.Angle.lift_pos,
    ``LogRank.Angle.block_short,
    ``LogRank.Angle.diagonal_cost,
    ``LogRank.Angle.middle_entry,
    ``LogRank.Angle.right_trace]),
  (``LogRank.Angle.Match.test, [
    ``LogRank.Angle.coupled,
    ``LogRank.Angle.Match.blocks,
    ``LogRank.Angle.mass_collect])]

private def checkList13 : List (Name × List Name) := [
  (``LogRank.Angle.kernel_pos, [
    ``LogRank.Angle.outer,
    ``LogRank.Angle.powers,
    ``LogRank.Angle.g_split,
    ``LogRank.Angle.exp_pos]),
  (``LogRank.Angle.fit, [
    ``LogRank.Angle.solve,
    ``LogRank.Angle.kills,
    ``LogRank.Angle.initial,
    ``LogRank.Angle.term_initial,
    ``LogRank.Angle.reanchor,
    ``LogRank.Angle.kernel_pos]),
  (``LogRank.Angle.transport, [
    ``LogRank.Angle.frames,
    ``LogRank.Angle.left_frame,
    ``LogRank.Angle.g_cross,
    ``LogRank.Angle.g_pair,
    ``LogRank.Angle.rep_pos,
    ``LogRank.Angle.Match.test,
    ``LogRank.Angle.factor_gap]),
  (``LogRank.Angle.Bridge.test, [
    ``LogRank.Angle.Match.view,
    ``LogRank.Angle.k_power,
    ``LogRank.Angle.frames,
    ``LogRank.Angle.Match.test,
    ``LogRank.Angle.copies_mul,
    ``LogRank.Angle.factor_gap]),
  (``LogRank.Angle.bridge, [
    ``LogRank.Angle.square_positive,
    ``LogRank.Angle.root_exists,
    ``LogRank.Angle.kernel_pos]),
  (``LogRank.Angle.Bridge.labels, [
    ``LogRank.Angle.read_shift,
    ``LogRank.Angle.orient_short,
    ``LogRank.Angle.ports_apply,
    ``LogRank.Angle.Bridge.test,
    ``LogRank.Angle.avg_price]),
  (``LogRank.Angle.Fit.cost_cap, [
    ``LogRank.Angle.Fit.at_anchor,
    ``LogRank.Angle.pair_target,
    ``LogRank.Angle.initial,
    ``LogRank.Angle.variance]),
  (``LogRank.Angle.Fit.compare, [
    ``LogRank.Angle.Match.compare,
    ``LogRank.Angle.frames]),
  (``LogRank.Angle.sign_transport, [
    ``LogRank.Angle.bit_chart,
    ``LogRank.Paths.signed_rank,
    ``LogRank.Charts.chart,
    ``LogRank.Angle.fit,
    ``LogRank.Angle.Fit.cost_floor,
    ``LogRank.Angle.Fit.cost_cap,
    ``LogRank.Angle.Fit.compare,
    ``LogRank.Angle.mean_bounds,
    ``LogRank.Angle.Bridge.rows,
    ``LogRank.Angle.Bridge.cols,
    ``LogRank.Angle.bridge,
    ``LogRank.Angle.mesh_delta,
    ``LogRank.Angle.some_step,
    ``LogRank.Angle.stable_step,
    ``LogRank.Angle.Bridge.labels,
    ``LogRank.Angle.factor_gap]),
  (``LogRank.Angle.Bridge.meter, [
    ``LogRank.Angle.at_form,
    ``LogRank.Angle.right_meter,
    ``LogRank.Angle.represent_bound,
    ``LogRank.Angle.skew_root,
    ``LogRank.Angle.two_entries]),
  (``LogRank.Angle.Fit.credit_spec, [
    ``LogRank.Angle.credit_iff,
    ``LogRank.Angle.off_anchor,
    ``LogRank.Angle.form_cs,
    ``LogRank.Angle.center_pos,
    ``LogRank.Angle.Fit.center]),
  (``LogRank.Angle.Bridge.sign_bound, [
    ``LogRank.Angle.Bridge.price_bound,
    ``LogRank.Angle.Bridge.meter,
    ``LogRank.Angle.credit.bound,
    ``LogRank.Angle.credit.times,
    ``LogRank.Angle.credit.product,
    ``LogRank.Angle.delta_sq]),
  (``LogRank.Angle.Bridge.compound, [
    ``LogRank.Angle.Bridge.both_sides,
    ``LogRank.Angle.Bridge.one_side,
    ``LogRank.Angle.Bridge.projected,
    ``LogRank.Angle.symmetric_prediction,
    ``LogRank.Angle.projection,
    ``LogRank.Angle.Separates.times,
    ``LogRank.Angle.Separates.product,
    ``LogRank.Angle.joint_form]),
  (``LogRank.Angle.Bridge.simultaneous, [
    ``LogRank.Angle.error_sum,
    ``LogRank.Angle.Bridge.compound]),
  (``LogRank.Angle.Bridge.oriented, [
    ``LogRank.Angle.error_sum,
    ``LogRank.Angle.Bridge.one_side]),
  (``LogRank.Angle.Bridge.compression, [
    ``LogRank.Angle.mass_project,
    ``LogRank.Angle.success_low,
    ``LogRank.OrthogonalBound.trace,
    ``LogRank.Angle.trace_mixed]),
  (``LogRank.Angle.Bridge.estimate, [
    ``LogRank.Angle.Bridge.compression,
    ``LogRank.Angle.projector_tail,
    ``LogRank.Angle.projector_lower,
    ``LogRank.Angle.projector_rank,
    ``LogRank.Angle.exp_first,
    ``LogRank.Angle.price_rank]),
  (``LogRank.Angle.fit_messages, [
    ``LogRank.Angle.Fit.credit_spec,
    ``LogRank.Angle.messages,
    ``LogRank.computes_row_count,
    ``LogRank.Angle.Bridge.simultaneous,
    ``LogRank.Angle.Bridge.oriented,
    ``LogRank.Angle.Bridge.estimate]),
  (``LogRank.Angle.common_price, [
    ``LogRank.Angle.questions_exist,
    ``LogRank.row_separator,
    ``LogRank.Angle.messages,
    ``LogRank.Angle.uniform_safe]),
  (``LogRank.Angle.credit.separates, [
    ``LogRank.Angle.credit.opposite,
    ``LogRank.Angle.credit.slice_le]),
  (``LogRank.Angle.cluster, [
    ``LogRank.Angle.Bridge.large_event,
    ``LogRank.Angle.Bridge.event_bound,
    ``LogRank.Angle.event_low,
    ``LogRank.Angle.projector_tail,
    ``LogRank.Angle.Bridge.expected_loss,
    ``LogRank.Angle.close_sum]),
  (``LogRank.Angle.local_square, [
    ``LogRank.Angle.majority,
    ``LogRank.Angle.close_error,
    ``LogRank.Angle.rectangle,
    ``LogRank.Angle.iterate,
    ``LogRank.Angle.little_loss,
    ``LogRank.Angle.slight_loss,
    ``LogRank.Angle.cluster]),
  (``LogRank.Angle.obstruction, [
    ``LogRank.Angle.protocol,
    ``LogRank.Angle.Subtest.square,
    ``LogRank.Angle.local_square,
    ``LogRank.Angle.Bridge.event_bound,
    ``LogRank.Grid.Ramsey.protocol,
    ``LogRank.Angle.Separates.times]),
  (``LogRank.Angle.separates_iff, [
    ``LogRank.Angle.Witness.separates,
    ``LogRank.Angle.cancel_opposites,
    ``LogRank.Ridge.split_orthogonal]),
  (``LogRank.Angle.words_separate, [
    ``LogRank.Angle.Germ.separates,
    ``LogRank.Angle.Germ.of_features,
    ``LogRank.Angle.features_prod,
    ``LogRank.Angle.Witness.separates]),
  (``LogRank.Angle.masked_protocol, [
    ``LogRank.Angle.words_separate,
    ``LogRank.Angle.Separates.times,
    ``LogRank.Angle.Separates.joint,
    ``LogRank.Angle.Bridge.projected,
    ``LogRank.Angle.projector_tail,
    ``LogRank.Angle.close_sum,
    ``LogRank.Angle.iterate,
    ``LogRank.Angle.local_square,
    ``LogRank.Grid.Ramsey.protocol,
    ``LogRank.Angle.protocol,
    ``LogRank.Angle.Enough.test]),
  (``LogRank.Angle.partial_vc, [
    ``LogRank.Angle.cap_cube,
    ``LogRank.Angle.cluster,
    ``LogRank.Angle.cube_average,
    ``LogRank.Angle.localMask.pull,
    ``LogRank.Angle.realize,
    ``LogRank.Corners.ball_size,
    ``LogRank.Angle.Separates.times]),
  (``LogRank.Angle.competing_words, [
    ``LogRank.Angle.partial_vc,
    ``LogRank.Angle.word_loss,
    ``LogRank.Angle.word_choice,
    ``LogRank.Angle.loss_floor,
    ``LogRank.Profile.color_vc,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.W_inf_le_W]),
  (``LogRank.Angle.mask_density, [
    ``LogRank.Angle.compatible_price,
    ``LogRank.Angle.rich_rows,
    ``LogRank.Angle.word_square,
    ``LogRank.Angle.large_class,
    ``LogRank.Angle.partial_vc,
    ``LogRank.Angle.cluster,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Angle.sparse_any, [
    ``LogRank.Angle.take_heavy,
    ``LogRank.Angle.dense_columns,
    ``LogRank.Angle.density_price,
    ``LogRank.Angle.mask_density,
    ``LogRank.Angle.compatible_price,
    ``LogRank.Angle.cluster,
    ``LogRank.Angle.partial_vc,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Angle.sparse_obstruction, [
    ``LogRank.Angle.sparse_protocol,
    ``LogRank.Angle.Sparse.square,
    ``LogRank.Angle.sparse_any,
    ``LogRank.Grid.Ramsey.protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Angle.rich_lists_protocol, [
    ``LogRank.Angle.Rich.sparse,
    ``LogRank.Angle.Cheap.cert,
    ``LogRank.Angle.sparse_protocol,
    ``LogRank.Angle.screen_price,
    ``LogRank.Angle.task_bits,
    ``LogRank.Angle.compatible_price,
    ``LogRank.Angle.words_separate,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover])]

private def checkList14 : List (Name × List Name) := [
  (``LogRank.Angle.claim_iff_masks, [
    ``LogRank.Angle.rich_lists_protocol,
    ``LogRank.Angle.tiny_mask,
    ``LogRank.Angle.rich_of_short,
    ``LogRank.Angle.sparse_protocol,
    ``LogRank.Angle.mask_density,
    ``LogRank.Angle.partial_vc,
    ``LogRank.Angle.Witness.separates,
    ``LogRank.Angle.Cheap.cert,
    ``LogRank.Angle.words_separate,
    ``LogRank.Angle.large_class,
    ``LogRank.Angle.cluster,
    ``LogRank.Grid.Ramsey.protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Angle.Frame.eval_sq, [
    ``LogRank.Angle.Frame.bill,
    ``LogRank.Angle.Frame.evaluate,
    ``LogRank.Angle.cs]),
  (``LogRank.Angle.frameOfSpace, [
    ``LogRank.Angle.basis_matrix,
    ``LogRank.Angle.projection,
    ``LogRank.Angle.root_exists]),
  (``LogRank.Angle.slow_few, [
    ``LogRank.Angle.population_rectangle,
    ``LogRank.Angle.Splits.mark,
    ``LogRank.Angle.restrict_norm,
    ``LogRank.Angle.sparse_shows,
    ``LogRank.Angle.Shows.cheap,
    ``LogRank.Angle.cheap_linear,
    ``LogRank.Angle.Frame.bill]),
  (``LogRank.Angle.lifted_dimension, [
    ``LogRank.Angle.lifted_rows,
    ``LogRank.Angle.cells_pos,
    ``LogRank.Angle.many_large,
    ``LogRank.Angle.few_slow_rows,
    ``LogRank.Angle.slow_few,
    ``LogRank.Angle.Frame.constant_start,
    ``LogRank.Angle.Frame.eval_sq,
    ``LogRank.Angle.leverage_sum,
    ``LogRank.Angle.Frame.sum,
    ``LogRank.Angle.frameOfSpace]),
  (``LogRank.Angle.two_sided_growth, [
    ``LogRank.Angle.no_claim,
    ``LogRank.Angle.expands_of_failure,
    ``LogRank.Angle.lifted_dimension,
    ``LogRank.Angle.product_one,
    ``LogRank.Angle.products_mono,
    ``LogRank.Angle.product_splits,
    ``LogRank.Angle.product_true]),
  (``LogRank.Angle.product_lists_protocol, [
    ``LogRank.Angle.expands_of_failure,
    ``LogRank.Angle.rich_lists_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Angle.nuclear_charge, [
    ``LogRank.Angle.polar_test_exists,
    ``LogRank.Angle.mass_drop,
    ``LogRank.Angle.trace_cauchy]),
  (``LogRank.Angle.nuclear_add, [
    ``LogRank.Angle.PolarTest.bound,
    ``LogRank.Angle.nuclear_factors,
    ``LogRank.Angle.factor_roots,
    ``LogRank.Angle.thin_factors,
    ``LogRank.Angle.left_on_range]),
  (``LogRank.Angle.charge_outside, [
    ``LogRank.Angle.nuclear_factors,
    ``LogRank.Angle.row_bill,
    ``LogRank.Angle.column_bill,
    ``LogRank.Angle.unitRows_bound,
    ``LogRank.Angle.compliant_payment,
    ``LogRank.Angle.compliant_cheap,
    ``LogRank.Angle.cheap_linear]),
  (``LogRank.Angle.nuclear_keep, [
    ``LogRank.Angle.nuclear_gram,
    ``LogRank.Angle.plainBlocks_gram,
    ``LogRank.Angle.nuclear_twist,
    ``LogRank.Angle.PolarTest.twist,
    ``LogRank.Angle.preflip_mass,
    ``LogRank.Angle.twist_mass,
    ``LogRank.Angle.twist_pairing,
    ``LogRank.Angle.nuclear_add,
    ``LogRank.Angle.nuclear_smul]),
  (``LogRank.Angle.twist_obstruction, [
    ``LogRank.Angle.keep_rank,
    ``LogRank.Angle.dot_keep,
    ``LogRank.Angle.charge_outside,
    ``LogRank.Angle.nuclear_keep,
    ``LogRank.Angle.twist_tally,
    ``LogRank.Angle.keep_compliant]),
  (``LogRank.Angle.subspace_progress, [
    ``LogRank.Angle.narrow_progress,
    ``LogRank.Angle.Frame.thin_right,
    ``LogRank.Angle.mass_le_nuclear,
    ``LogRank.Angle.twist_obstruction,
    ``LogRank.Angle.discarded_sq,
    ``LogRank.Angle.nuclear_twist]),
  (``LogRank.Angle.nuclear_progress, [
    ``LogRank.Angle.twist_obstruction,
    ``LogRank.Angle.Diffuse.lost,
    ``LogRank.Angle.discarded_max]),
  (``LogRank.Angle.channel_protocol, [
    ``LogRank.Angle.mixes_of_failure,
    ``LogRank.Angle.nuclear_progress,
    ``LogRank.Angle.rich_lists_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Angle.no_mix_of_short, [
    ``LogRank.Angle.panel_fixed,
    ``LogRank.Angle.panel_diffuse,
    ``LogRank.Angle.nuclear_psd,
    ``LogRank.Angle.nuclear_gram,
    ``LogRank.Angle.nuclear_charge,
    ``LogRank.large_block_of_two_covers]),
  (``LogRank.Angle.claim_iff_no_expansion, [
    ``LogRank.Angle.no_expansion_of_claim,
    ``LogRank.Angle.no_mix_of_short,
    ``LogRank.Angle.claim_of_no_expansion,
    ``LogRank.Angle.mixes_of_failure,
    ``LogRank.Angle.no_claim,
    ``LogRank.Angle.nuclear_progress,
    ``LogRank.Angle.twist_obstruction,
    ``LogRank.Angle.thin_factors,
    ``LogRank.Angle.charge_outside,
    ``LogRank.Angle.nuclear_twist,
    ``LogRank.Angle.sparse_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Compression.Shrink.output, [
    ``LogRank.Compression.Shrink.minimal,
    ``LogRank.Compression.Shrink.basic]),
  (``LogRank.Compression.Shrink.approx, [
    ``LogRank.Compression.Shrink.basic,
    ``LogRank.Compression.Shrink.positive]),
  (``LogRank.Compression.Shrink.pair_charge, [
    ``LogRank.Compression.Shrink.product,
    ``LogRank.Compression.test_plane,
    ``LogRank.Compression.Shrink.left_mass]),
  (``LogRank.Compression.Sketch.double, [
    ``LogRank.Compression.Shrink.compare,
    ``LogRank.Compression.Shrink.pair_charge,
    ``LogRank.Compression.square_dist,
    ``LogRank.Compression.Shrink.approx,
    ``LogRank.Compression.pair_loss,
    ``LogRank.Compression.sketch_cost,
    ``LogRank.Compression.shrink_exists]),
  (``LogRank.Compression.Sketch.lower, [
    ``LogRank.Compression.en_tri,
    ``LogRank.Compression.times_en]),
  (``LogRank.Compression.cross_recovery, [
    ``LogRank.Compression.travel_error,
    ``LogRank.Compression.travel_back,
    ``LogRank.Compression.crossed,
    ``LogRank.Compression.apply_pair,
    ``LogRank.Compression.travel]),
  (``LogRank.Compression.Sketch.rename, [
    ``LogRank.Compression.mass_relabel,
    ``LogRank.Compression.en_comp]),
  (``LogRank.Compression.Sketch.next, [
    ``LogRank.Compression.Sketch.rename,
    ``LogRank.Compression.Sketch.double,
    ``LogRank.Compression.pair_unit,
    ``LogRank.Compression.en_mono,
    ``LogRank.Compression.join_powers]),
  (``LogRank.Compression.missing_scale, [
    ``LogRank.Compression.descent,
    ``LogRank.Compression.Sketch.next,
    ``LogRank.Compression.Sketch.lower,
    ``LogRank.Compression.quota_final,
    ``LogRank.Compression.tolerance_final,
    ``LogRank.Compression.quota_change,
    ``LogRank.Compression.tolerance_step]),
  (``LogRank.Moment.prepare_cross, [
    ``LogRank.Moment.sample_regular,
    ``LogRank.Moment.best_exists,
    ``LogRank.Moment.sqrt_bill,
    ``LogRank.Moment.frame_for]),
  (``LogRank.Moment.Prepared.cross, [
    ``LogRank.Moment.Regular.cross,
    ``LogRank.Moment.Regular.cross_tail,
    ``LogRank.Moment.ProbeFrame.measured,
    ``LogRank.Moment.top_direction,
    ``LogRank.Moment.Principal.gain]),
  (``LogRank.Moment.Regular.pair_exp, [
    ``LogRank.Moment.Regular.pair_tail]),
  (``LogRank.Match.amplifier_complete, [
    ``LogRank.Match.detector_complete,
    ``LogRank.Match.sym_residual_le,
    ``LogRank.Match.mass_witness_le,
    ``LogRank.Match.remainder_mass_le,
    ``LogRank.Match.sym_full]),
  (``LogRank.Match.amplifier_sound, [
    ``LogRank.Match.detector_pure_le]),
  (``LogRank.Compression.crossed_contraction, [
    ``LogRank.Compression.good_half,
    ``LogRank.Moment.Prepared.cross,
    ``LogRank.Moment.prepare_cross,
    ``LogRank.Compression.no_witness,
    ``LogRank.Compression.missing_scale,
    ``LogRank.Compression.detector_stage,
    ``LogRank.Compression.cross_recovery,
    ``LogRank.Compression.match_error,
    ``LogRank.Compression.match_budget,
    ``LogRank.Compression.cross_factor,
    ``LogRank.Compression.crossing_threshold,
    ``LogRank.Compression.rare_crossing,
    ``LogRank.Compression.powers_range,
    ``LogRank.Match.amplifier_complete,
    ``LogRank.Match.amplifier_sound,
    ``LogRank.Compression.Sketch.double,
    ``LogRank.Compression.shrink_exists])]

private def checkList15 : List (Name × List Name) := [
  (``LogRank.Jet.eval_cut, [
    ``LogRank.Jet.cut_eval]),
  (``LogRank.Jet.mix_bound, [
    ``LogRank.Jet.cut_transpose_bound]),
  (``LogRank.Jet.concat_bound, [
    ``LogRank.Jet.merge_bound]),
  (``LogRank.Jet.append_probe_loss, [
    ``LogRank.Jet.bill_loss,
    ``LogRank.Jet.J_loss]),
  (``LogRank.Square.refit_double, [
    ``LogRank.Square.refit_exists,
    ``LogRank.Square.refit_size,
    ``LogRank.Square.inversion_actual,
    ``LogRank.Square.inversion_moments,
    ``LogRank.Square.windowConstant_bound,
    ``LogRank.Square.refit_eval,
    ``LogRank.Square.en_pairing_bound]),
  (``LogRank.Square.refit_short, [
    ``LogRank.Square.refit_double,
    ``LogRank.Square.ShortColumns.monitored]),
  (``LogRank.Jet.advance, [
    ``LogRank.Compression.crossed_contraction,
    ``LogRank.Jet.adv_base_probe,
    ``LogRank.Jet.append_probe,
    ``LogRank.Jet.adv_fit,
    ``LogRank.Jet.adv_sample_mass,
    ``LogRank.Jet.adv_retain,
    ``LogRank.Jet.adv_block_short]),
  (``LogRank.Square.advance_price, [
    ``LogRank.Square.measure_transition_price,
    ``LogRank.Square.measure_advance,
    ``LogRank.Square.restrict_probe]),
  (``LogRank.Square.advance_scaled, [
    ``LogRank.Square.advance_price,
    ``LogRank.Square.measure_old]),
  (``LogRank.Rounds.below_powers, [
    ``LogRank.Rounds.cap_exists,
    ``LogRank.Computes.cost_le,
    ``LogRank.matrix_eq]),
  (``LogRank.Rounds.height_to_cap, [
    ``LogRank.Rounds.width_to_cap,
    ``LogRank.Rounds.budget_log,
    ``LogRank.Rounds.log_base_floor]),
  (``LogRank.Rounds.Radius.next, [
    ``LogRank.Rounds.boost_power,
    ``LogRank.Rounds.radius_power]),
  (``LogRank.Rounds.lower_energy, [
    ``LogRank.Rounds.price_real,
    ``LogRank.Rounds.p_pos]),
  (``LogRank.Rounds.Counts.fraction, [
    ``LogRank.Rounds.Counts.cover,
    ``LogRank.Rounds.to_cell_count]),
  (``LogRank.Rounds.eventually_ready, [
    ``LogRank.Rounds.eventually_wide]),
  (``LogRank.Rounds.start_price, [
    ``LogRank.Rounds.initial_size]),
  (``LogRank.Rounds.wide.room, [
    ``LogRank.Rounds.wide.new_dims,
    ``LogRank.Rounds.room_numeric,
    ``LogRank.Rounds.stage_volume,
    ``LogRank.Rounds.wide.keys_card]),
  (``LogRank.Rounds.passes, [
    ``LogRank.Rounds.next_lists,
    ``LogRank.Rounds.tested_succ,
    ``LogRank.Square.advance_price,
    ``LogRank.Square.nextResidual_zero,
    ``LogRank.Square.nextResidual_mass,
    ``LogRank.Jet.widen_bound,
    ``LogRank.Jet.advance]),
  (``LogRank.Rounds.lift_test, [
    ``LogRank.Square.monitored_of_scalar,
    ``LogRank.Rounds.metric_charge]),
  (``LogRank.Rounds.normalize, [
    ``LogRank.Rounds.two_values,
    ``LogRank.Rounds.prolong_en,
    ``LogRank.Rounds.prolong_eval]),
  (``LogRank.Rounds.reduce_cost, [
    ``LogRank.Rounds.normalize,
    ``LogRank.Rounds.lift_test,
    ``LogRank.Rounds.run_tests,
    ``LogRank.Rounds.refit_lift,
    ``LogRank.Rounds.Radius.next,
    ``LogRank.Square.quadratic_vanishes,
    ``LogRank.Square.normalize_quadratic,
    ``LogRank.Square.refit_double,
    ``LogRank.Rounds.lower_energy,
    ``LogRank.Rounds.unscale_energy]),
  (``LogRank.Rounds.finish_charts, [
    ``LogRank.Rounds.iterate,
    ``LogRank.Rounds.reduce_cost,
    ``LogRank.Rounds.first_chart,
    ``LogRank.Rounds.first_rep,
    ``LogRank.Rounds.first_radius,
    ``LogRank.Angle.bit_chart,
    ``LogRank.Paths.signed_rank]),
  (``LogRank.Rounds.exact_feature, [
    ``LogRank.Rounds.code_feature,
    ``LogRank.Rounds.dot_place,
    ``LogRank.Rounds.recover_weight]),
  (``LogRank.Rounds.subpolynomial, [
    ``LogRank.Rounds.below_powers,
    ``LogRank.Rounds.all_caps,
    ``LogRank.Rounds.uniform_protocol,
    ``LogRank.Rounds.uniform_rich,
    ``LogRank.Rounds.eventually_room,
    ``LogRank.Rounds.finish_charts,
    ``LogRank.Rounds.rich,
    ``LogRank.Rounds.Counts.fraction,
    ``LogRank.Rounds.population_lower,
    ``LogRank.Rounds.Represents.cheap,
    ``LogRank.Rounds.exact_feature,
    ``LogRank.Rounds.pay_cost,
    ``LogRank.Rounds.mask_value,
    ``LogRank.Rounds.reduce_cost,
    ``LogRank.Jet.advance,
    ``LogRank.Square.advance_price,
    ``LogRank.Compression.crossed_contraction,
    ``LogRank.Square.refit_double,
    ``LogRank.rank_pullInputs,
    ``LogRank.Angle.rich_lists_protocol,
    ``LogRank.Angle.sparse_protocol,
    ``LogRank.Grid.Ramsey.protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Jet.advance_rank, [
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.Jet.listRank_sample,
    ``LogRank.Jet.adv_probe,
    ``LogRank.Jet.adv_fit]),
  (``LogRank.Jet.crossed_contraction_rank, [
    ``LogRank.Jet.rank_preimage,
    ``LogRank.Jet.rank_regular,
    ``LogRank.Jet.rank_good_half,
    ``LogRank.Jet.rank_project,
    ``LogRank.Jet.no_witness_rank,
    ``LogRank.Jet.missing_of_sketch,
    ``LogRank.Jet.witness_sketch,
    ``LogRank.Compression.detector_stage,
    ``LogRank.Moment.Prepared.cross,
    ``LogRank.Moment.sample_regular]),
  (``LogRank.Rounds.alphabet_room, [
    ``LogRank.Rounds.bound_alphabet,
    ``LogRank.Rounds.rounds_jump,
    ``LogRank.Rounds.letter_jump,
    ``LogRank.Rounds.power_price]),
  (``LogRank.Rounds.rank_charge, [
    ``LogRank.Rounds.quadratic_width,
    ``LogRank.Rounds.log_polynomial,
    ``LogRank.Rounds.length_price]),
  (``LogRank.Rounds.controls, [
    ``LogRank.Rounds.fee_limit,
    ``LogRank.Rounds.size_limit,
    ``LogRank.Rounds.accum_price,
    ``LogRank.Rounds.cutFee_exact]),
  (``LogRank.Rounds.passes_rank, [
    ``LogRank.Rounds.rank_lists,
    ``LogRank.Jet.advance_rank,
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.Jet.listRank_residual,
    ``LogRank.Jet.rankRoom_quadratic,
    ``LogRank.Rounds.rank_charge]),
  (``LogRank.Rounds.rank_normalize, [
    ``LogRank.Jet.trim_refit,
    ``LogRank.Jet.trim_fit,
    ``LogRank.Jet.listRank_measure,
    ``LogRank.Rounds.normalize_fit]),
  (``LogRank.Rounds.explicit_protocol, [
    ``LogRank.Rounds.explicit_rich,
    ``LogRank.Rounds.first_chart,
    ``LogRank.Rounds.many_rounds,
    ``LogRank.Rounds.reduce_sign,
    ``LogRank.Rounds.controls,
    ``LogRank.Rounds.passes_rank,
    ``LogRank.Rounds.rank_normalize,
    ``LogRank.Rounds.close_round,
    ``LogRank.Rounds.alphabet_room,
    ``LogRank.Rounds.factorial_room,
    ``LogRank.Rounds.test_rank,
    ``LogRank.Jet.listRank_single_square,
    ``LogRank.Rounds.rich,
    ``LogRank.Angle.rich_lists_protocol])]

private def checkList16 : List (Name × List Name) := [
  (``LogRank.Rounds.rate, [
    ``LogRank.Rounds.power_inequality,
    ``LogRank.Rounds.near_root,
    ``LogRank.Rounds.threshold_size,
    ``LogRank.Rounds.explicit_protocol,
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.Jet.rank_preimage,
    ``LogRank.Jet.no_witness_rank,
    ``LogRank.Square.refit_double,
    ``LogRank.Square.advance_price,
    ``LogRank.Rounds.Represents.cheap,
    ``LogRank.Angle.sparse_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.ParityGrid.mean_collision, [
    ``LogRank.ParityGrid.productMean_bound,
    ``LogRank.ParityGrid.productMean_pinned,
    ``LogRank.ParityGrid.swapFresh_twice,
    ``LogRank.FourTree.influence,
    ``LogRank.FourTree.contraction]),
  (``LogRank.ParityGrid.hits_moment, [
    ``LogRank.ParityGrid.hits_prefix,
    ``LogRank.ParityGrid.hits_step,
    ``LogRank.ParityGrid.hits_cons,
    ``LogRank.FourTree.spent_moment]),
  (``LogRank.ParityGrid.protocol_price, [
    ``LogRank.ParityGrid.computed_price,
    ``LogRank.ParityGrid.block_le,
    ``LogRank.ParityGrid.cut_power_le,
    ``LogRank.ParityGrid.cut_power_eq,
    ``LogRank.large_block_of_two_covers,
    ``LogRank.Computes.covers,
    ``LogRank.computes_min]),
  (``LogRank.ParityGrid.address_rank, [
    ``LogRank.FourTree.network_rank,
    ``LogRank.rank_pullInputs,
    ``LogRank.FourTree.liftGate_rank]),
  (``LogRank.ParityGrid.defeats, [
    ``LogRank.ParityGrid.win_at,
    ``LogRank.ParityGrid.side_dominates,
    ``LogRank.FourTree.beats_polynomial,
    ``LogRank.ParityGrid.price_upper,
    ``LogRank.ParityGrid.cost_lower,
    ``LogRank.ParityGrid.rank_address_floor,
    ``LogRank.ParityGrid.panel_ranks,
    ``LogRank.ParityGrid.address_rank,
    ``LogRank.ParityGrid.mean_collision,
    ``LogRank.ParityGrid.hits_moment,
    ``LogRank.ParityGrid.protocol_price]),
  (``LogRank.ParityGrid.matched_scales, [
    ``LogRank.ParityGrid.critical_upper,
    ``LogRank.ParityGrid.critical_depth,
    ``LogRank.ParityGrid.critical_debit,
    ``LogRank.ParityGrid.debit_le,
    ``LogRank.ParityGrid.debit_ge,
    ``LogRank.ParityGrid.price_upper,
    ``LogRank.ParityGrid.protocol_price,
    ``LogRank.ParityGrid.critical_size,
    ``LogRank.ParityGrid.tensor_floor,
    ``LogRank.ParityGrid.address_rank,
    ``LogRank.ParityGrid.query_gate,
    ``LogRank.ParityGrid.tree_protocol,
    ``LogRank.Queries.compose,
    ``LogRank.FourTree.influence,
    ``LogRank.FourTree.spent_moment]),
  (``LogRank.ParityGrid.claim_with_floor, [
    ``LogRank.ParityGrid.necessary_exponent,
    ``LogRank.ParityGrid.arbitrarily_large,
    ``LogRank.ParityGrid.beyond,
    ``LogRank.ParityGrid.height_growth,
    ``LogRank.ParityGrid.small_growth,
    ``LogRank.ParityGrid.debit_ge,
    ``LogRank.ParityGrid.cost_lower,
    ``LogRank.ParityGrid.address_rank,
    ``LogRank.ParityGrid.panel_bound,
    ``LogRank.ParityGrid.protocol_price]),
  (``LogRank.BlockLift.independence, [
    ``LogRank.BlockLift.score_sum,
    ``LogRank.BlockLift.parseval,
    ``LogRank.BlockLift.orthogonal,
    ``LogRank.BlockLift.atom_sum]),
  (``LogRank.BlockLift.spectral_lower, [
    ``LogRank.BlockLift.total_large,
    ``LogRank.BlockLift.total_lower,
    ``LogRank.BlockLift.weight_small,
    ``LogRank.BlockLift.budget_total,
    ``LogRank.BlockLift.retained_lower,
    ``LogRank.BlockLift.allowed.compare]),
  (``LogRank.BlockLift.tapes, [
    ``LogRank.BlockLift.common_tape,
    ``LogRank.BlockLift.board_moment,
    ``LogRank.BlockLift.tape_moment,
    ``LogRank.BlockLift.tape_miss,
    ``LogRank.BlockLift.tapeDelay_hit]),
  (``LogRank.BlockLift.depth_lower, [
    ``LogRank.BlockLift.cover_card,
    ``LogRank.BlockLift.independent_card,
    ``LogRank.BlockLift.independence,
    ``LogRank.BlockLift.freq_support,
    ``LogRank.BlockLift.kernel_support,
    ``LogRank.BlockLift.active_kernel,
    ``LogRank.BlockLift.quiet_kernel,
    ``LogRank.BlockLift.spectral_lower,
    ``LogRank.BlockLift.spectral_top,
    ``LogRank.Computes.covers,
    ``LogRank.computes_min]),
  (``LogRank.BlockLift.width_upper, [
    ``LogRank.BlockLift.message_width,
    ``LogRank.BlockLift.accepts_unique,
    ``LogRank.BlockLift.first_hit,
    ``LogRank.BlockLift.window_card,
    ``LogRank.BlockLift.same_read]),
  (``LogRank.BlockLift.cover_debit, [
    ``LogRank.BlockLift.product_price,
    ``LogRank.BlockLift.product_sides,
    ``LogRank.BlockLift.uniform_rectangle,
    ``LogRank.ParityGrid.block_le,
    ``LogRank.ParityGrid.moment_pos]),
  (``LogRank.BlockLift.family_exists, [
    ``LogRank.BlockLift.board_bounds,
    ``LogRank.BlockLift.tapes,
    ``LogRank.BlockLift.rich_relation,
    ``LogRank.BlockLift.rank_floor,
    ``LogRank.BlockLift.planted,
    ``LogRank.BlockLift.rank_ceiling,
    ``LogRank.BlockLift.thin_ones,
    ``LogRank.BlockLift.width_upper,
    ``LogRank.BlockLift.depth_lower,
    ``LogRank.BlockLift.depth_ceiling,
    ``LogRank.BlockLift.weighted_area,
    ``LogRank.BlockLift.cover_debit,
    ``LogRank.width_rank]),
  (``LogRank.BlockLift.claim_with_two, [
    ``LogRank.BlockLift.necessary_two,
    ``LogRank.BlockLift.beyond_square_price,
    ``LogRank.BlockLift.choose_scale,
    ``LogRank.BlockLift.Family.log_shape,
    ``LogRank.BlockLift.family_exists,
    ``LogRank.BlockLift.freq_support,
    ``LogRank.BlockLift.spectral_lower,
    ``LogRank.BlockLift.independence,
    ``LogRank.BlockLift.width_upper,
    ``LogRank.BlockLift.tapes]),
  (``LogRank.BlockLift.first_budget, [
    ``LogRank.BlockLift.concurrent_gap,
    ``LogRank.BlockLift.Family.menu_gap,
    ``LogRank.BlockLift.family_exists,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.BlockLift.Family.robust_gap, [
    ``LogRank.MenuObservation.gap,
    ``LogRank.MenuObservation.encode,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.BlockLift.expensive_both, [
    ``LogRank.BlockLift.twist_independent,
    ``LogRank.BlockLift.independent_card,
    ``LogRank.BlockLift.twist_on_diag]),
  (``LogRank.BlockLift.cheap_twist, [
    ``LogRank.BlockLift.Large.light,
    ``LogRank.BlockLift.twist_large_of_large,
    ``LogRank.BlockLift.board_bounds,
    ``LogRank.BlockLift.Large.price]),
  (``LogRank.BlockLift.patch_size, [
    ``LogRank.BlockLift.patch_cover_size,
    ``LogRank.BlockLift.independent_card,
    ``LogRank.BlockLift.thin_ones,
    ``LogRank.Panels.one_cover,
    ``LogRank.Computes.covers]),
  (``LogRank.BlockLift.noisy_visible, [
    ``LogRank.BlockLift.diagonal_rank,
    ``LogRank.BlockLift.visible,
    ``LogRank.bit_block_rank]),
  (``LogRank.BlockLift.many_panels, [
    ``LogRank.BlockLift.panel_cost,
    ``LogRank.BlockLift.paid_slice,
    ``LogRank.BlockLift.patch_size,
    ``LogRank.BlockLift.patch_rank,
    ``LogRank.BlockLift.change_rank,
    ``LogRank.BlockLift.noisy_visible,
    ``LogRank.BlockLift.room]),
  (``LogRank.BlockLift.switch_exists, [
    ``LogRank.BlockLift.switch_profile,
    ``LogRank.BlockLift.twist_depth,
    ``LogRank.BlockLift.twist_rank,
    ``LogRank.BlockLift.cheap_twist,
    ``LogRank.BlockLift.large_twist,
    ``LogRank.BlockLift.expensive_both,
    ``LogRank.BlockLift.tapes]),
  (``LogRank.BlockLift.switch_deleted, [
    ``LogRank.BlockLift.expensive_density,
    ``LogRank.BlockLift.expensive_deleted,
    ``LogRank.BlockLift.twist_independent,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.BlockLift.stable_family, [
    ``LogRank.BlockLift.resists,
    ``LogRank.BlockLift.noisy_rank,
    ``LogRank.BlockLift.noisy_depth,
    ``LogRank.BlockLift.many_panels,
    ``LogRank.BlockLift.light_mark,
    ``LogRank.BlockLift.large_mark,
    ``LogRank.BlockLift.tapes]),
  (``LogRank.BlockLift.unbounded_resistance, [
    ``LogRank.BlockLift.stable_family,
    ``LogRank.BlockLift.stable_to_table,
    ``LogRank.BlockLift.hard_of_resists,
    ``LogRank.BlockLift.Resistant.depth_range,
    ``LogRank.BlockLift.Resistant.gap,
    ``LogRank.BlockLift.normalized_panels,
    ``LogRank.BlockLift.noisy_rank,
    ``LogRank.BlockLift.noisy_depth,
    ``LogRank.BlockLift.panel_cost,
    ``LogRank.BlockLift.patch_size,
    ``LogRank.BlockLift.independence,
    ``LogRank.BlockLift.spectral_lower,
    ``LogRank.BlockLift.tapes,
    ``LogRank.BlockLift.Large.price,
    ``LogRank.Panels.one_cover,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Rounds.deep_power, [
    ``LogRank.Rounds.long_power,
    ``LogRank.Rounds.deep_protocol,
    ``LogRank.Rounds.deep_rich,
    ``LogRank.Rounds.deep_many,
    ``LogRank.Rounds.deep_round,
    ``LogRank.Rounds.scaled_passes,
    ``LogRank.Rounds.safe_succ,
    ``LogRank.Jet.damp_advance_rank,
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.Rounds.deep_monitor_all,
    ``LogRank.Square.refit_deep,
    ``LogRank.Square.deep_inversion,
    ``LogRank.Rounds.long_size_bound,
    ``LogRank.Rounds.rich_long,
    ``LogRank.Angle.rich_lists_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Rounds.deep_uniform, [
    ``LogRank.Rounds.long_real,
    ``LogRank.Rounds.long_index,
    ``LogRank.Rounds.long_root_log,
    ``LogRank.Rounds.deep_protocol,
    ``LogRank.Rounds.deep_rich,
    ``LogRank.Rounds.deep_many,
    ``LogRank.Rounds.deep_round,
    ``LogRank.Rounds.scaled_passes,
    ``LogRank.Rounds.safe_succ,
    ``LogRank.Jet.damp_advance_rank,
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.Rounds.deep_monitor_all,
    ``LogRank.Square.refit_deep,
    ``LogRank.Square.deep_inversion,
    ``LogRank.Rounds.long_size_bound,
    ``LogRank.Rounds.rich_long,
    ``LogRank.Angle.rich_lists_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Grade.power_bound, [
    ``LogRank.Grade.coupled_power,
    ``LogRank.Grade.protocol,
    ``LogRank.Grade.rich,
    ``LogRank.Grade.rich_active,
    ``LogRank.Grade.active_eval,
    ``LogRank.Grade.iterate,
    ``LogRank.Grade.advance_fit,
    ``LogRank.Grade.normalize,
    ``LogRank.Grade.refit,
    ``LogRank.Grade.recover,
    ``LogRank.Grade.broad_close,
    ``LogRank.Grade.broad_snapshot,
    ``LogRank.Grade.watched_measure,
    ``LogRank.Square.Fast.inverse,
    ``LogRank.Square.Fast.lift_identity,
    ``LogRank.Square.Fast.wick_eval,
    ``LogRank.Grade.passes,
    ``LogRank.Grade.advance,
    ``LogRank.Grade.width_grow,
    ``LogRank.Grade.clean_next,
    ``LogRank.Grade.charge_broad,
    ``LogRank.Grade.transfer_measure,
    ``LogRank.Jet.skew_cut_contractive,
    ``LogRank.Jet.crossed_contraction_supported,
    ``LogRank.Jet.cut_rank_right,
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.Jet.no_witness_rank,
    ``LogRank.Angle.rich_lists_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Grade.uniform, [
    ``LogRank.Grade.coupled_real,
    ``LogRank.Grade.coupled_root_log,
    ``LogRank.Grade.protocol,
    ``LogRank.Grade.rich,
    ``LogRank.Grade.rich_active,
    ``LogRank.Grade.active_eval,
    ``LogRank.Grade.iterate,
    ``LogRank.Grade.advance_fit,
    ``LogRank.Grade.normalize,
    ``LogRank.Grade.refit,
    ``LogRank.Grade.recover,
    ``LogRank.Grade.broad_close,
    ``LogRank.Grade.broad_snapshot,
    ``LogRank.Grade.watched_measure,
    ``LogRank.Square.Fast.inverse,
    ``LogRank.Square.Fast.lift_identity,
    ``LogRank.Square.Fast.wick_eval,
    ``LogRank.Grade.passes,
    ``LogRank.Grade.advance,
    ``LogRank.Grade.width_grow,
    ``LogRank.Grade.clean_next,
    ``LogRank.Grade.charge_broad,
    ``LogRank.Grade.transfer_measure,
    ``LogRank.Jet.skew_cut_contractive,
    ``LogRank.Jet.crossed_contraction_supported,
    ``LogRank.Jet.cut_rank_right,
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.Jet.no_witness_rank,
    ``LogRank.Angle.rich_lists_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.NilTest.blind_projection, [
    ``LogRank.NilTest.panel,
    ``LogRank.NilTest.generate,
    ``LogRank.NilTest.root,
    ``LogRank.NilTest.join_vanishes,
    ``LogRank.NilTest.moment_span,
    ``LogRank.NilTest.dot_zero,
    ``LogRank.NilTest.bounded_mixChain,
    ``LogRank.NilTest.detector_dot])]

private def checkList17 : List (Name × List Name) := [
  (``LogRank.NilTest.late_boolean, [
    ``LogRank.NilTest.failure_at,
    ``LogRank.NilTest.Failure.sign,
    ``LogRank.NilTest.Failure.vanish,
    ``LogRank.NilTest.Failure.late,
    ``LogRank.NilTest.scales,
    ``LogRank.NilTest.generate_path,
    ``LogRank.NilTest.root,
    ``LogRank.NilTest.cube_lower,
    ``LogRank.NilTest.tube,
    ``LogRank.NilTest.bounded_mixChain,
    ``LogRank.NilTest.dot_zero,
    ``LogRank.Square.refit_deep_fast,
    ``LogRank.Square.Fast.inverse]),
  (``LogRank.NilTest.linear_obstruction, [
    ``LogRank.NilTest.linear_failure,
    ``LogRank.NilTest.Miss.band,
    ``LogRank.NilTest.packed_exists,
    ``LogRank.NilTest.compress_path,
    ``LogRank.NilTest.Blocks.distinct_realized,
    ``LogRank.NilTest.Blocks.distinct_step,
    ``LogRank.NilTest.generate_path,
    ``LogRank.NilTest.transport_sum,
    ``LogRank.NilTest.lift_tube,
    ``LogRank.NilTest.Packed.pick,
    ``LogRank.NilTest.linear_scales,
    ``LogRank.NilTest.lift_cube_lower,
    ``LogRank.Grade.recover,
    ``LogRank.Square.Fast.inverse]),
  (``LogRank.NilTest.linear_inverse_obstruction, [
    ``LogRank.NilTest.Packed.inverse_gap,
    ``LogRank.NilTest.Packed.pick,
    ``LogRank.NilTest.lift_moment,
    ``LogRank.NilTest.LiftMoment.sample_cost,
    ``LogRank.NilTest.LiftMoment.alt_bound,
    ``LogRank.NilTest.inverse_scales,
    ``LogRank.NilTest.late_read,
    ``LogRank.Square.Fast.inverse,
    ``LogRank.NilTest.Blocks.distinct_step,
    ``LogRank.NilTest.generate_path,
    ``LogRank.NilTest.lower_eval]),
  (``LogRank.NilTest.CoversFits.card, [
    ``LogRank.NilTest.linear_obstruction,
    ``LogRank.NilTest.CoversFits.band,
    ``LogRank.NilTest.hits_many]),
  (``LogRank.NilTest.CoversInverse.card, [
    ``LogRank.NilTest.linear_inverse_obstruction,
    ``LogRank.NilTest.CoversInverse.band,
    ``LogRank.NilTest.hits_many]),
  (``LogRank.NilTest.covers_range, [
    ``LogRank.Grade.recover]),
  (``LogRank.NilTest.covers_inverse_range, [
    ``LogRank.Square.Fast.inverse]),
  (``LogRank.NilTest.minimum_iff, [
    ``LogRank.NilTest.CoversMin.fits,
    ``LogRank.NilTest.CoversFits.minimal,
    ``LogRank.NilTest.CoversMin.strict,
    ``LogRank.NilTest.fit_price_closed,
    ``LogRank.NilTest.Observed.strict,
    ``LogRank.NilTest.markers,
    ``LogRank.NilTest.tag_poly,
    ``LogRank.NilTest.tag_detector,
    ``LogRank.NilTest.tag_interpolate,
    ``LogRank.NilTest.enough_points,
    ``LogRank.NilTest.minimize,
    ``LogRank.NilTest.marked_min,
    ``LogRank.NilTest.promote,
    ``LogRank.NilTest.clean_mem,
    ``LogRank.NilTest.square_probe,
    ``LogRank.NilTest.transport_sum,
    ``LogRank.NilTest.stable_limit,
    ``LogRank.NilTest.tag_tube,
    ``LogRank.NilTest.stable_closed,
    ``LogRank.NilTest.up_residual_le,
    ``LogRank.NilTest.mark_eval]),
  (``LogRank.NilTest.min_empty_iff, [
    ``LogRank.NilTest.minimum_iff,
    ``LogRank.NilTest.covers_empty,
    ``LogRank.NilTest.covers_empty_iff,
    ``LogRank.NilTest.CoversFits.two_mem,
    ``LogRank.NilTest.linear_obstruction]),
  (``LogRank.NilTest.CoversMin.card, [
    ``LogRank.NilTest.CoversMin.band,
    ``LogRank.NilTest.CoversMin.fits,
    ``LogRank.NilTest.tag_tube,
    ``LogRank.NilTest.linear_obstruction,
    ``LogRank.NilTest.hits_many]),
  (``LogRank.NilTest.CoversMin.two_mem, [
    ``LogRank.NilTest.CoversFits.two_mem,
    ``LogRank.NilTest.CoversMin.fits]),
  (``LogRank.NilTest.min_range, [
    ``LogRank.Grade.recover,
    ``LogRank.NilTest.CoversFits.minimal]),
  (``LogRank.PairTest.from_two, [
    ``LogRank.PairTest.triple,
    ``LogRank.PairTest.price_step,
    ``LogRank.PairTest.scale_root,
    ``LogRank.PairTest.moment_slice,
    ``LogRank.PairTest.expand_two,
    ``LogRank.PairTest.interior_energy,
    ``LogRank.PairTest.one_probe,
    ``LogRank.PairTest.close_ball,
    ``LogRank.PairTest.both_bound,
    ``LogRank.NilTest.square_probe]),
  (``LogRank.PairTest.minimum_to_eleven, [
    ``LogRank.PairTest.from_two,
    ``LogRank.NilTest.minimum_iff,
    ``LogRank.NilTest.linear_obstruction]),
  (``LogRank.PairTest.one_order_iff, [
    ``LogRank.PairTest.forced_third_or_fourth,
    ``LogRank.PairTest.two_through_eleven,
    ``LogRank.PairTest.from_two,
    ``LogRank.NilTest.minimum_iff,
    ``LogRank.NilTest.linear_obstruction,
    ``LogRank.NilTest.covers_empty]),
  (``LogRank.PairTest.only_two_iff, [
    ``LogRank.PairTest.triple,
    ``LogRank.NilTest.CoversFits.band,
    ``LogRank.NilTest.linear_obstruction]),
  (``LogRank.Horizon.uniform, [
    ``LogRank.Grade.rich_active,
    ``LogRank.Grade.active_eval,
    ``LogRank.Grade.normalize,
    ``LogRank.Grade.broad_close,
    ``LogRank.Grade.broad_snapshot,
    ``LogRank.Square.Fast.lift_identity,
    ``LogRank.Square.Fast.wick_eval,
    ``LogRank.Grade.advance,
    ``LogRank.Grade.width_grow,
    ``LogRank.Grade.clean_next,
    ``LogRank.Grade.charge_broad,
    ``LogRank.Grade.transfer_measure,
    ``LogRank.Jet.skew_cut_contractive,
    ``LogRank.Jet.crossed_contraction_supported,
    ``LogRank.Jet.cut_rank_right,
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.Jet.no_witness_rank,
    ``LogRank.Angle.rich_lists_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.Horizon.protocol,
    ``LogRank.Horizon.rich,
    ``LogRank.Horizon.iterate,
    ``LogRank.Horizon.advance,
    ``LogRank.Horizon.renew,
    ``LogRank.Horizon.observe,
    ``LogRank.Horizon.threshold,
    ``LogRank.Horizon.run,
    ``LogRank.Horizon.initial_clean,
    ``LogRank.Horizon.measure_one,
    ``LogRank.Horizon.shortened_radius,
    ``LogRank.Horizon.screen_recover,
    ``LogRank.Horizon.needed_measure,
    ``LogRank.Horizon.alternative,
    ``LogRank.Horizon.automatic_read,
    ``LogRank.Horizon.alternative_window,
    ``LogRank.Square.Fast.invert_window]),
  (``LogRank.Horizon.power_bound, [
    ``LogRank.Horizon.protocol,
    ``LogRank.Horizon.run,
    ``LogRank.Horizon.threshold,
    ``LogRank.Horizon.automatic_read,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Horizon.minimum_cover, [
    ``LogRank.NilTest.minimum_iff,
    ``LogRank.Horizon.cover,
    ``LogRank.Square.measure_one,
    ``LogRank.Horizon.automatic_read,
    ``LogRank.Horizon.screen_recover,
    ``LogRank.Square.Fast.invert_window]),
  (``LogRank.Horizon.minimum_even, [
    ``LogRank.NilTest.minimum_iff,
    ``LogRank.Horizon.even_cover,
    ``LogRank.Horizon.even_refit,
    ``LogRank.Horizon.automatic_read,
    ``LogRank.Square.inversion_window]),
  (``LogRank.Exchange.common_gap, [
    ``LogRank.Exchange.gap,
    ``LogRank.Exchange.linear_bound,
    ``LogRank.Exchange.insertion_bound,
    ``LogRank.Exchange.mixed_bound,
    ``LogRank.Exchange.mixed_one,
    ``LogRank.Exchange.orbit_energy,
    ``LogRank.Exchange.local_bound,
    ``LogRank.Exchange.separated,
    ``LogRank.Exchange.family,
    ``LogRank.Exchange.crossed_form,
    ``LogRank.Exchange.Bounds.contract,
    ``LogRank.Exchange.Bounds.slice,
    ``LogRank.Exchange.Separated.total,
    ``LogRank.Exchange.Separated.stack,
    ``LogRank.Exchange.local_cross,
    ``LogRank.Exchange.join_product,
    ``LogRank.Exchange.slot_gram,
    ``LogRank.Exchange.site_commute,
    ``LogRank.Exchange.normalized_bound,
    ``LogRank.Exchange.turned_cost,
    ``LogRank.Exchange.link_turn,
    ``LogRank.Exchange.direct_cost,
    ``LogRank.Square.shared_cost,
    ``LogRank.Square.hankel_product,
    ``LogRank.Square.shrink_leftover,
    ``LogRank.Square.stage_probe,
    ``LogRank.Square.stage_shrink]),
  (``LogRank.Exchange.variable_gaps, [
    ``LogRank.Exchange.variable_bound,
    ``LogRank.Exchange.insertion_bound,
    ``LogRank.Exchange.mixed_bound,
    ``LogRank.Exchange.mixed_one,
    ``LogRank.Exchange.orbit_energy,
    ``LogRank.Exchange.local_bound,
    ``LogRank.Exchange.separated,
    ``LogRank.Exchange.family,
    ``LogRank.Exchange.crossed_form,
    ``LogRank.Exchange.Bounds.contract,
    ``LogRank.Exchange.Bounds.slice,
    ``LogRank.Exchange.Separated.total,
    ``LogRank.Exchange.Separated.stack,
    ``LogRank.Exchange.local_cross,
    ``LogRank.Exchange.join_product,
    ``LogRank.Exchange.slot_gram,
    ``LogRank.Exchange.site_commute,
    ``LogRank.Exchange.normalized_bound,
    ``LogRank.Exchange.turned_cost,
    ``LogRank.Exchange.link_turn,
    ``LogRank.Exchange.direct_cost,
    ``LogRank.Square.shared_cost,
    ``LogRank.Square.hankel_product,
    ``LogRank.Square.shrink_leftover,
    ``LogRank.Square.stage_probe,
    ``LogRank.Square.stage_shrink]),
  (``LogRank.Exchange.uniform_bound, [
    ``LogRank.Exchange.insertion_bound,
    ``LogRank.Exchange.mixed_bound,
    ``LogRank.Exchange.mixed_one,
    ``LogRank.Exchange.orbit_energy,
    ``LogRank.Exchange.local_bound,
    ``LogRank.Exchange.separated,
    ``LogRank.Exchange.family,
    ``LogRank.Exchange.crossed_form,
    ``LogRank.Exchange.Bounds.contract,
    ``LogRank.Exchange.Bounds.slice,
    ``LogRank.Exchange.Separated.total,
    ``LogRank.Exchange.Separated.stack,
    ``LogRank.Exchange.local_cross,
    ``LogRank.Exchange.join_product,
    ``LogRank.Exchange.slot_gram,
    ``LogRank.Exchange.site_commute]),
  (``LogRank.Exchange.variable_bound, [
    ``LogRank.Exchange.insertion_bound,
    ``LogRank.Exchange.mixed_bound,
    ``LogRank.Exchange.mixed_one,
    ``LogRank.Exchange.orbit_energy,
    ``LogRank.Exchange.local_bound,
    ``LogRank.Exchange.separated,
    ``LogRank.Exchange.family,
    ``LogRank.Exchange.crossed_form,
    ``LogRank.Exchange.Bounds.contract,
    ``LogRank.Exchange.Bounds.slice,
    ``LogRank.Exchange.Separated.total,
    ``LogRank.Exchange.Separated.stack,
    ``LogRank.Exchange.local_cross,
    ``LogRank.Exchange.join_product,
    ``LogRank.Exchange.slot_gram,
    ``LogRank.Exchange.site_commute]),
  (``LogRank.Gap.linear_iff_clog, [
    ``LogRank.Gap.linear_iff,
    ``LogRank.Gap.necessary,
    ``LogRank.Gap.from_enough,
    ``LogRank.Gap.upper,
    ``LogRank.Gap.lower,
    ``LogRank.Gap.output_mem,
    ``LogRank.Gap.hit_sq,
    ``LogRank.Gap.pure_lower,
    ``LogRank.Gap.leading_ratio,
    ``LogRank.Gap.residual_column,
    ``LogRank.Gap.clear,
    ``LogRank.Gap.shared_top,
    ``LogRank.Gap.square_cost,
    ``LogRank.Exchange.normalized_bound,
    ``LogRank.Exchange.orbit_energy,
    ``LogRank.Square.hankel_product]),
  (``LogRank.Gap.unbounded, [
    ``LogRank.Gap.linear_iff_clog,
    ``LogRank.Gap.lower]),
  (``LogRank.Gap.logarithmic, [
    ``LogRank.Gap.linear_iff_clog,
    ``LogRank.Gap.upper]),
  (``LogRank.Bands.test_iff, [
    ``LogRank.Bands.arrays_iff,
    ``LogRank.Bands.cube_iff,
    ``LogRank.Bands.all_arrays,
    ``LogRank.Bands.all_moments,
    ``LogRank.Exchange.gap,
    ``LogRank.Bands.admissible,
    ``LogRank.Bands.cubic_lower,
    ``LogRank.Bands.emit_sq,
    ``LogRank.Bands.entry_sq,
    ``LogRank.Bands.entry_lower,
    ``LogRank.Bands.pulse_eigen,
    ``LogRank.Bands.residual,
    ``LogRank.Bands.witness_mem,
    ``LogRank.Bands.triple_space,
    ``LogRank.Bands.polar,
    ``LogRank.Bands.witness_small,
    ``LogRank.Bands.cube_price,
    ``LogRank.Exchange.square_bound,
    ``LogRank.Exchange.weighted,
    ``LogRank.Exchange.total_bound,
    ``LogRank.Exchange.balance,
    ``LogRank.Exchange.other_site,
    ``LogRank.Exchange.second_exchange,
    ``LogRank.Exchange.twice_cost,
    ``LogRank.Exchange.after_cost,
    ``LogRank.Exchange.Separated.stack,
    ``LogRank.Exchange.join_product,
    ``LogRank.Exchange.site_commute,
    ``LogRank.Exchange.orbit_pair]),
  (``LogRank.Bands.moments_iff, [
    ``LogRank.Bands.cubic_lower,
    ``LogRank.Bands.witness_mem,
    ``LogRank.Bands.entry_formula,
    ``LogRank.Exchange.square_bound]),
  (``LogRank.Bands.sharp, [
    ``LogRank.Bands.reduce_two,
    ``LogRank.Bands.of_two,
    ``LogRank.Gap.linear_iff_clog,
    ``LogRank.Exchange.square_bound]),
  (``LogRank.Bands.filtered, [
    ``LogRank.Exchange.gap,
    ``LogRank.Exchange.normalized_bound,
    ``LogRank.Exchange.square_bound,
    ``LogRank.Exchange.weighted,
    ``LogRank.Exchange.total_bound,
    ``LogRank.Exchange.balance,
    ``LogRank.Exchange.other_site,
    ``LogRank.Exchange.second_exchange,
    ``LogRank.Exchange.twice_cost,
    ``LogRank.Exchange.after_cost,
    ``LogRank.Exchange.Separated.stack,
    ``LogRank.Exchange.join_product,
    ``LogRank.Exchange.site_commute,
    ``LogRank.Exchange.orbit_pair]),
  (``LogRank.Exchange.square_bound, [
    ``LogRank.Exchange.ordinary_bound,
    ``LogRank.Exchange.weighted,
    ``LogRank.Exchange.balance,
    ``LogRank.Exchange.Separated.stack,
    ``LogRank.Exchange.after_cost])]

private def checkList18 : List (Name × List Name) := [
  (``LogRank.Translates.binary, [
    ``LogRank.Translates.protocol,
    ``LogRank.Translates.profiles_bound,
    ``LogRank.Translates.order_rows,
    ``LogRank.Translates.limit_bound,
    ``LogRank.Translates.price,
    ``LogRank.Translates.pick,
    ``LogRank.Translates.separate,
    ``LogRank.Translates.distinguish,
    ``LogRank.Translates.halve,
    ``LogRank.Translates.half_average,
    ``LogRank.Translates.fixed_lev,
    ``LogRank.Translates.encode,
    ``LogRank.Translates.change_rank,
    ``LogRank.Translates.polynomial_order,
    ``LogRank.Translates.reduce_degree,
    ``LogRank.Translates.poly_difference,
    ``LogRank.Paths.signed_rank,
    ``LogRank.computes_row_count,
    ``LogRank.ProductGrowth.dim_mul,
    ``LogRank.Angle.frameOfSpace]),
  (``LogRank.Translates.optimal, [
    ``LogRank.Translates.example_price,
    ``LogRank.Translates.poly_table,
    ``LogRank.Translates.degree_tensor,
    ``LogRank.Translates.rank_table,
    ``LogRank.Translates.exact_profiles,
    ``LogRank.Translates.separates,
    ``LogRank.computes_column_count]),
  (``LogRank.Translates.price, [
    ``LogRank.Translates.encode,
    ``LogRank.Translates.fixed_lev,
    ``LogRank.Translates.half_average,
    ``LogRank.Translates.constant_pair]),
  (``LogRank.Translates.sparse_difference, [
    ``LogRank.Translates.hit,
    ``LogRank.Translates.quadrature,
    ``LogRank.Translates.zero_sum,
    ``LogRank.Translates.energy_zero,
    ``LogRank.Translates.fluct_norm,
    ``LogRank.Translates.small_grid,
    ``LogRank.Translates.double_pick,
    ``LogRank.Translates.double_mass,
    ``LogRank.Translates.cross_zero,
    ``LogRank.Translates.double_center,
    ``LogRank.Translates.pair_mem,
    ``LogRank.Translates.dim_rows,
    ``LogRank.ProductGrowth.dim_mul,
    ``LogRank.Angle.frameOfSpace]),
  (``LogRank.Translates.sampled_protocol, [
    ``LogRank.Translates.sampled_rows,
    ``LogRank.Translates.count_grid,
    ``LogRank.Translates.describe,
    ``LogRank.Translates.lift_agree,
    ``LogRank.Translates.exact_grid,
    ``LogRank.Translates.min_distance,
    ``LogRank.Translates.reaches,
    ``LogRank.Translates.distance_change,
    ``LogRank.Translates.sparse_difference,
    ``LogRank.Translates.bit_step,
    ``LogRank.Paths.signed_rank,
    ``LogRank.computes_row_count]),
  (``LogRank.Translates.binary_binomial, [
    ``LogRank.Translates.binary_count,
    ``LogRank.Translates.sampled_rows,
    ``LogRank.Translates.degree_binary,
    ``LogRank.Translates.reduce_degree,
    ``LogRank.Translates.poly_difference,
    ``LogRank.Translates.exact_grid,
    ``LogRank.Translates.hit,
    ``LogRank.Translates.small_grid,
    ``LogRank.Translates.describe,
    ``LogRank.computes_row_count]),
  (``LogRank.Translates.binary_power, [
    ``LogRank.Translates.binary_binomial,
    ``LogRank.Translates.bits_le]),
  (``LogRank.Translates.comparison, [
    ``LogRank.Translates.scaled_profiles,
    ``LogRank.Translates.scale_bits,
    ``LogRank.Translates.entropy_bits,
    ``LogRank.Translates.weighted_bits,
    ``LogRank.Translates.binary_count,
    ``LogRank.Translates.sampled_rows,
    ``LogRank.Translates.small_grid,
    ``LogRank.Translates.min_distance,
    ``LogRank.Translates.poly_table,
    ``LogRank.Translates.rank_table,
    ``LogRank.Translates.exact_profiles,
    ``LogRank.Translates.example_price,
    ``LogRank.computes_row_count,
    ``LogRank.computes_column_count]),
  (``LogRank.Spread.inverse, [
    ``LogRank.Spread.Stable.zero,
    ``LogRank.Spread.Stable.small,
    ``LogRank.Spread.Stable.terminal,
    ``LogRank.Spread.Stable.fibers_bound,
    ``LogRank.Spread.fibers,
    ``LogRank.Spread.bsg,
    ``LogRank.Spread.glued,
    ``LogRank.Spread.trip_bound,
    ``LogRank.Spread.copy_entropy,
    ``LogRank.Spread.two_descriptions,
    ``LogRank.Spread.triangle,
    ``LogRank.Spread.sum_drop,
    ``LogRank.Spread.minimum,
    ``LogRank.Spread.penalty_min,
    ``LogRank.Spread.compact_laws,
    ``LogRank.Spread.mix_ge]),
  (``LogRank.Spread.coset, [
    ``LogRank.Spread.inverse,
    ``LogRank.Spread.large_atom,
    ``LogRank.Spread.slice_mass,
    ``LogRank.Spread.uniform_zero,
    ``LogRank.Spread.translates_equal,
    ``LogRank.Spread.mix_eq,
    ``LogRank.Spread.cross_eq]),
  (``LogRank.Spread.density, [
    ``LogRank.Spread.coset,
    ``LogRank.Spread.uniform_bill]),
  (``LogRank.Spread.protocol_bound, [
    ``LogRank.Spread.divide_by_key,
    ``LogRank.Spread.divided,
    ``LogRank.Spread.Divided.protocol,
    ``LogRank.Spread.key_count,
    ``LogRank.Spread.orthogonal_price,
    ``LogRank.Spread.orthogonal,
    ``LogRank.Spread.density,
    ``LogRank.Spread.color_count,
    ``LogRank.Angle.frameOfSpace,
    ``LogRank.sendLeft,
    ``LogRank.sendRight]),
  (``LogRank.Spread.derivative_protocol, [
    ``LogRank.Spread.derivative_divided,
    ``LogRank.Spread.transfer,
    ``LogRank.Spread.option_le,
    ``LogRank.Spread.uniform_resets,
    ``LogRank.Spread.entropy_gain,
    ``LogRank.Spread.gain_bound,
    ``LogRank.Spread.matches_pair,
    ``LogRank.Spread.coset,
    ``LogRank.Spread.return_count,
    ``LogRank.Spread.key_count,
    ``LogRank.Spread.Divided.protocol,
    ``LogRank.Paths.signed_rank,
    ``LogRank.sendLeft,
    ``LogRank.sendRight]),
  (``LogRank.Spread.characterization, [
    ``LogRank.Spread.Divided.enlarge,
    ``LogRank.Spread.Extended.split,
    ``LogRank.Spread.Divided.expand,
    ``LogRank.Spread.Completed.split,
    ``LogRank.Spread.envelope_width,
    ``LogRank.Spread.envelope_sum,
    ``LogRank.Spread.rebase_count,
    ``LogRank.Spread.uniform_rebase,
    ``LogRank.Spread.transfer,
    ``LogRank.Spread.divided]),
  (``LogRank.Spread.Extended.protocol, [
    ``LogRank.Spread.Extended.split,
    ``LogRank.Spread.Divided.protocol]),
  (``LogRank.Spread.barrier, [
    ``LogRank.Spread.lookup_cost,
    ``LogRank.Spread.lookup_rank,
    ``LogRank.Spread.lookup_lower,
    ``LogRank.Spread.witnesses,
    ``LogRank.Spread.label_pair,
    ``LogRank.Spread.Extended.split,
    ``LogRank.Spread.Completed.split]),
  (``LogRank.Spread.two_sides, [
    ``LogRank.Spread.Divided.flip,
    ``LogRank.Spread.lookup_lower,
    ``LogRank.Spread.witnesses,
    ``LogRank.Spread.Completed.split,
    ``LogRank.Spread.Extended.split]),
  (``LogRank.Spread.lookup_menus, [
    ``LogRank.Spread.lookup_lower,
    ``LogRank.Spread.lookup_cost,
    ``LogRank.Spread.split_compatible,
    ``LogRank.Spread.decode,
    ``LogRank.Spread.available,
    ``LogRank.covers_iff_menu,
    ``LogRank.Computes.covers,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Spread.coupled_extensions, [
    ``LogRank.Spread.coupled_iff,
    ``LogRank.Spread.encode,
    ``LogRank.Spread.decode,
    ``LogRank.Spread.compatible,
    ``LogRank.Spread.split_compatible,
    ``LogRank.Spread.characterization,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Periods.increment, [
    ``LogRank.Periods.common_periods,
    ``LogRank.Periods.periods,
    ``LogRank.Periods.shared_probe,
    ``LogRank.Periods.good_test,
    ``LogRank.Periods.mean_score,
    ``LogRank.Periods.trace_total,
    ``LogRank.Periods.lone_trace,
    ``LogRank.Periods.chain_cancel,
    ``LogRank.Periods.repeated_count,
    ``LogRank.Periods.paired_letters,
    ``LogRank.Periods.walk_compare,
    ``LogRank.Periods.entry_bill,
    ``LogRank.Periods.energy_formula,
    ``LogRank.Periods.balance,
    ``LogRank.Periods.balanced_slice,
    ``LogRank.Periods.bias_count,
    ``LogRank.Periods.flat_response,
    ``LogRank.Periods.walk_shift]),
  (``LogRank.Periods.prepare, [
    ``LogRank.Periods.deficit,
    ``LogRank.Periods.cooling,
    ``LogRank.Periods.Stage.next,
    ``LogRank.Periods.halve_det,
    ``LogRank.Periods.orthonormal,
    ``LogRank.Periods.reweight,
    ``LogRank.Periods.integer_volume,
    ``LogRank.Periods.selection,
    ``LogRank.Periods.small_volume,
    ``LogRank.Periods.sign_size,
    ``LogRank.Periods.charge_hit]),
  (``LogRank.Periods.union_increment, [
    ``LogRank.Periods.increment,
    ``LogRank.Periods.union_effect,
    ``LogRank.Periods.effect,
    ``LogRank.Periods.lift_mean,
    ``LogRank.Periods.lift_action,
    ``LogRank.Periods.lift_mul,
    ``LogRank.Periods.stack_max,
    ``LogRank.Periods.stack_min,
    ``LogRank.Periods.frequent_read,
    ``LogRank.Compression.Shrink.minimal,
    ``LogRank.Compression.shrink_exists,
    ``LogRank.Angle.frameOfSpace,
    ``LogRank.Compression.en_mono]),
  (``LogRank.Periods.large, [
    ``LogRank.Periods.descent,
    ``LogRank.Periods.debit,
    ``LogRank.Periods.alternatives,
    ``LogRank.Periods.faithful,
    ``LogRank.Periods.size_coords,
    ``LogRank.Periods.many_partners,
    ``LogRank.Periods.quiet,
    ``LogRank.Periods.contrast_rank,
    ``LogRank.Periods.silent_bill,
    ``LogRank.Periods.leaves,
    ``LogRank.Periods.projected_spaces,
    ``LogRank.Periods.double_member,
    ``LogRank.Periods.prepare,
    ``LogRank.Periods.test_gain,
    ``LogRank.Periods.union_increment,
    ``LogRank.Periods.Signs.restrict]),
  (``LogRank.Periods.binary_protocol, [
    ``LogRank.Periods.binary_signs,
    ``LogRank.Periods.Fast.compute,
    ``LogRank.Periods.large,
    ``LogRank.Periods.from_block,
    ``LogRank.Periods.constant_rows,
    ``LogRank.Periods.shift_extract,
    ``LogRank.Periods.translate_strip,
    ``LogRank.Paths.signed_rank,
    ``LogRank.sendLeft,
    ``LogRank.Computes.swap,
    ``LogRank.Extracts.library,
    ``LogRank.Computes.covers,
    ``LogRank.rank_restrict_rows,
    ``LogRank.rank_cross]),
  (``LogRank.Periods.public_bound, [
    ``LogRank.Periods.difference,
    ``LogRank.Periods.after_protocol,
    ``LogRank.Periods.public_change]),
  (``LogRank.Periods.generated, [
    ``LogRank.Periods.Good.add,
    ``LogRank.Periods.reachable,
    ``LogRank.Periods.balance,
    ``LogRank.Periods.overlap,
    ``LogRank.Periods.disjoint_squares,
    ``LogRank.Periods.entry_bill,
    ``LogRank.Periods.total_mass]),
  (``LogRank.Periods.average, [
    ``LogRank.Periods.quantile,
    ``LogRank.Periods.avg_half,
    ``LogRank.Periods.from_dense,
    ``LogRank.Periods.generated,
    ``LogRank.Periods.compute_cosets,
    ``LogRank.Periods.Fast.compute]),
  (``LogRank.Periods.average_converse, [
    ``LogRank.Periods.public_bound]),
  (``LogRank.Periods.seen_iff, [
    ``LogRank.Periods.faithful_menu]),
  (``LogRank.Periods.visible_protocol, [
    ``LogRank.Periods.seen_iff,
    ``LogRank.Periods.from_one,
    ``LogRank.Periods.change_height,
    ``LogRank.Periods.from_dense,
    ``LogRank.Panels.one_cover,
    ``LogRank.Translates.change_rank,
    ``LogRank.MenuObservation.decode,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Periods.all_but, [
    ``LogRank.Periods.unseen,
    ``LogRank.Periods.visible_protocol,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.exists_max_infDist_globalClosure,
    ``StructureCompetition.W_antitone]),
  (``LogRank.Periods.claim_iff_observed, [
    ``LogRank.Periods.observed_of_claim,
    ``LogRank.Periods.claim_of_observed,
    ``LogRank.Periods.realize,
    ``LogRank.Periods.Realized.compute,
    ``LogRank.Periods.Pack.compute,
    ``LogRank.Periods.visible_protocol,
    ``LogRank.Periods.grows_total,
    ``LogRank.Periods.grows_block,
    ``LogRank.claim_iff_polyCost,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.MenuObservation.encode,
    ``LogRank.Panels.one_cover])]

private def checkList19 : List (Name × List Name) := [
  (``LogRank.Motion.common_list, [
    ``LogRank.Motion.dictionary,
    ``LogRank.Motion.catalog_card,
    ``LogRank.Motion.coarser,
    ``LogRank.Motion.heavy_count,
    ``LogRank.Motion.cut_price,
    ``LogRank.Motion.discard_estimate,
    ``LogRank.Motion.read_discard,
    ``LogRank.Motion.baseline,
    ``LogRank.Periods.common_periods,
    ``LogRank.Periods.walk_shift,
    ``LogRank.Periods.balance,
    ``LogRank.Periods.bias_count,
    ``LogRank.Periods.entry_bill]),
  (``LogRank.Motion.alternate, [
    ``LogRank.Motion.detect,
    ``LogRank.Motion.resolve,
    ``LogRank.Motion.half_good,
    ``LogRank.Motion.bad_hit,
    ``LogRank.Motion.bad_count,
    ``LogRank.Motion.silence_all,
    ``LogRank.Motion.raise_price,
    ``LogRank.Motion.gather,
    ``LogRank.Motion.common_list,
    ``LogRank.Motion.split_orbits,
    ``LogRank.Periods.prepare,
    ``LogRank.Periods.projected_spaces,
    ``LogRank.Periods.frequent_read,
    ``LogRank.Motion.fees]),
  (``LogRank.Motion.binary, [
    ``LogRank.Motion.Vertical.protocol,
    ``LogRank.Motion.Vertical.all_blocks,
    ``LogRank.Motion.Every.protocol,
    ``LogRank.Motion.Every.limited,
    ``LogRank.Motion.Every.half,
    ``LogRank.Motion.Hit.block,
    ``LogRank.Motion.Hit.sample,
    ``LogRank.Motion.recover,
    ``LogRank.Motion.two_queries,
    ``LogRank.Motion.correct,
    ``LogRank.Motion.recurse,
    ``LogRank.Motion.alternate,
    ``LogRank.Motion.Bundle.keep_part,
    ``LogRank.Motion.Hit.up,
    ``LogRank.Motion.pair_injective,
    ``LogRank.Motion.enter,
    ``LogRank.Motion.child_size,
    ``LogRank.Motion.Vertical.along,
    ``LogRank.Periods.iterations,
    ``LogRank.direction_of_mono_blocks,
    ``LogRank.rank_cross,
    ``LogRank.Computes.swap,
    ``LogRank.Computes.covers,
    ``LogRank.Extracts.library,
    ``LogRank.sendLeft,
    ``LogRank.Periods.binary_signs]),
  (``LogRank.Motion.private_action, [
    ``LogRank.Motion.Acts.base,
    ``LogRank.Motion.Acts.shared,
    ``LogRank.Motion.Vertical.protocol,
    ``LogRank.Motion.move_rank,
    ``LogRank.Translates.change_rank,
    ``LogRank.Paths.signed_rank]),
  (``LogRank.Motion.public_gap, [
    ``LogRank.Motion.private_menus,
    ``LogRank.Motion.private_action,
    ``LogRank.Motion.menus,
    ``LogRank.Periods.from_one,
    ``LogRank.Periods.unseen,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.exists_max_infDist_globalClosure,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Motion.navigation, [
    ``LogRank.Motion.navigate,
    ``LogRank.Motion.chain_bits,
    ``LogRank.Motion.chain,
    ``LogRank.Motion.finish,
    ``LogRank.Motion.privately,
    ``LogRank.Motion.menus,
    ``LogRank.Periods.difference,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Motion.private_set, [
    ``LogRank.Motion.cheap_subgroup,
    ``LogRank.Motion.trace_walk,
    ``LogRank.Motion.Cheap.join,
    ``LogRank.Motion.request,
    ``LogRank.Motion.coset_cost,
    ``LogRank.Motion.small_quotient,
    ``LogRank.Motion.private_action,
    ``LogRank.Motion.Acts.drift,
    ``LogRank.Periods.Signs.restrict,
    ``LogRank.Periods.overlap,
    ``LogRank.sendRight]),
  (``LogRank.Motion.private_observed, [
    ``LogRank.Motion.private_set,
    ``LogRank.MenuObservation.decode,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Motion.mean_private, [
    ``LogRank.Motion.triangle,
    ``LogRank.Motion.subadditive,
    ``LogRank.Motion.private_action]),
  (``LogRank.Motion.mean_full, [
    ``LogRank.Motion.triangle,
    ``LogRank.Periods.Fast.compute]),
  (``LogRank.Motion.grows_price, [
    ``LogRank.Motion.grows_charge,
    ``LogRank.Motion.grows_private,
    ``LogRank.Motion.grows_stages,
    ``LogRank.Periods.Grows.pow]),
  (``LogRank.Switchboard.rank_board, [
    ``LogRank.Switchboard.rank_total,
    ``LogRank.Switchboard.rank_block,
    ``LogRank.rank_sub]),
  (``LogRank.Switchboard.misses, [
    ``LogRank.Switchboard.two_rises,
    ``LogRank.Switchboard.climb,
    ``LogRank.Switchboard.unit_interval]),
  (``LogRank.Switchboard.Extends.count, [
    ``LogRank.Switchboard.excess,
    ``LogRank.Switchboard.answer_codes,
    ``LogRank.Switchboard.mixed_values,
    ``LogRank.Switchboard.kills,
    ``LogRank.matrix_row_separator]),
  (``LogRank.Switchboard.obstruction, [
    ``LogRank.Switchboard.Common.separation,
    ``LogRank.Switchboard.translations,
    ``LogRank.Switchboard.Common.reduction,
    ``LogRank.Switchboard.Common.dominates,
    ``LogRank.Switchboard.reduce_cost,
    ``LogRank.Switchboard.recover,
    ``LogRank.Switchboard.decode,
    ``LogRank.Switchboard.Extends.count,
    ``LogRank.Switchboard.predict,
    ``LogRank.Switchboard.axis_equal,
    ``LogRank.Switchboard.increments,
    ``LogRank.Switchboard.reply,
    ``LogRank.Switchboard.labels,
    ``LogRank.Switchboard.select,
    ``LogRank.Switchboard.half,
    ``LogRank.Switchboard.incidence,
    ``LogRank.Switchboard.word_loss,
    ``LogRank.Switchboard.misses,
    ``LogRank.Extracts.library,
    ``LogRank.column_card,
    ``LogRank.sendRight]),
  (``LogRank.Switchboard.inherited, [
    ``LogRank.Switchboard.routed,
    ``LogRank.Switchboard.mask_price,
    ``LogRank.Switchboard.decode,
    ``LogRank.Switchboard.Extends.count]),
  (``LogRank.Switchboard.Costly.lower, [
    ``LogRank.Panels.of_cover,
    ``LogRank.Computes.covers]),
  (``LogRank.Switchboard.examples, [
    ``LogRank.Switchboard.assigned,
    ``LogRank.Switchboard.fraction,
    ``LogRank.Switchboard.room,
    ``LogRank.Switchboard.cost,
    ``LogRank.Switchboard.slack,
    ``LogRank.Switchboard.rank_board,
    ``LogRank.Switchboard.sub_board,
    ``LogRank.Switchboard.depth_upper,
    ``LogRank.Switchboard.board_cost,
    ``LogRank.Switchboard.rigid,
    ``LogRank.Switchboard.exceptional,
    ``LogRank.Switchboard.one_target,
    ``LogRank.Switchboard.incidence,
    ``LogRank.Switchboard.misses,
    ``LogRank.Switchboard.costly,
    ``LogRank.Switchboard.inherited,
    ``LogRank.Switchboard.Costly.of_panels,
    ``LogRank.BlockLift.stable_family,
    ``LogRank.BlockLift.many_panels,
    ``LogRank.BlockLift.patch_size,
    ``LogRank.BlockLift.noisy_visible,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.exists_max_infDist_globalClosure,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Axis.Includes.split, [
    ``LogRank.Axis.vanish,
    ``LogRank.Switchboard.excess,
    ``LogRank.Axis.lift_rank,
    ``LogRank.Axis.bounded_cols,
    ``LogRank.Axis.bounded_rows,
    ``LogRank.Scores.largest,
    ``LogRank.Scores.cramer_sum]),
  (``LogRank.Axis.Split.quiet, [
    ``LogRank.Axis.mark,
    ``LogRank.Axis.rounded_axis,
    ``LogRank.Axis.round_low,
    ``LogRank.linear_thin,
    ``LogRank.det_linear,
    ``LogRank.trim_budget,
    ``LogRank.squared_det_bound]),
  (``LogRank.Axis.Split.uniform, [
    ``LogRank.Axis.Split.loss,
    ``LogRank.Axis.Split.failed,
    ``LogRank.Axis.Split.card,
    ``LogRank.Axis.few,
    ``LogRank.Switchboard.climb,
    ``LogRank.Axis.common_avg,
    ``LogRank.Axis.exceptional_bound]),
  (``LogRank.Axis.panels, [
    ``LogRank.Axis.Split.mask_rank,
    ``LogRank.Axis.Split.quiet,
    ``LogRank.Axis.section_rank,
    ``LogRank.Axis.by_label,
    ``LogRank.Switchboard.rank_total,
    ``LogRank.Switchboard.routed,
    ``LogRank.Axis.select_axis]),
  (``LogRank.Axis.examples, [
    ``LogRank.Axis.resistant,
    ``LogRank.Axis.Includes.split,
    ``LogRank.Axis.Split.uniform,
    ``LogRank.Axis.panels,
    ``LogRank.Axis.rank_bill,
    ``LogRank.Axis.size_relation,
    ``LogRank.Axis.plenty,
    ``LogRank.Axis.depth_upper,
    ``LogRank.Switchboard.Costly.of_panels,
    ``LogRank.BlockLift.stable_family,
    ``LogRank.BlockLift.many_panels,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Fibre.two_cubes, [
    ``LogRank.Fibre.Independent.energy,
    ``LogRank.Fibre.Independent.token,
    ``LogRank.Fibre.Independent.card,
    ``LogRank.Fibre.tokens_count,
    ``LogRank.Fibre.growth,
    ``LogRank.count_sums,
    ``LogRank.cross_energy_sq]),
  (``LogRank.Fibre.plan, [
    ``LogRank.Fibre.best,
    ``LogRank.Fibre.Pair.short,
    ``LogRank.Fibre.Pair.realize,
    ``LogRank.Fibre.two_cubes,
    ``LogRank.Fibre.Model.Fits.independent,
    ``LogRank.Fibre.Model.small,
    ``LogRank.Fibre.fitted,
    ``LogRank.Fibre.Pair.add,
    ``LogRank.Fibre.Model.Fits.extend,
    ``LogRank.Fibre.same_tally,
    ``LogRank.Fibre.patch]),
  (``LogRank.Fibre.models, [
    ``LogRank.Fibre.integrate,
    ``LogRank.Fibre.component_zero,
    ``LogRank.Fibre.remove_response,
    ``LogRank.Switchboard.excess,
    ``LogRank.Axis.vanish,
    ``LogRank.Axis.bounded_cols]),
  (``LogRank.Fibre.blocked_rate, [
    ``LogRank.Fibre.projected_count,
    ``LogRank.Fibre.product_factor,
    ``LogRank.Fibre.witness]),
  (``LogRank.Fibre.routing, [
    ``LogRank.Fibre.one_call,
    ``LogRank.Fibre.route_of_use,
    ``LogRank.Fibre.Plan.selected,
    ``LogRank.Fibre.Plan.entry,
    ``LogRank.Fibre.Plan.read,
    ``LogRank.Fibre.by_message,
    ``LogRank.Fibre.rows,
    ``LogRank.Fibre.extract_color,
    ``LogRank.Extracts.library,
    ``LogRank.sendLeft,
    ``LogRank.Periods.difference]),
  (``LogRank.Fibre.rare, [
    ``LogRank.Fibre.recover,
    ``LogRank.Fibre.from_rank,
    ``LogRank.Fibre.from_plans,
    ``LogRank.Fibre.plan,
    ``LogRank.Fibre.models,
    ``LogRank.Fibre.blocked_rate,
    ``LogRank.Fibre.Plan.bill,
    ``LogRank.Fibre.routing,
    ``LogRank.Fibre.directions,
    ``LogRank.Fibre.majority,
    ``LogRank.Fibre.word_count,
    ``LogRank.Axis.exceptional_bound,
    ``LogRank.Switchboard.many,
    ``LogRank.row_card,
    ``LogRank.column_card]),
  (``LogRank.Fibre.signed_recovery, [
    ``LogRank.Fibre.recover,
    ``LogRank.Paths.signed_rank,
    ``LogRank.Periods.unsigned_rank]),
  (``LogRank.Fibre.all_tables, [
    ``LogRank.Fibre.tough,
    ``LogRank.Fibre.length_cost,
    ``LogRank.Fibre.fits,
    ``LogRank.Fibre.bound_rank,
    ``LogRank.Axis.depth_floor,
    ``LogRank.Axis.depth_upper,
    ``LogRank.Fibre.recover]),
  (``LogRank.Slice.prepare, [
    ``LogRank.Slice.exposed,
    ``LogRank.Slice.same_tint,
    ``LogRank.Slice.rejected_data,
    ``LogRank.Slice.rejected_size,
    ``LogRank.Slice.visible_size,
    ``LogRank.Slice.paint,
    ``LogRank.Slice.pricing,
    ``LogRank.Slice.expense_at,
    ``LogRank.Slice.small_loss])]

private def checkList20 : List (Name × List Name) := [
  (``LogRank.Slice.exception, [
    ``LogRank.Slice.paid,
    ``LogRank.Slice.heavy,
    ``LogRank.Slice.moment_lower,
    ``LogRank.Slice.tangent,
    ``LogRank.Slice.upper,
    ``LogRank.Slice.moment,
    ``LogRank.Slice.one_position,
    ``LogRank.Axis.common_avg]),
  (``LogRank.Slice.containment, [
    ``LogRank.Slice.select_tests,
    ``LogRank.Fibre.plan,
    ``LogRank.Fibre.models,
    ``LogRank.Slice.prepare,
    ``LogRank.Slice.partition,
    ``LogRank.Slice.exception,
    ``LogRank.Slice.occur]),
  (``LogRank.Slice.all_tables, [
    ``LogRank.Slice.candidate,
    ``LogRank.Slice.containment,
    ``LogRank.Slice.fees,
    ``LogRank.Slice.ceiling,
    ``LogRank.Slice.power_slack,
    ``LogRank.Axis.rank_bundle,
    ``LogRank.Axis.rank_floor,
    ``LogRank.Axis.depth_floor,
    ``LogRank.Axis.depth_upper]),
  (``LogRank.Slice.examples, [
    ``LogRank.Slice.all_tables,
    ``LogRank.Slice.severe,
    ``LogRank.Slice.inherited,
    ``LogRank.BlockLift.switch_exists,
    ``LogRank.BlockLift.expensive_density,
    ``LogRank.BlockLift.expensive_intact,
    ``LogRank.BlockLift.twist_independent,
    ``LogRank.BlockLift.independent_card,
    ``LogRank.BlockLift.twist_on_diag,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Relay.Typical.protocol, [
    ``LogRank.Relay.Typical.wide,
    ``LogRank.Relay.Wide.protocol,
    ``LogRank.Relay.Wide.patch,
    ``LogRank.Relay.Wide.amplify,
    ``LogRank.Relay.Wide.next,
    ``LogRank.Relay.improve,
    ``LogRank.Relay.order,
    ``LogRank.Relay.majority,
    ``LogRank.Relay.fit_image,
    ``LogRank.Relay.on_image,
    ``LogRank.row_card,
    ``LogRank.column_card]),
  (``LogRank.Relay.typical, [
    ``LogRank.Relay.large,
    ``LogRank.Relay.at_one,
    ``LogRank.Relay.return_mass,
    ``LogRank.Relay.joint,
    ``LogRank.Relay.few_tight,
    ``LogRank.Relay.price,
    ``LogRank.Relay.correct,
    ``LogRank.Relay.Includes.read,
    ``LogRank.large_block_of_covers]),
  (``LogRank.Relay.result, [
    ``LogRank.Relay.full,
    ``LogRank.Relay.upper,
    ``LogRank.Relay.sector_rank,
    ``LogRank.Relay.lower,
    ``LogRank.Relay.cost_floor,
    ``LogRank.Relay.overhead,
    ``LogRank.Relay.polynomial,
    ``LogRank.Relay.affordable,
    ``LogRank.Relay.small_table,
    ``LogRank.Relay.call,
    ``LogRank.Relay.typical,
    ``LogRank.Relay.Typical.protocol,
    ``LogRank.Grade.power_bound,
    ``LogRank.Angle.rich_lists_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.Relay.completion,
    ``LogRank.Relay.pad_rank,
    ``LogRank.Relay.send,
    ``LogRank.Relay.equal_change,
    ``LogRank.Relay.same_pair]),
  (``LogRank.Relay.copies, [
    ``LogRank.Relay.found,
    ``LogRank.Relay.select,
    ``LogRank.Relay.joint,
    ``LogRank.Relay.tagging,
    ``LogRank.Relay.reject_budget,
    ``LogRank.Relay.permits,
    ``LogRank.Relay.mass_label,
    ``LogRank.Slice.exception,
    ``LogRank.Slice.paid,
    ``LogRank.Axis.common_avg]),
  (``LogRank.Relay.sparse, [
    ``LogRank.Relay.sparse_typical,
    ``LogRank.Relay.Copies.computes,
    ``LogRank.Relay.copies,
    ``LogRank.Relay.outside_bad,
    ``LogRank.Relay.Typical.protocol]),
  (``LogRank.Relay.almost_all, [
    ``LogRank.Relay.binary,
    ``LogRank.Relay.sparse,
    ``LogRank.Relay.endpoint,
    ``LogRank.Relay.cost_visible,
    ``LogRank.Periods.visible_protocol,
    ``LogRank.Periods.seen_iff,
    ``LogRank.Periods.from_dense,
    ``LogRank.Periods.from_one,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Relay.uniform, [
    ``LogRank.Relay.almost_all,
    ``LogRank.Relay.matched,
    ``LogRank.Relay.completion,
    ``LogRank.Relay.manageable,
    ``LogRank.Relay.grows_cap,
    ``LogRank.Relay.bit_bound,
    ``LogRank.Periods.grows_total,
    ``LogRank.FourTree.beats_polynomial,
    ``LogRank.Relay.test_cost,
    ``LogRank.Relay.contained,
    ``LogRank.Relay.outer_rank,
    ``LogRank.Relay.outer_cost]),
  (``LogRank.Relay.stable, [
    ``LogRank.Relay.binary_copies,
    ``LogRank.Relay.copied,
    ``LogRank.Relay.severe,
    ``LogRank.Slice.inherited,
    ``LogRank.BlockLift.expensive_density,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Relay.examples, [
    ``LogRank.Relay.stable,
    ``LogRank.Relay.uniform,
    ``LogRank.Relay.quadratic,
    ``LogRank.BlockLift.switch_exists,
    ``LogRank.BlockLift.expensive_intact,
    ``LogRank.BlockLift.twist_independent,
    ``LogRank.BlockLift.independent_card,
    ``LogRank.BlockLift.twist_on_diag]),
  (``LogRank.Polar.fifteen, [
    ``LogRank.Polar.fifteen_aux,
    ``LogRank.Polar.Frequent.rank,
    ``LogRank.Polar.corner,
    ``LogRank.Polar.basis,
    ``LogRank.code_columns,
    ``LogRank.rank_cross,
    ``LogRank.Polar.Frequent.protocol,
    ``LogRank.Polar.Frequent.amplify,
    ``LogRank.Polar.Frequent.double,
    ``LogRank.Polar.Frequent.square,
    ``LogRank.Polar.glue,
    ``LogRank.row_card,
    ``LogRank.column_card]),
  (``LogRank.Polar.adaptive, [
    ``LogRank.Polar.log_bound,
    ``LogRank.Polar.Adaptive.rank,
    ``LogRank.Polar.fifteen,
    ``LogRank.Polar.balance,
    ``LogRank.Polar.level,
    ``LogRank.Polar.Adaptive.rise,
    ``LogRank.Polar.Adaptive.step,
    ``LogRank.Polar.lead,
    ``LogRank.Polar.extra,
    ``LogRank.Polar.chain,
    ``LogRank.Polar.first,
    ``LogRank.Polar.second,
    ``LogRank.Polar.third,
    ``LogRank.Polar.branch,
    ``LogRank.Polar.odds]),
  (``LogRank.Polar.local_bound, [
    ``LogRank.Polar.Local.adapt,
    ``LogRank.Relay.on_image,
    ``LogRank.Polar.adaptive]),
  (``LogRank.Subtable.full, [
    ``LogRank.Subtable.extend,
    ``LogRank.Subtable.constant,
    ``LogRank.Subtable.combine,
    ``LogRank.Subtable.Extends.swap,
    ``LogRank.Subtable.determined,
    ``LogRank.Subtable.mask_rank,
    ``LogRank.Subtable.applied,
    ``LogRank.Subtable.encode,
    ``LogRank.Scores.column_read,
    ``LogRank.Polar.glue]),
  (``LogRank.Subtable.few_fails, [
    ``LogRank.Subtable.rare,
    ``LogRank.Subtable.needed,
    ``LogRank.Subtable.fixed,
    ``LogRank.Subtable.restrict_pos,
    ``LogRank.Subtable.count_pool,
    ``LogRank.Subtable.depends,
    ``LogRank.Subtable.room,
    ``LogRank.Subtable.width_log,
    ``LogRank.Subtable.at_most]),
  (``LogRank.Subtable.hard, [
    ``LogRank.Subtable.missing,
    ``LogRank.Subtable.Major.frequent,
    ``LogRank.Subtable.sampled,
    ``LogRank.Subtable.full,
    ``LogRank.Subtable.few_fails,
    ``LogRank.Subtable.safe,
    ``LogRank.Polar.fifteen]),
  (``LogRank.Subtable.compact, [
    ``LogRank.Subtable.hard,
    ``LogRank.Subtable.Hard.witness,
    ``LogRank.Subtable.Hard.small,
    ``LogRank.Subtable.Hard.one,
    ``LogRank.Subtable.outside,
    ``LogRank.Subtable.keep,
    ``LogRank.Subtable.monotone,
    ``LogRank.Polar.corner,
    ``LogRank.Subtable.width_exp,
    ``LogRank.computes_rank_succ]),
  (``LogRank.Subtable.claim_iff_one_length, [
    ``LogRank.claim_iff_polyCost,
    ``LogRank.Subtable.transfer,
    ``LogRank.Subtable.fits,
    ``LogRank.Subtable.Witness.square,
    ``LogRank.Subtable.replicate,
    ``LogRank.Subtable.keep,
    ``LogRank.Subtable.hard,
    ``LogRank.Polar.fifteen]),
  (``LogRank.Polar.shifts, [
    ``LogRank.Polar.sparse_price,
    ``LogRank.Polar.of_typical,
    ``LogRank.Polar.fifteen,
    ``LogRank.Relay.sparse_typical,
    ``LogRank.Relay.copies,
    ``LogRank.Relay.endpoint,
    ``LogRank.Relay.cost_visible,
    ``LogRank.Periods.visible_protocol,
    ``LogRank.Periods.seen_iff,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Evasive.total, [
    ``LogRank.Evasive.leaves,
    ``LogRank.Evasive.constant,
    ``LogRank.Evasive.join,
    ``LogRank.Evasive.rows,
    ``LogRank.Contexts.add_rank]),
  (``LogRank.Evasive.maximal, [
    ``LogRank.Evasive.full_rank,
    ``LogRank.Evasive.high,
    ``LogRank.Evasive.prefix_area,
    ``LogRank.Evasive.total,
    ``LogRank.Evasive.rank_twice,
    ``LogRank.Evasive.rectangle,
    ``LogRank.Evasive.dimensions,
    ``LogRank.Evasive.cross,
    ``LogRank.Evasive.Spread.large,
    ``LogRank.rank_cross]),
  (``LogRank.Evasive.list_of_failure, [
    ``LogRank.Evasive.Spread.fill,
    ``LogRank.Evasive.Spread.gain,
    ``LogRank.Evasive.map_list,
    ``LogRank.Evasive.dense_strip,
    ``LogRank.Evasive.sample_price,
    ``LogRank.Evasive.failure,
    ``LogRank.Sample.fix_code,
    ``LogRank.Sample.leave,
    ``LogRank.Sample.frequent_drop,
    ``LogRank.Sample.learned_drop,
    ``LogRank.code_columns]),
  (``LogRank.Evasive.claim_iff_one_bit, [
    ``LogRank.claim_iff_polyCost,
    ``LogRank.Evasive.one_of_claim,
    ``LogRank.Evasive.claim_of_one,
    ``LogRank.Evasive.scale,
    ``LogRank.Sparse.fractional_protocol,
    ``LogRank.Evasive.below,
    ``LogRank.Evasive.extract,
    ``LogRank.Evasive.force,
    ``LogRank.Evasive.maximal,
    ``LogRank.Evasive.Spread.injective,
    ``LogRank.Evasive.list_of_failure]),
  (``LogRank.Evasive.witness, [
    ``LogRank.Evasive.Avoid.bound,
    ``LogRank.Evasive.big,
    ``LogRank.Evasive.minor,
    ``LogRank.Evasive.columns,
    ``LogRank.Evasive.bounded,
    ``LogRank.Evasive.recurse,
    ``LogRank.Evasive.descend,
    ``LogRank.Evasive.Avoid.strips,
    ``LogRank.Evasive.Avoid.reduce,
    ``LogRank.Evasive.force,
    ``LogRank.Evasive.Spread.injective,
    ``LogRank.Evasive.upper,
    ``LogRank.Evasive.maximal,
    ``LogRank.reduced_computes,
    ``LogRank.Extracts.compute]),
  (``LogRank.Evasive.restriction, [
    ``LogRank.Evasive.packed,
    ``LogRank.Evasive.joint,
    ``LogRank.Evasive.both,
    ``LogRank.Evasive.inherit_rows,
    ``LogRank.Evasive.maximal,
    ``LogRank.Evasive.panels,
    ``LogRank.Evasive.too_short,
    ``LogRank.Evasive.unused,
    ``LogRank.Panels.Family.split,
    ``LogRank.Evasive.gap,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Evasive.claim_iff_crowded, [
    ``LogRank.Evasive.observed,
    ``LogRank.Evasive.claim_of_crowded,
    ``LogRank.Evasive.restricted_step,
    ``LogRank.Evasive.packed,
    ``LogRank.Evasive.SmallGap.excludes,
    ``LogRank.Sparse.fractional_protocol]),
  (``LogRank.Evasive.claim_iff_observed, [
    ``LogRank.Evasive.observed,
    ``LogRank.Evasive.smallGap_of_cover,
    ``LogRank.Periods.faithful_menu,
    ``LogRank.Evasive.SmallGap.excludes,
    ``LogRank.Evasive.claim_of_crowded,
    ``LogRank.MenuObservation.encode,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Evasive.claim_iff_either, [
    ``LogRank.Evasive.maximal,
    ``LogRank.Evasive.SmallGap.excludes,
    ``LogRank.Evasive.claim_of_crowded,
    ``LogRank.Evasive.gap,
    ``LogRank.Evasive.panels,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Resilient.rate, [
    ``LogRank.Resilient.pivot,
    ``LogRank.Resilient.lower,
    ``LogRank.Resilient.surviving,
    ``LogRank.Resilient.shape,
    ``LogRank.Resilient.remains,
    ``LogRank.Resilient.test,
    ``LogRank.Resilient.charge,
    ``LogRank.Resilient.Error.cuts,
    ``LogRank.Evasive.rank_twice,
    ``LogRank.Evasive.total,
    ``LogRank.rank_cross])]

private def checkList21 : List (Name × List Name) := [
  (``LogRank.Resilient.maximum, [
    ``LogRank.Resilient.full,
    ``LogRank.Resilient.rate,
    ``LogRank.computes_column_count,
    ``LogRank.computes_row_count]),
  (``LogRank.Resilient.general, [
    ``LogRank.Resilient.ample,
    ``LogRank.Resilient.independent,
    ``LogRank.Evasive.minor,
    ``LogRank.Resilient.hit,
    ``LogRank.Resilient.levels,
    ``LogRank.Resilient.walk,
    ``LogRank.Resilient.turn,
    ``LogRank.Resilient.missing_direction,
    ``LogRank.Evasive.packed,
    ``LogRank.Resilient.Present.lift,
    ``LogRank.Resilient.Present.swap]),
  (``LogRank.Resilient.robust_witness, [
    ``LogRank.Resilient.general,
    ``LogRank.Resilient.heavy,
    ``LogRank.Resilient.rate,
    ``LogRank.Evasive.joint,
    ``LogRank.Evasive.panels,
    ``LogRank.Evasive.maximal,
    ``LogRank.Evasive.gap,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Resilient.fractional, [
    ``LogRank.Resilient.weighted,
    ``LogRank.Resilient.touches,
    ``LogRank.Resilient.narrow,
    ``LogRank.Resilient.matching,
    ``LogRank.Resilient.more,
    ``LogRank.Resilient.Narrow.both_colors,
    ``LogRank.Resilient.test]),
  (``LogRank.Resilient.persistent, [
    ``LogRank.Resilient.expensive,
    ``LogRank.Resilient.fractional,
    ``LogRank.Panels.of_cover,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Resilient.claim_iff_saving, [
    ``LogRank.Evasive.one_of_claim,
    ``LogRank.Evasive.claim_of_crowded,
    ``LogRank.Resilient.heavy,
    ``LogRank.Resilient.rate]),
  (``LogRank.Condense.trim, [
    ``LogRank.Condense.record,
    ``LogRank.Condense.meet,
    ``LogRank.Condense.bound,
    ``LogRank.Subtable.encode,
    ``LogRank.code_columns,
    ``LogRank.color_rank_le]),
  (``LogRank.Condense.extend, [
    ``LogRank.Condense.constant,
    ``LogRank.Condense.refine_box,
    ``LogRank.Condense.trim,
    ``LogRank.Condense.row_split,
    ``LogRank.Condense.column_split,
    ``LogRank.Polar.glue,
    ``LogRank.Polar.transpose,
    ``LogRank.Computes.rank_le]),
  (``LogRank.Condense.rare, [
    ``LogRank.Condense.count,
    ``LogRank.Condense.choices_le,
    ``LogRank.Condense.inspect,
    ``LogRank.Condense.supports,
    ``LogRank.Condense.own,
    ``LogRank.Condense.congr_window,
    ``LogRank.Subtable.rare,
    ``LogRank.Subtable.needed]),
  (``LogRank.Condense.robust, [
    ``LogRank.Condense.resist,
    ``LogRank.Condense.refuses,
    ``LogRank.Evasive.minor,
    ``LogRank.Subtable.missing,
    ``LogRank.Polar.fifteen,
    ``LogRank.Condense.budget,
    ``LogRank.Condense.price,
    ``LogRank.Condense.cost_le,
    ``LogRank.Condense.typical,
    ``LogRank.Condense.root,
    ``LogRank.Condense.extend,
    ``LogRank.Condense.rare]),
  (``LogRank.Condense.third, [
    ``LogRank.Condense.linear,
    ``LogRank.Condense.dimensions,
    ``LogRank.Condense.fixed_size,
    ``LogRank.Condense.Robust.square,
    ``LogRank.Condense.pad,
    ``LogRank.Condense.Robust.choose,
    ``LogRank.Condense.robust,
    ``LogRank.Computes.pullInputs,
    ``LogRank.Subtable.outside,
    ``LogRank.Polar.glue]),
  (``LogRank.Tally.pin, [
    ``LogRank.Tally.pin_size,
    ``LogRank.Tally.bucket,
    ``LogRank.Tally.expose,
    ``LogRank.Tally.Trace.trans,
    ``LogRank.Tally.Deck.record,
    ``LogRank.Tally.Deck.same,
    ``LogRank.Sample.fix_code,
    ``LogRank.Subtable.restrict_pos]),
  (``LogRank.Tally.child, [
    ``LogRank.Tally.child_frame,
    ``LogRank.Tally.extend,
    ``LogRank.Tally.pin,
    ``LogRank.Tally.capacity,
    ``LogRank.Tally.Frame.project,
    ``LogRank.Tally.replenish,
    ``LogRank.Tally.hull_dim,
    ``LogRank.Evasive.rank_twice,
    ``LogRank.Evasive.total,
    ``LogRank.Greedy.rrank_insert,
    ``LogRank.rank_cross]),
  (``LogRank.Tally.tree, [
    ``LogRank.Tally.step,
    ``LogRank.Tally.row,
    ``LogRank.Tally.start,
    ``LogRank.Tally.split,
    ``LogRank.Tally.route,
    ``LogRank.Tally.child,
    ``LogRank.Tally.join,
    ``LogRank.Tally.branch_reads,
    ``LogRank.Tally.branch_bill,
    ``LogRank.Polar.glue,
    ``LogRank.Polar.transpose]),
  (``LogRank.Tally.Miss.cover, [
    ``LogRank.Tally.Miss.patch,
    ``LogRank.Tally.allocation,
    ``LogRank.Tally.Request.covers,
    ``LogRank.Tally.extract,
    ``LogRank.Tally.rectangle,
    ``LogRank.Tally.leaf,
    ``LogRank.Tally.paired,
    ``LogRank.Tally.tree,
    ``LogRank.Tally.volume,
    ``LogRank.Tally.bill_le,
    ``LogRank.Extracts.library,
    ``LogRank.Literals.hull,
    ``LogRank.row_card,
    ``LogRank.column_card,
    ``LogRank.reduced_covers]),
  (``LogRank.Tally.witness, [
    ``LogRank.Tally.Miss.cover,
    ``LogRank.Tally.through,
    ``LogRank.Tally.high,
    ``LogRank.Tally.first,
    ``LogRank.Tally.rank_square,
    ``LogRank.Polar.corner,
    ``LogRank.Evasive.minor,
    ``LogRank.Evasive.upper]),
  (``LogRank.Tally.universal, [
    ``LogRank.Tally.from_cost,
    ``LogRank.Tally.witness,
    ``LogRank.Panels.one_cover]),
  (``LogRank.Tally.claim_iff_tests, [
    ``LogRank.Tally.tests_bound,
    ``LogRank.Tally.downward,
    ``LogRank.Tally.savings,
    ``LogRank.Tally.interval,
    ``LogRank.Tally.append_rank,
    ``LogRank.Tally.witness,
    ``LogRank.Panels.one_cover,
    ``LogRank.Evasive.one_of_claim,
    ``LogRank.claim_iff_polyCost]),
  (``LogRank.Tally.spectrum, [
    ``LogRank.Tally.hard_graph,
    ``LogRank.Tally.partition,
    ``LogRank.Tally.Unique.model,
    ``LogRank.Tally.Graph.select,
    ``LogRank.Tally.through,
    ``LogRank.Tally.diag_frame,
    ``LogRank.Tally.exhibit,
    ``LogRank.Tally.diag_bound,
    ``LogRank.Tally.separate,
    ``LogRank.Tally.Unique.width,
    ``LogRank.BlockLift.accepts_unique,
    ``LogRank.BlockLift.same_read,
    ``LogRank.BlockLift.board_bounds,
    ``LogRank.BlockLift.cover_card,
    ``LogRank.BlockLift.independence]),
  (``LogRank.Tally.necessary, [
    ``LogRank.Tally.exact_rank,
    ``LogRank.Tally.spectrum]),
  (``LogRank.Tally.quadratic, [
    ``LogRank.Tally.within,
    ``LogRank.Tally.spectrum,
    ``LogRank.Tally.Exhibit.stable,
    ``LogRank.Tally.Exhibit.upper,
    ``LogRank.MenuObservation.half,
    ``LogRank.MenuObservation.encode,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Tally.from_observation, [
    ``LogRank.Tally.witness,
    ``LogRank.MenuObservation.encode,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Nested.common, [
    ``LogRank.Nested.patched,
    ``LogRank.Nested.room,
    ``LogRank.Nested.start_trace,
    ``LogRank.Tally.tree,
    ``LogRank.Tally.diag_frame,
    ``LogRank.Tally.volume]),
  (``LogRank.Nested.short_rare, [
    ``LogRank.Nested.scarce,
    ``LogRank.Nested.stop,
    ``LogRank.Nested.common,
    ``LogRank.Nested.unique,
    ``LogRank.Nested.old,
    ``LogRank.Tally.leaf,
    ``LogRank.Sample.leave,
    ``LogRank.Sample.fix_code]),
  (``LogRank.Nested.choose_list, [
    ``LogRank.Nested.short_rare,
    ``LogRank.Nested.copies_rare,
    ``LogRank.Nested.crowded_rare,
    ``LogRank.Nested.cut_small,
    ``LogRank.Nested.tiny,
    ``LogRank.Sample.product_lower]),
  (``LogRank.Nested.Good.uniform, [
    ``LogRank.Nested.Good.narrow,
    ``LogRank.Nested.Good.zeros,
    ``LogRank.Nested.Good.exact_rank,
    ``LogRank.Nested.Good.full,
    ``LogRank.Nested.Good.read,
    ``LogRank.Nested.Good.distinct_inputs,
    ``LogRank.Nested.unambiguous,
    ``LogRank.Nested.ones,
    ``LogRank.Tally.separate,
    ``LogRank.Tally.diag_rank]),
  (``LogRank.Nested.main, [
    ``LogRank.Nested.exists_uniform,
    ``LogRank.Nested.board,
    ``LogRank.Nested.choose_list,
    ``LogRank.Nested.Good.uniform,
    ``LogRank.Nested.competition,
    ``LogRank.Nested.Bounded.weight,
    ``LogRank.Nested.Bounded.gap,
    ``LogRank.Tally.partition,
    ``LogRank.BlockLift.independent_card,
    ``LogRank.MenuObservation.gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Nested.Certified.transition, [
    ``LogRank.MenuObservation.half,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Nested.successor, [
    ``LogRank.Nested.raise]),
  (``LogRank.PairedSample.sublists, [
    ``LogRank.PairedSample.pairs_of_large,
    ``LogRank.PairedSample.lists,
    ``LogRank.PairedSample.repeats,
    ``LogRank.PairedSample.short_rare,
    ``LogRank.PairedSample.stop,
    ``LogRank.PairedSample.common,
    ``LogRank.PairedSample.fees,
    ``LogRank.PairedSample.prepare,
    ``LogRank.PairedSample.fixed_frame,
    ``LogRank.PairedSample.select_rows,
    ``LogRank.PairedSample.select_cols,
    ``LogRank.PairedSample.all_lists,
    ``LogRank.Tally.pin,
    ``LogRank.Tally.tree]),
  (``LogRank.FlipTest.pick, [
    ``LogRank.FlipTest.rare,
    ``LogRank.FlipTest.stop,
    ``LogRank.FlipTest.tagged,
    ``LogRank.FlipTest.fixed_color,
    ``LogRank.FlipTest.lift_cap,
    ``LogRank.BlockLift.change_cap,
    ``LogRank.PairedSample.all_lists,
    ``LogRank.PairedSample.common,
    ``LogRank.Tally.tree,
    ``LogRank.Tally.leaf,
    ``LogRank.PairedSample.repeats]),
  (``LogRank.FlipTest.Resistant.signed, [
    ``LogRank.FlipTest.Resistant.parity_rank,
    ``LogRank.FlipTest.represent,
    ``LogRank.FlipTest.code,
    ``LogRank.FlipTest.cost_change,
    ``LogRank.FlipTest.reduce_rank,
    ``LogRank.FlipTest.full_minor,
    ``LogRank.FlipTest.parity_rows])]

private def checkList22 : List (Name × List Name) := [
  (``LogRank.FlipTest.Resistant.unsigned, [
    ``LogRank.FlipTest.Resistant.parity_rank,
    ``LogRank.FlipTest.parity_bound,
    ``LogRank.FlipTest.reduce_rank]),
  (``LogRank.FlipTest.severe, [
    ``LogRank.FlipTest.existence,
    ``LogRank.FlipTest.original,
    ``LogRank.FlipTest.pick,
    ``LogRank.FlipTest.Uniform.deletions,
    ``LogRank.FlipTest.Uniform.independent,
    ``LogRank.FlipTest.Resistant.pull,
    ``LogRank.FlipTest.Resistant.signed,
    ``LogRank.Nested.board,
    ``LogRank.Tally.partition,
    ``LogRank.Panels.one_cover]),
  (``LogRank.FlipTest.from_observed, [
    ``LogRank.FlipTest.from_cover,
    ``LogRank.FlipTest.pick,
    ``LogRank.PairedSample.pairs_of_large,
    ``LogRank.MenuObservation.encode,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.FlipTest.claim_iff_test, [
    ``LogRank.FlipTest.forward,
    ``LogRank.FlipTest.backward,
    ``LogRank.FlipTest.cover_of_test,
    ``LogRank.FlipTest.from_cover,
    ``LogRank.FlipTest.pick,
    ``LogRank.FlipTest.Uniform.deletions,
    ``LogRank.Panels.claim_iff_either,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Frontier.sample, [
    ``LogRank.Frontier.price,
    ``LogRank.FourTree.choose_price,
    ``LogRank.Frontier.select,
    ``LogRank.Frontier.positions,
    ``LogRank.Frontier.flat,
    ``LogRank.Sample.fix_code,
    ``LogRank.Sample.leave,
    ``LogRank.Sample.product_lower,
    ``LogRank.Sample.learned_drop]),
  (``LogRank.Frontier.down, [
    ``LogRank.Frontier.Window.fits,
    ``LogRank.Frontier.Window.large,
    ``LogRank.Frontier.Window.long_fit,
    ``LogRank.Frontier.Window.short_pay,
    ``LogRank.Frontier.joint_gain,
    ``LogRank.Frontier.coarse_pay,
    ``LogRank.Frontier.level,
    ``LogRank.Frontier.cross,
    ``LogRank.Frontier.refusal,
    ``LogRank.Frontier.sample,
    ``LogRank.Evasive.prefix_area,
    ``LogRank.Evasive.get_rows,
    ``LogRank.Evasive.rank_twice,
    ``LogRank.Evasive.minor]),
  (``LogRank.Frontier.short_bound, [
    ``LogRank.Frontier.descent,
    ``LogRank.Frontier.down,
    ``LogRank.Frontier.Far.charge,
    ``LogRank.Frontier.supporting,
    ``LogRank.Frontier.WideChoice.bound,
    ``LogRank.Frontier.Offers.phase,
    ``LogRank.Frontier.tier,
    ``LogRank.Panels.lift_strip,
    ``LogRank.sendLeft,
    ``LogRank.Evasive.Avoid.bound]),
  (``LogRank.Frontier.sensitive, [
    ``LogRank.Frontier.short_bound,
    ``LogRank.Frontier.of_avoid,
    ``LogRank.Condense.pad,
    ``LogRank.Frontier.save_short,
    ``LogRank.Condense.robust,
    ``LogRank.Condense.Robust.choose,
    ``LogRank.Frontier.Fits.fall]),
  (``LogRank.Frontier.interval, [
    ``LogRank.Frontier.witness,
    ``LogRank.Frontier.quarter,
    ``LogRank.Frontier.sensitive,
    ``LogRank.Frontier.ceiling,
    ``LogRank.Evasive.upper,
    ``LogRank.Frontier.down]),
  (``LogRank.Blend.improved, [
    ``LogRank.Blend.uniform,
    ``LogRank.Blend.Price.uniform,
    ``LogRank.Blend.price_of_gamma,
    ``LogRank.Blend.parameters,
    ``LogRank.Blend.Room.protocol,
    ``LogRank.Blend.Room.rich,
    ``LogRank.Blend.Price.short,
    ``LogRank.Blend.iterate_split,
    ``LogRank.Blend.advance_split,
    ``LogRank.Blend.passes_rank,
    ``LogRank.Blend.select_rank,
    ``LogRank.Grade.refit,
    ``LogRank.Jet.crossed_contraction_rank,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Volume.Minors.trace, [
    ``LogRank.Volume.Minors.moments,
    ``LogRank.Volume.Moments.trace,
    ``LogRank.Volume.Moments.weak,
    ``LogRank.Volume.Weak.sum,
    ``LogRank.Volume.measure,
    ``LogRank.Volume.lower,
    ``LogRank.Volume.binet,
    ``LogRank.Volume.singular]),
  (``LogRank.Volume.Minors.protocol, [
    ``LogRank.Volume.min_access,
    ``LogRank.Volume.Minors.trace,
    ``LogRank.Volume.bound,
    ``LogRank.Volume.Each.cost,
    ``LogRank.Volume.access_piece,
    ``LogRank.Volume.clip,
    ``LogRank.Blend.Room.protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Volume.local_improved, [
    ``LogRank.Volume.bound,
    ``LogRank.Volume.shrink,
    ``LogRank.Volume.half,
    ``LogRank.Blend.parameters,
    ``LogRank.Blend.Room.protocol,
    ``LogRank.Volume.Piece.mono_block]),
  (``LogRank.Volume.Tough.tighten, [
    ``LogRank.Volume.Tough.restrict,
    ``LogRank.Volume.Tough.both,
    ``LogRank.Volume.Tough.swap,
    ``LogRank.Volume.Tough.menu,
    ``LogRank.Volume.many_near,
    ``LogRank.Volume.close_rows,
    ``LogRank.Volume.approx,
    ``LogRank.Volume.approximate]),
  (``LogRank.Volume.Tough.competition, [
    ``LogRank.Volume.Tough.advantage,
    ``LogRank.Volume.Tough.menu,
    ``LogRank.freeMenu_adaptive,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Volume.robust_family, [
    ``LogRank.Volume.extract,
    ``LogRank.Volume.Tough.persistent,
    ``LogRank.Volume.Tough.strong,
    ``LogRank.Volume.Tough.restrict,
    ``LogRank.Volume.Tough.minor,
    ``LogRank.Volume.side,
    ``LogRank.Volume.Minors.trace,
    ``LogRank.Volume.Tough.swap,
    ``LogRank.Volume.Tough.resists,
    ``LogRank.Volume.Observation.bounds,
    ``LogRank.Volume.Tough.robust,
    ``LogRank.Volume.approx,
    ``LogRank.Volume.approximate,
    ``LogRank.Volume.bound,
    ``StructureCompetition.W_perturbation_bound,
    ``StructureCompetition.W_inf_perturbation_bound,
    ``StructureCompetition.exists_max_infDist_globalClosure,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Erasure.RandomSign.protocol, [
    ``LogRank.Erasure.RandomSign.mix,
    ``LogRank.Erasure.Mix.respond,
    ``LogRank.Erasure.Respond.small,
    ``LogRank.Erasure.two_thirds,
    ``LogRank.Erasure.pressure,
    ``LogRank.Erasure.Small.tilted,
    ``LogRank.Erasure.Reads.small,
    ``LogRank.Erasure.independentAt,
    ``LogRank.Erasure.Small.direct,
    ``LogRank.Erasure.Few.direct,
    ``LogRank.row_separator,
    ``LogRank.computes_column_count]),
  (``LogRank.Erasure.RandomSign.variable_bound, [
    ``LogRank.Erasure.Mix.respond,
    ``LogRank.Erasure.Respond.bias,
    ``LogRank.Erasure.bias_bound,
    ``LogRank.Erasure.log_step,
    ``LogRank.Erasure.score_bound,
    ``LogRank.Erasure.library_reward,
    ``LogRank.Erasure.Small.few]),
  (``LogRank.Erasure.Cube.refutes, [
    ``LogRank.Erasure.Reads.small,
    ``LogRank.Erasure.two_thirds,
    ``LogRank.Erasure.score_bound,
    ``LogRank.Erasure.shatter]),
  (``LogRank.Erasure.Core.changed, [
    ``LogRank.Erasure.Core.no_menu,
    ``LogRank.Erasure.Menu.few,
    ``LogRank.Erasure.readout,
    ``LogRank.Erasure.threshold_small,
    ``LogRank.Erasure.Core.few_impossible,
    ``LogRank.Erasure.clean_side,
    ``LogRank.Greedy.clean,
    ``LogRank.Erasure.Few.classify,
    ``LogRank.Erasure.midpoint,
    ``LogRank.Erasure.maximal_of_forbidden,
    ``LogRank.Erasure.nnz_trans,
    ``StructureCompetition.W_perturbation_bound,
    ``StructureCompetition.W_inf_perturbation_bound,
    ``StructureCompetition.exists_max_infDist_globalClosure]),
  (``LogRank.Erasure.persistent, [
    ``LogRank.Erasure.core,
    ``LogRank.Erasure.Each.cost,
    ``LogRank.Erasure.Core.obstacle,
    ``LogRank.Erasure.Core.changed,
    ``LogRank.Erasure.Core.force,
    ``LogRank.Erasure.Mix.respond,
    ``LogRank.Erasure.RandomSign.mix,
    ``LogRank.Erasure.Reads.small,
    ``LogRank.Erasure.two_thirds,
    ``LogRank.Erasure.Core.no_menu,
    ``StructureCompetition.W_perturbation_bound,
    ``StructureCompetition.W_inf_perturbation_bound]),
  (``LogRank.Erasure.Core.directions, [
    ``LogRank.Erasure.Core.force,
    ``LogRank.Erasure.Small.count,
    ``LogRank.Erasure.shatter,
    ``LogRank.Erasure.clean_side]),
  (``LogRank.Erasure.Core.traces, [
    ``LogRank.Erasure.Core.few_impossible,
    ``LogRank.Greedy.clean,
    ``LogRank.Erasure.Few.classify]),
  (``LogRank.Erasure.claim_iff_test, [
    ``LogRank.Erasure.Test.localize,
    ``LogRank.Erasure.Answer.offer,
    ``LogRank.Erasure.Respond.small,
    ``LogRank.Erasure.two_thirds,
    ``LogRank.Erasure.protocol,
    ``LogRank.Erasure.Core.forbidden,
    ``LogRank.Greedy.clean,
    ``LogRank.Erasure.answer_of_covers,
    ``LogRank.Erasure.exact_answer,
    ``LogRank.claim_iff_polyCost]),
  (``LogRank.Erasure.claim_iff_half, [
    ``LogRank.Erasure.WidthTest.localize,
    ``LogRank.Erasure.Fit.offer,
    ``LogRank.Erasure.fit_of_covers,
    ``LogRank.Erasure.protocol,
    ``LogRank.Erasure.Each.cost,
    ``LogRank.Erasure.clean_side,
    ``LogRank.Erasure.readout,
    ``LogRank.Erasure.independentAt,
    ``LogRank.Erasure.Menu.few,
    ``LogRank.freeMenu_zero_iff,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Spectrum.Budget.recover, [
    ``LogRank.Spectrum.frame,
    ``LogRank.Spectrum.contract,
    ``LogRank.Spectrum.Budget.trace,
    ``LogRank.Spectrum.Budget.weak,
    ``LogRank.Volume.lower,
    ``LogRank.Volume.measure,
    ``LogRank.Volume.least,
    ``LogRank.Volume.rank_mass,
    ``LogRank.Periods.orthonormal,
    ``LogRank.Volume.binet]),
  (``LogRank.Spectrum.escape, [
    ``LogRank.Spectrum.high,
    ``LogRank.Spectrum.Budget.recover,
    ``LogRank.Spectrum.lower_trace,
    ``LogRank.Spectrum.no_piece,
    ``LogRank.Spectrum.cheap_piece,
    ``LogRank.Blend.parameters,
    ``LogRank.Blend.Room.protocol,
    ``LogRank.Volume.clip]),
  (``LogRank.Spectrum.frequency, [
    ``LogRank.Spectrum.split_energy,
    ``LogRank.Spectrum.cap,
    ``LogRank.weighted_squared_det_bound,
    ``LogRank.Spectrum.size_lower,
    ``LogRank.Spectrum.physical]),
  (``LogRank.Spectrum.changed_depth, [
    ``LogRank.Spectrum.give_credit,
    ``LogRank.Spectrum.credit,
    ``LogRank.Signal.leaf_cost,
    ``LogRank.Spectrum.bound_scores,
    ``LogRank.Spectrum.validate,
    ``LogRank.Greedy.strip_of_edits]),
  (``LogRank.Spectrum.sandwich, [
    ``LogRank.Spectrum.Affordable.bound,
    ``LogRank.Spectrum.envelope_le,
    ``LogRank.Spectrum.changed_depth,
    ``LogRank.Erasure.core,
    ``LogRank.Erasure.Each.cost,
    ``LogRank.Greedy.clean]),
  (``LogRank.Spectrum.joint, [
    ``LogRank.Spectrum.tests,
    ``LogRank.Spectrum.costly,
    ``LogRank.Spectrum.changed_depth,
    ``LogRank.Spectrum.barrier,
    ``LogRank.Spectrum.escape,
    ``LogRank.Spectrum.High.actual,
    ``LogRank.Spectrum.Barrier.changed,
    ``LogRank.Spectrum.frequency,
    ``LogRank.Spectrum.edit_mass,
    ``LogRank.Erasure.Core.obstacle,
    ``LogRank.Erasure.Core.changed,
    ``LogRank.Erasure.two_thirds,
    ``LogRank.Erasure.independentAt,
    ``StructureCompetition.W_perturbation_bound,
    ``StructureCompetition.W_inf_perturbation_bound,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Abundant.Balanced.frequent, [
    ``LogRank.Abundant.common,
    ``LogRank.Abundant.short,
    ``LogRank.Abundant.tilted,
    ``LogRank.Abundant.thin,
    ``LogRank.Abundant.rare,
    ``LogRank.Abundant.lost,
    ``LogRank.Abundant.prune,
    ``LogRank.Abundant.trace_bound,
    ``LogRank.Abundant.restrict_tag,
    ``LogRank.Abundant.mass,
    ``LogRank.Abundant.Balanced.window,
    ``LogRank.Abundant.Balanced.run,
    ``LogRank.Abundant.Balanced.split,
    ``LogRank.Abundant.Balanced.few,
    ``LogRank.Abundant.Narrow.step,
    ``LogRank.Abundant.first,
    ``LogRank.Abundant.half,
    ``LogRank.Abundant.survival_pow,
    ``LogRank.Abundant.decay_pow])]

private def checkList23 : List (Name × List Name) := [
  (``LogRank.Abundant.Balanced.survives, [
    ``LogRank.Abundant.Balanced.frequent,
    ``LogRank.Abundant.Balanced.no_menu,
    ``LogRank.Abundant.Balanced.colour,
    ``LogRank.Abundant.heavy,
    ``LogRank.Abundant.Thick.copies,
    ``LogRank.Erasure.maximal_of_forbidden,
    ``LogRank.Erasure.independentAt,
    ``StructureCompetition.W_perturbation_bound,
    ``StructureCompetition.W_inf_perturbation_bound]),
  (``LogRank.Abundant.Even.interactive, [
    ``LogRank.Abundant.Even.score,
    ``LogRank.Abundant.Even.rect,
    ``LogRank.Signal.leaf_cost,
    ``LogRank.Spectrum.credit,
    ``LogRank.Spectrum.weight_sum]),
  (``LogRank.Abundant.Limits.square, [
    ``LogRank.Abundant.scale_upper,
    ``LogRank.Abundant.edit_rate,
    ``LogRank.Abundant.lower_error]),
  (``LogRank.Abundant.persistent, [
    ``LogRank.Abundant.robust,
    ``LogRank.Abundant.boosted,
    ``LogRank.Abundant.budget,
    ``LogRank.Abundant.amplify,
    ``LogRank.Abundant.no_patch,
    ``LogRank.Abundant.floor_error,
    ``LogRank.SparsePhase.finish,
    ``LogRank.Greedy.strip_of_edits,
    ``LogRank.Abundant.Spread.limits,
    ``LogRank.Abundant.Spread.balance,
    ``LogRank.Abundant.Spread.even,
    ``LogRank.Abundant.Limits.square,
    ``LogRank.Abundant.Even.interactive,
    ``LogRank.Abundant.Balanced.survives,
    ``LogRank.Erasure.core,
    ``LogRank.Spectrum.tests,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.W_perturbation_bound]),
  (``LogRank.Cascade.exact_of_edits, [
    ``LogRank.Cascade.tune,
    ``LogRank.Cascade.round,
    ``LogRank.Cascade.bound,
    ``LogRank.Cascade.fallback,
    ``LogRank.Cascade.far,
    ``LogRank.Cascade.persistent,
    ``LogRank.Cascade.uniform,
    ``LogRank.Cascade.witness,
    ``LogRank.Cascade.protocol,
    ``LogRank.Cascade.steps,
    ``LogRank.Cascade.accounting,
    ``LogRank.Cascade.Level.halve,
    ``LogRank.Abundant.Even.interactive,
    ``LogRank.SparsePhase.finish]),
  (``LogRank.DualBand.frontier, [
    ``LogRank.DualBand.endpoint,
    ``LogRank.DualBand.middle,
    ``LogRank.DualBand.Region.lower,
    ``LogRank.DualBand.asymmetric,
    ``LogRank.DualBand.pair,
    ``LogRank.DualBand.mixed,
    ``LogRank.DualBand.vertices,
    ``LogRank.DualBand.adjust]),
  (``LogRank.DualBand.Complete.quarter, [
    ``LogRank.DualBand.spare,
    ``LogRank.DualBand.normal_kill,
    ``LogRank.DualBand.quarter,
    ``LogRank.DualBand.restrict_lower]),
  (``LogRank.DualBand.values, [
    ``LogRank.DualBand.two_le,
    ``LogRank.DualBand.middle,
    ``LogRank.DualBand.Complete.sixth,
    ``LogRank.DualBand.three,
    ``LogRank.DualBand.Complete.one,
    ``LogRank.DualBand.Complete.quarter,
    ``LogRank.freeMenu_adaptive]),
  (``LogRank.Cascade.both, [
    ``LogRank.Cascade.persistent,
    ``LogRank.Cascade.hard,
    ``LogRank.Cascade.far,
    ``LogRank.DualBand.common,
    ``LogRank.DualBand.report,
    ``LogRank.DualBand.values,
    ``LogRank.Abundant.Balanced.survives,
    ``StructureCompetition.W_le_menuErr,
    ``StructureCompetition.W_perturbation_bound,
    ``LogRank.Cascade.steps]),
  (``LogRank.Tuned.uniform, [
    ``LogRank.Tuned.capacities,
    ``LogRank.Tuned.discrete,
    ``LogRank.Tuned.choose,
    ``LogRank.Tuned.window,
    ``LogRank.Tuned.room,
    ``LogRank.Tuned.active,
    ``LogRank.Tuned.round,
    ``LogRank.Tuned.reserve,
    ``LogRank.Tuned.pieces,
    ``LogRank.Tuned.trace,
    ``LogRank.Volume.rank_mass,
    ``LogRank.Volume.clip,
    ``LogRank.Volume.Each.cost,
    ``LogRank.Tuned.program,
    ``LogRank.Tuned.sample_fit,
    ``LogRank.Tuned.sample,
    ``LogRank.Tuned.mask_bound,
    ``LogRank.Tuned.retention,
    ``LogRank.Tuned.grid_price,
    ``LogRank.Tuned.screen,
    ``LogRank.Blend.Room.enough,
    ``LogRank.Blend.iterate_split,
    ``LogRank.Blend.advance_split,
    ``LogRank.Blend.passes_rank,
    ``LogRank.Grade.recover,
    ``LogRank.Grade.inverse_cube,
    ``LogRank.Angle.sparse_protocol,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.TraceCover.claim_iff, [
    ``LogRank.TraceCover.local_of_rich,
    ``LogRank.TraceCover.local_protocol,
    ``LogRank.TraceCover.Local.fits,
    ``LogRank.TraceCover.Test.small,
    ``LogRank.TraceCover.Kraft.small,
    ``LogRank.TraceCover.Kraft.trace,
    ``LogRank.TraceCover.Kraft.tail,
    ``LogRank.TraceCover.moment,
    ``LogRank.TraceCover.series,
    ``LogRank.TraceCover.Kraft.rank,
    ``LogRank.TraceCover.Kraft.count,
    ``LogRank.TraceCover.Near.small,
    ``LogRank.TraceCover.small_of_loss,
    ``LogRank.TraceCover.increase,
    ``LogRank.TraceCover.remainder,
    ``LogRank.TraceCover.best,
    ``LogRank.TraceCover.ramsey,
    ``LogRank.TraceCover.square,
    ``LogRank.TraceCover.marked,
    ``LogRank.TraceCover.vc,
    ``LogRank.TraceCover.nearby,
    ``LogRank.TraceCover.event_bound,
    ``LogRank.Angle.word_loss,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.TraceCover.robust, [
    ``LogRank.Cascade.persistent,
    ``LogRank.Abundant.Balanced.survives,
    ``LogRank.TraceCover.reserve,
    ``LogRank.TraceCover.read_cost,
    ``LogRank.TraceCover.expensive,
    ``LogRank.TraceCover.escape,
    ``LogRank.TraceCover.fail_rate,
    ``LogRank.TraceCover.too_few,
    ``LogRank.TraceCover.side,
    ``LogRank.TraceCover.half,
    ``LogRank.TraceCover.nearby,
    ``LogRank.TraceCover.Near.small,
    ``LogRank.TraceCover.Kraft.small]),
  (``LogRank.StatePick.uniform, [
    ``LogRank.StatePick.discrete,
    ``LogRank.StatePick.pieces,
    ``LogRank.StatePick.compute,
    ``LogRank.StatePick.run,
    ``LogRank.StatePick.ready,
    ``LogRank.StatePick.terminal,
    ``LogRank.StatePick.every_row,
    ``LogRank.StatePick.masks,
    ``LogRank.StatePick.gaussian,
    ``LogRank.StatePick.of_kernel,
    ``LogRank.StatePick.gram,
    ``LogRank.StatePick.from_local,
    ``LogRank.StatePick.from_pair,
    ``LogRank.StatePick.light_pair,
    ``LogRank.StatePick.protocol,
    ``LogRank.StatePick.excludes,
    ``LogRank.StatePick.conflict,
    ``LogRank.StatePick.Chosen.compare,
    ``LogRank.StatePick.Chosen.stable,
    ``LogRank.StatePick.avg_cut,
    ``LogRank.StatePick.View.mixture,
    ``LogRank.StatePick.View.gap,
    ``LogRank.StatePick.root_log,
    ``LogRank.StatePick.pick,
    ``LogRank.StatePick.View.lower,
    ``LogRank.Angle.separates_iff,
    ``LogRank.Angle.nuclear_charge,
    ``LogRank.Angle.projector_rank,
    ``LogRank.Cascade.witness,
    ``LogRank.Cascade.uniform,
    ``LogRank.Volume.clip,
    ``LogRank.Blend.iterate_split,
    ``LogRank.Grade.inverse_cube,
    ``LogRank.Tuned.choose,
    ``LogRank.StatePick.fallback]),
  (``LogRank.ColumnCost.claim_iff_paired, [
    ``LogRank.ColumnCost.paired_of_claim,
    ``LogRank.ColumnCost.two_of_short,
    ``LogRank.ColumnCost.rectangle,
    ``LogRank.ColumnCost.of_paired,
    ``LogRank.ColumnCost.from_pairing,
    ``LogRank.ColumnCost.pair_table,
    ``LogRank.ColumnCost.signed_rank,
    ``LogRank.ColumnCost.gate_rank,
    ``LogRank.ColumnCost.claim_of_criterion,
    ``LogRank.ColumnCost.run,
    ``LogRank.ColumnCost.protocol,
    ``LogRank.ColumnCost.obstruction_both,
    ``LogRank.ColumnCost.excludes,
    ``LogRank.ColumnCost.book,
    ``LogRank.ColumnCost.replace,
    ``LogRank.ColumnCost.rows_of_density,
    ``LogRank.ColumnCost.obstruction,
    ``LogRank.ColumnCost.kept_rank,
    ``LogRank.ColumnCost.compress,
    ``LogRank.ColumnCost.cut,
    ``LogRank.ColumnCost.count_loss,
    ``LogRank.ColumnCost.clash,
    ``LogRank.ColumnCost.few,
    ``LogRank.ColumnCost.trim,
    ``LogRank.ColumnCost.trial,
    ``LogRank.StatePick.from_pair,
    ``LogRank.StatePick.choose_set,
    ``LogRank.StatePick.Chosen.compare,
    ``LogRank.Cascade.witness,
    ``LogRank.Cascade.uniform,
    ``LogRank.claim_iff_polyCost]),
  (``LogRank.ColumnCost.claim_iff, [
    ``LogRank.ColumnCost.claim_of_criterion,
    ``LogRank.ColumnCost.from_pairing,
    ``LogRank.ColumnCost.obstruction_both,
    ``LogRank.ColumnCost.pay,
    ``LogRank.ColumnCost.bill]),
  (``LogRank.ProductRate.claim_iff, [
    ``LogRank.ProductRate.of_claim,
    ``LogRank.ProductRate.of_short,
    ``LogRank.ProductRate.of_constant,
    ``LogRank.ProductRate.claim_of,
    ``LogRank.ProductRate.estimated,
    ``LogRank.ProductRate.local_cost,
    ``LogRank.ProductRate.persist,
    ``LogRank.ProductRate.Cheap.restrict,
    ``LogRank.ProductRate.excludes,
    ``LogRank.JointPick.force,
    ``LogRank.claim_iff_polyCost]),
  (``LogRank.ProductRate.protocol, [
    ``LogRank.ProductRate.Cheap.restrict,
    ``LogRank.JointPick.adversary,
    ``LogRank.Cascade.witness,
    ``LogRank.Cascade.uniform,
    ``LogRank.JointPick.force,
    ``LogRank.JointPick.choose_pair,
    ``LogRank.JointPick.keep,
    ``LogRank.JointPick.Best.floor,
    ``LogRank.JointPick.Best.tracks,
    ``LogRank.JointPick.tangent,
    ``LogRank.JointPick.Tilts.tracks,
    ``LogRank.JointPick.Tilts.stable,
    ``LogRank.StatePick.avg_cut,
    ``LogRank.StatePick.View.mixture,
    ``LogRank.JointPick.read_diff,
    ``LogRank.ProductRate.excludes,
    ``LogRank.ProductRate.prepared,
    ``LogRank.ProductRate.cases_density,
    ``LogRank.ProductRate.too_small,
    ``LogRank.ProductRate.collision,
    ``LogRank.ProductRate.strict,
    ``LogRank.ProductRate.Parameters.sparse,
    ``LogRank.ProductRate.Parameters.dense,
    ``LogRank.PairBand.retain,
    ``LogRank.PairBand.Spectrum.middle,
    ``LogRank.PairBand.Spectrum.recover,
    ``LogRank.PairBand.Band.restrict,
    ``LogRank.PairBand.clip,
    ``LogRank.PairBlock.Lift.colors,
    ``LogRank.PairBlock.Lift.estimate,
    ``LogRank.PairBlock.recover,
    ``LogRank.PairBlock.cost,
    ``LogRank.PairBlock.bound,
    ``LogRank.PairBlock.fourth_eq,
    ``LogRank.PairBlock.interpolation,
    ``LogRank.PairCut.lower,
    ``LogRank.PairCut.after,
    ``LogRank.PairCut.Cuts.total,
    ``LogRank.PairLaw.Surface.rare,
    ``LogRank.PairLaw.Surface.meet,
    ``LogRank.PairLaw.Surface.correlation,
    ``LogRank.PairLaw.deviation,
    ``LogRank.PairEstimate.sparse,
    ``LogRank.PairEstimate.sparse_cell,
    ``LogRank.PairEstimate.fee_sum,
    ``LogRank.PairEstimate.dense,
    ``LogRank.PairEstimate.centering,
    ``LogRank.PairMoment.sparse,
    ``LogRank.PairMoment.exchange,
    ``LogRank.PairMoment.signed,
    ``LogRank.PairBand.Band.signed,
    ``LogRank.PairBand.Band.weighted,
    ``LogRank.PairLaw.weight]),
  (``LogRank.ProductRate.persist, [
    ``LogRank.JointPick.force,
    ``LogRank.ProductRate.excludes,
    ``LogRank.ProductRate.cases_density]),
  (``LogRank.RootTable.claim_iff, [
    ``LogRank.RootTable.of_claim,
    ``LogRank.RootTable.of_short,
    ``LogRank.RootTable.monochrome,
    ``LogRank.RootTable.Realizes.probe,
    ``LogRank.RootTable.claim_of,
    ``LogRank.RootTable.threshold_le,
    ``LogRank.RootTable.persistent,
    ``LogRank.RootTable.side,
    ``LogRank.Cascade.witness,
    ``LogRank.Cascade.uniform,
    ``LogRank.ColumnCost.excludes,
    ``LogRank.RootTable.panel,
    ``LogRank.RootTable.Candidate.barrier,
    ``LogRank.RootTable.Candidate.blocks,
    ``LogRank.RootTable.Candidate.rigid,
    ``LogRank.RootTable.window,
    ``LogRank.RootTable.Realizes.finish,
    ``LogRank.RootSelect.move_level,
    ``LogRank.RootSelect.follow,
    ``LogRank.RootSelect.rows_recovery,
    ``LogRank.RootSelect.compare,
    ``LogRank.RootSelect.Good.compare,
    ``LogRank.RootSelect.Good.stable,
    ``LogRank.RootSelect.cut,
    ``LogRank.RootSelect.weighted,
    ``LogRank.RootSelect.optimizer,
    ``LogRank.RootSelect.aligned,
    ``LogRank.RootPrice.decrease,
    ``LogRank.RootPrice.shrink,
    ``LogRank.RootPrice.drops,
    ``LogRank.RootPrice.transfer,
    ``LogRank.RootPrice.interpolation,
    ``LogRank.RootPrice.dual,
    ``LogRank.RootPrice.Weaker.second_le,
    ``LogRank.claim_iff_polyCost]),
  (``LogRank.RootTable.protocol, [
    ``LogRank.ColumnCost.run,
    ``LogRank.RootTable.obstruction,
    ``LogRank.RootTable.panel,
    ``LogRank.RootTable.Realizes.finish,
    ``LogRank.RootTable.Candidate.barrier,
    ``LogRank.RootPrice.decrease]),
  (``LogRank.RootPrice.cost_floor, [
    ``LogRank.RootPrice.decrease,
    ``LogRank.RootPrice.Aligned.test,
    ``LogRank.RootPrice.slope]),
  (``LogRank.RootSelect.select, [
    ``LogRank.RootSelect.choose,
    ``LogRank.RootSelect.follow,
    ``LogRank.RootSelect.compare,
    ``LogRank.RootSelect.project,
    ``LogRank.RootPrice.decrease]),
  (``LogRank.RootTable.Persistent.cost, [
    ``LogRank.RootTable.of_short,
    ``LogRank.RootTable.monochrome]),
  (``LogRank.BlockFourth.claim_iff, [
    ``LogRank.BlockFourth.of_claim,
    ``LogRank.BlockFourth.claim_of,
    ``LogRank.BlockFourth.local_of_short,
    ``LogRank.BlockFourth.constant,
    ``LogRank.BlockFourth.cost,
    ``LogRank.BlockFourth.local_excludes,
    ``LogRank.BlockFourth.persistent,
    ``LogRank.BlockComm.bound_le,
    ``LogRank.BlockComm.Available.small,
    ``LogRank.ColumnCost.excludes,
    ``LogRank.Cascade.witness,
    ``LogRank.Cascade.uniform,
    ``LogRank.BlockFourth.Witness.pass,
    ``LogRank.BlockFourth.Fourth.fits,
    ``LogRank.BlockFourth.Fourth.low,
    ``LogRank.BlockFourth.estimate,
    ``LogRank.BlockFourth.dual,
    ``LogRank.BlockFourth.residual_rank,
    ``LogRank.BlockFourth.rewrite_form,
    ``LogRank.PairMoment.cs_avg,
    ``LogRank.BlockMoment.Chart.solve,
    ``LogRank.BlockMoment.Chart.split,
    ``LogRank.BlockMoment.Chart.difference,
    ``LogRank.BlockMoment.Low.cost,
    ``LogRank.BlockMoment.Chart.expands,
    ``LogRank.BlockMoment.interchange,
    ``LogRank.BlockMoment.projection,
    ``LogRank.BlockMoment.polar,
    ``LogRank.BlockTilt.copies,
    ``LogRank.BlockTilt.Copies.more,
    ``LogRank.BlockTilt.Copies.gain,
    ``LogRank.BlockTilt.Gain.place_dot,
    ``LogRank.BlockTilt.Gain.place_sq,
    ``LogRank.BlockQuad.make,
    ``LogRank.BlockQuad.Data.more,
    ``LogRank.BlockQuad.Price.sum,
    ``LogRank.BlockQuad.Upper.next,
    ``LogRank.BlockComm.columns,
    ``LogRank.BlockComm.mark,
    ``LogRank.BlockComm.Available.pay,
    ``LogRank.claim_iff_polyCost]),
  (``LogRank.BlockFourth.protocol, [
    ``LogRank.BlockMoment.protocol,
    ``LogRank.BlockComm.protocol,
    ``LogRank.ColumnCost.protocol,
    ``LogRank.BlockFourth.Witness.pass,
    ``LogRank.BlockFourth.Fourth.fits,
    ``LogRank.BlockFourth.Fourth.low,
    ``LogRank.BlockFourth.estimate,
    ``LogRank.BlockFourth.dual,
    ``LogRank.BlockFourth.residual_rank,
    ``LogRank.BlockFourth.rewrite_form,
    ``LogRank.PairMoment.cs_avg,
    ``LogRank.BlockMoment.Chart.solve,
    ``LogRank.BlockMoment.Chart.split,
    ``LogRank.BlockMoment.Chart.difference,
    ``LogRank.BlockMoment.Low.cost,
    ``LogRank.BlockMoment.Chart.expands,
    ``LogRank.BlockMoment.interchange,
    ``LogRank.BlockMoment.projection,
    ``LogRank.BlockMoment.polar,
    ``LogRank.BlockTilt.copies,
    ``LogRank.BlockTilt.Copies.more,
    ``LogRank.BlockTilt.Copies.gain,
    ``LogRank.BlockTilt.Gain.place_dot,
    ``LogRank.BlockTilt.Gain.place_sq,
    ``LogRank.BlockQuad.make,
    ``LogRank.BlockQuad.Data.more,
    ``LogRank.BlockQuad.Price.sum,
    ``LogRank.BlockQuad.Upper.next,
    ``LogRank.BlockComm.columns,
    ``LogRank.BlockComm.mark,
    ``LogRank.BlockComm.Available.pay]),
  (``LogRank.BlockFourth.Critical.moments, [
    ``LogRank.BlockFourth.Critical.few,
    ``LogRank.BlockFourth.Critical.tail,
    ``LogRank.BlockMoment.coordinates,
    ``LogRank.Periods.orthonormal,
    ``LogRank.Paths.signed_rank,
    ``LogRank.BlockMoment.Chart.solve,
    ``LogRank.BlockFourth.Fourth.fits]),
  (``LogRank.BlockLimit.separation, [
    ``LogRank.BlockLimit.excluded,
    ``LogRank.BlockLimit.high,
    ``LogRank.BlockLimit.short,
    ``LogRank.BlockLimit.quadratic,
    ``LogRank.BlockLimit.frame,
    ``LogRank.BlockLimit.equidistant,
    ``LogRank.BlockLimit.pull,
    ``LogRank.RootPrice.quadratic,
    ``LogRank.computes_direct]),
  (``LogRank.BlockComm.protocol, [
    ``LogRank.ColumnCost.protocol,
    ``LogRank.BlockTilt.copies,
    ``LogRank.BlockTilt.Copies.more,
    ``LogRank.BlockTilt.Copies.gain,
    ``LogRank.BlockTilt.Gain.place_dot,
    ``LogRank.BlockTilt.Gain.place_sq,
    ``LogRank.BlockQuad.make,
    ``LogRank.BlockQuad.Data.more,
    ``LogRank.BlockQuad.Price.sum,
    ``LogRank.BlockQuad.Upper.next,
    ``LogRank.BlockComm.columns,
    ``LogRank.BlockComm.mark,
    ``LogRank.BlockComm.Available.pay]),
  (``LogRank.BlockMoment.protocol, [
    ``LogRank.BlockComm.protocol,
    ``LogRank.BlockMoment.Chart.solve,
    ``LogRank.BlockMoment.Chart.split,
    ``LogRank.BlockMoment.Chart.difference,
    ``LogRank.BlockMoment.Low.cost,
    ``LogRank.BlockMoment.Chart.expands,
    ``LogRank.BlockMoment.interchange,
    ``LogRank.BlockMoment.projection,
    ``LogRank.BlockMoment.polar]),
  (``LogRank.BlockFourth.cost, [
    ``LogRank.BlockFourth.local_excludes,
    ``LogRank.BlockFourth.persistent,
    ``LogRank.BlockFourth.critical,
    ``LogRank.BlockComm.bound_le]),
  (``LogRank.SwapDual.claim_iff, [
    ``LogRank.SwapDual.of_claim,
    ``LogRank.SwapDual.claim_of,
    ``LogRank.SwapDual.short,
    ``LogRank.SwapDual.from_class,
    ``LogRank.SwapDual.gate_read,
    ``LogRank.SwapDual.gate_cost,
    ``LogRank.SwapDual.all_iff,
    ``LogRank.SwapDual.good_iff,
    ``LogRank.SwapDual.cost,
    ``LogRank.SwapDual.persistent,
    ``LogRank.SwapDual.critical,
    ``LogRank.SwapDual.Bound.ready,
    ``LogRank.SwapDual.Bound.build,
    ``LogRank.SwapDual.extend_nuclear,
    ``LogRank.SwapDual.coeff_read,
    ``LogRank.SwapDual.coeff_bound,
    ``LogRank.SwapDual.blocks_read,
    ``LogRank.SwapDual.blocks_sum,
    ``LogRank.SwapDual.bound_iff,
    ``LogRank.SwapDual.bound_of,
    ``LogRank.SwapDual.Budget_pair,
    ``LogRank.SwapDual.Budget_mul,
    ``LogRank.SwapDual.Bound.amplified,
    ``LogRank.SwapDual.flip,
    ``LogRank.SwapDual.nuc_mul,
    ``LogRank.SwapDual.polar_repeat,
    ``LogRank.SwapDual.pay_rotate,
    ``LogRank.SwapDual.get_rotate,
    ``LogRank.BlockTilt.copies,
    ``LogRank.BlockTilt.Copies.gain,
    ``LogRank.BlockTilt.Gain.place_dot,
    ``LogRank.BlockTilt.Gain.place_sq,
    ``LogRank.SwapBasis.build,
    ``LogRank.SwapBasis.Record.more,
    ``LogRank.SwapBasis.Reads.center,
    ``LogRank.SwapBasis.Budget.next,
    ``LogRank.SwapBasis.Budget.finish,
    ``LogRank.SwapBasis.Budget.sum,
    ``LogRank.SwapBasis.marked,
    ``LogRank.SwapBasis.good_columns,
    ``LogRank.SwapBasis.Pass.pay,
    ``LogRank.BlockComm.portfolio,
    ``LogRank.BlockMoment.coordinates,
    ``LogRank.ColumnCost.excludes,
    ``LogRank.Cascade.witness,
    ``LogRank.Cascade.uniform,
    ``LogRank.claim_iff_polyCost]),
  (``LogRank.SwapBasis.protocol, [
    ``LogRank.BlockTilt.copies,
    ``LogRank.BlockTilt.Copies.gain,
    ``LogRank.BlockTilt.Gain.place_dot,
    ``LogRank.BlockTilt.Gain.place_sq,
    ``LogRank.SwapBasis.build,
    ``LogRank.SwapBasis.Record.more,
    ``LogRank.SwapBasis.Reads.center,
    ``LogRank.SwapBasis.Budget.next,
    ``LogRank.SwapBasis.Budget.finish,
    ``LogRank.SwapBasis.Budget.sum,
    ``LogRank.SwapBasis.marked,
    ``LogRank.SwapBasis.good_columns,
    ``LogRank.SwapBasis.Pass.pay,
    ``LogRank.BlockComm.portfolio,
    ``LogRank.ColumnCost.protocol])]

private def checkList24 : List (Name × List Name) := [
  (``LogRank.SwapBasis.Paired.solve, [
    ``LogRank.SwapBasis.Paired.matches,
    ``LogRank.SwapBasis.Control.budget,
    ``LogRank.SwapBasis.Matches.reads,
    ``LogRank.SwapBasis.contract,
    ``LogRank.SwapBasis.Reads.center]),
  (``LogRank.SwapDual.all_iff, [
    ``LogRank.SwapDual.Bound.ready,
    ``LogRank.SwapDual.Bound.build,
    ``LogRank.SwapDual.extend_nuclear,
    ``LogRank.SwapDual.coeff_read,
    ``LogRank.SwapDual.coeff_bound,
    ``LogRank.SwapDual.blocks_read,
    ``LogRank.SwapDual.blocks_sum,
    ``LogRank.SwapDual.bound_iff,
    ``LogRank.SwapDual.bound_of,
    ``LogRank.SwapDual.Budget_pair,
    ``LogRank.SwapDual.Budget_mul,
    ``LogRank.SwapDual.Bound.amplified,
    ``LogRank.SwapDual.flip,
    ``LogRank.SwapDual.nuc_mul,
    ``LogRank.SwapDual.polar_repeat,
    ``LogRank.SwapDual.pay_rotate,
    ``LogRank.SwapDual.get_rotate]),
  (``LogRank.SwapSignal.outside, [
    ``LogRank.SwapDual.Critical.signed,
    ``LogRank.SwapDual.Critical.few,
    ``LogRank.SwapDual.bound_iff,
    ``LogRank.SwapDual.Bound.ready,
    ``LogRank.SwapDual.Bound.build,
    ``LogRank.SwapDual.extend_nuclear,
    ``LogRank.SwapDual.coeff_read,
    ``LogRank.SwapDual.coeff_bound,
    ``LogRank.SwapDual.blocks_read,
    ``LogRank.SwapDual.blocks_sum,
    ``LogRank.SwapSignal.orient,
    ``LogRank.SwapSignal.positive,
    ``LogRank.SwapSignal.rotated,
    ``LogRank.SwapDual.nuc_mul]),
  (``LogRank.SwapSignal.Certificate.large, [
    ``LogRank.SwapSignal.Certificate.excludes,
    ``LogRank.SwapSignal.series_pair,
    ``LogRank.SwapSignal.column,
    ``LogRank.SwapSignal.SmallMap.bound,
    ``LogRank.SwapSignal.positive_trace,
    ``LogRank.Angle.sign_square]),
  (``LogRank.Weave.uniform, [
    ``LogRank.Weave.integer_room,
    ``LogRank.Weave.match_budget,
    ``LogRank.Weave.width,
    ``LogRank.Weave.power_norm,
    ``LogRank.Weave.whole,
    ``LogRank.Weave.pair_chart,
    ``LogRank.RankDesign.chart_tight,
    ``LogRank.RankDesign.optimal,
    ``LogRank.RankDesign.leverage,
    ``LogRank.RankDesign.update,
    ``LogRank.BlockMoment.coordinates,
    ``LogRank.Weave.power_rank,
    ``LogRank.Weave.UnitPair.any,
    ``LogRank.Weave.remask,
    ``LogRank.Weave.dilate,
    ``LogRank.Weave.UnitPair.low,
    ``LogRank.Weave.Aligned.lift,
    ``LogRank.Weave.root_pair,
    ``LogRank.Weave.UnitPair.aligned,
    ``LogRank.Weave.UnitPair.crossed,
    ``LogRank.Weave.UnitPair.first_sq,
    ``LogRank.Weave.UnitPair.last_sq,
    ``LogRank.Weave.packet_dot,
    ``LogRank.Weave.layer_size,
    ``LogRank.Weave.word_dot,
    ``LogRank.Weave.packet_bound,
    ``LogRank.Weave.UnitPair.term,
    ``LogRank.Weave.alternate,
    ``LogRank.Weave.identity,
    ``LogRank.Weave.pay_tail,
    ``LogRank.Weave.payment,
    ``LogRank.Weave.Aligned.turn,
    ``LogRank.Weave.Aligned.scale,
    ``LogRank.Weave.Aligned.sum,
    ``LogRank.Weave.Aligned.swap,
    ``LogRank.Weave.Aligned.neg,
    ``LogRank.Weave.Aligned.add,
    ``LogRank.Weave.power_dot,
    ``LogRank.Angle.sign_square]),
  (``LogRank.PhaseGram.rank_finite, [
    ``LogRank.PhaseGram.rank_separable,
    ``LogRank.RankDesign.chart_tight,
    ``LogRank.RankDesign.optimal,
    ``LogRank.PhaseGram.signedWave_sep,
    ``LogRank.PhaseGram.signed_sep_of_le,
    ``LogRank.PhaseGram.Separable.finite_bound,
    ``LogRank.PhaseGram.Separable.in_hull,
    ``LogRank.PhaseGram.transposeSecond_direct,
    ``LogRank.PhaseGram.crossed_eq_phase,
    ``LogRank.PhaseGram.signed_phase,
    ``LogRank.PhaseGram.phase_sep_of_le,
    ``LogRank.PhaseGram.phase_more_sep,
    ``LogRank.PhaseGram.phase_sep,
    ``LogRank.PhaseGram.sum_direction,
    ``LogRank.PhaseGram.exp_sum_sep,
    ``LogRank.PhaseGram.direction_sep,
    ``LogRank.PhaseGram.separable_of_tendsto,
    ``LogRank.PhaseGram.quadratic_exp_limit,
    ``LogRank.PhaseGram.stepMatrix_sep,
    ``LogRank.PhaseGram.four_products,
    ``LogRank.PhaseGram.Separable.transposeSecond,
    ``LogRank.PhaseGram.Separable.hadamard]),
  (``LogRank.Weave.whole, [
    ``LogRank.Weave.pair_chart,
    ``LogRank.RankDesign.chart_tight,
    ``LogRank.RankDesign.optimal,
    ``LogRank.RankDesign.leverage,
    ``LogRank.RankDesign.update,
    ``LogRank.BlockMoment.coordinates,
    ``LogRank.Weave.power_rank,
    ``LogRank.Weave.UnitPair.any,
    ``LogRank.Weave.remask,
    ``LogRank.Weave.dilate,
    ``LogRank.Weave.UnitPair.low,
    ``LogRank.Weave.Aligned.lift,
    ``LogRank.Weave.root_pair,
    ``LogRank.Weave.UnitPair.aligned,
    ``LogRank.Weave.UnitPair.crossed,
    ``LogRank.Weave.UnitPair.first_sq,
    ``LogRank.Weave.UnitPair.last_sq,
    ``LogRank.Weave.packet_dot,
    ``LogRank.Weave.layer_size,
    ``LogRank.Weave.word_dot,
    ``LogRank.Weave.packet_bound,
    ``LogRank.Weave.UnitPair.term,
    ``LogRank.Weave.alternate,
    ``LogRank.Weave.identity,
    ``LogRank.Weave.pay_tail,
    ``LogRank.Weave.payment,
    ``LogRank.Weave.Aligned.turn,
    ``LogRank.Weave.Aligned.scale,
    ``LogRank.Weave.Aligned.sum,
    ``LogRank.Weave.Aligned.swap,
    ``LogRank.Weave.Aligned.neg,
    ``LogRank.Weave.Aligned.add,
    ``LogRank.Weave.power_dot,
    ``LogRank.Angle.sign_square]),
  (``LogRank.PhaseGram.rank_separable, [
    ``LogRank.RankDesign.chart_tight,
    ``LogRank.RankDesign.optimal,
    ``LogRank.PhaseGram.signedWave_sep,
    ``LogRank.PhaseGram.signed_sep_of_le,
    ``LogRank.PhaseGram.Separable.in_hull,
    ``LogRank.PhaseGram.crossed_eq_phase,
    ``LogRank.PhaseGram.signed_phase,
    ``LogRank.PhaseGram.phase_sep_of_le,
    ``LogRank.PhaseGram.phase_more_sep,
    ``LogRank.PhaseGram.phase_sep,
    ``LogRank.PhaseGram.sum_direction,
    ``LogRank.PhaseGram.exp_sum_sep,
    ``LogRank.PhaseGram.direction_sep,
    ``LogRank.PhaseGram.separable_of_tendsto,
    ``LogRank.PhaseGram.quadratic_exp_limit,
    ``LogRank.PhaseGram.stepMatrix_sep,
    ``LogRank.PhaseGram.four_products,
    ``LogRank.PhaseGram.Separable.transposeSecond,
    ``LogRank.PhaseGram.Separable.hadamard]),
  (``LogRank.SlotMix.sharp, [
    ``LogRank.SlotMix.worst,
    ``LogRank.Weave.uniform,
    ``LogRank.Weave.whole,
    ``LogRank.Weave.UnitPair.aligned,
    ``LogRank.RankDesign.chart_tight,
    ``LogRank.SlotMix.interval,
    ``LogRank.SlotMix.at_cap,
    ``LogRank.SlotMix.height_limit,
    ``LogRank.SlotMix.size_bound,
    ``LogRank.SlotMix.hard,
    ``LogRank.SlotMix.lower,
    ``LogRank.SlotMix.located,
    ``LogRank.SlotMix.price,
    ``LogRank.SlotMix.purchase,
    ``LogRank.SlotMix.distance,
    ``LogRank.SlotMix.left_cost,
    ``LogRank.SlotMix.right_cost,
    ``LogRank.SlotMix.cross,
    ``LogRank.SlotMix.Family.pair,
    ``LogRank.SlotMix.Family.pick,
    ``LogRank.SlotMix.Family.small,
    ``LogRank.SlotMix.deviation_eq,
    ``LogRank.SlotMix.dev_entry,
    ``LogRank.SlotMix.enough,
    ``LogRank.SlotMix.log_scale,
    ``LogRank.SlotMix.scale_le,
    ``LogRank.SlotMix.family_a,
    ``LogRank.SlotMix.family_b,
    ``LogRank.SlotMove.pair_of,
    ``LogRank.SlotLetters.signal,
    ``LogRank.SlotBases.a_orthogonal,
    ``LogRank.SlotBases.b_orthogonal,
    ``LogRank.SlotBases.a_unbiased,
    ``LogRank.SlotBases.b_unbiased,
    ``LogRank.SlotBases.cross_unbiased,
    ``LogRank.SlotFidelity.fidelity,
    ``LogRank.SlotFidelity.fidelity_mass,
    ``LogRank.SlotFidelity.root_pair,
    ``LogRank.SlotFidelity.powers_stormer,
    ``LogRank.SlotFidelity.nuclear_tensor,
    ``LogRank.SlotVariance.price,
    ``LogRank.SlotVariance.gram_mass,
    ``LogRank.SlotVariance.sum_identity,
    ``LogRank.SlotVariance.bound,
    ``LogRank.SlotVariance.centered_gram,
    ``LogRank.SlotPerturb.bound,
    ``LogRank.SlotPerturb.local_bound,
    ``LogRank.SlotSmooth.bound,
    ``LogRank.SlotSmooth.select,
    ``LogRank.SlotSmooth.advance,
    ``LogRank.SlotSmooth.average,
    ``LogRank.SlotSmooth.price,
    ``LogRank.SlotSmooth.smooth_control,
    ``LogRank.SlotSmooth.smooth_mass,
    ``LogRank.SlotSmooth.control,
    ``LogRank.SlotSmooth.scalar,
    ``LogRank.SlotEntropy.refresh,
    ``LogRank.StatePick.View.lower,
    ``LogRank.SlotMix.protocol,
    ``LogRank.SlotMix.letters_rank,
    ``LogRank.SlotLetters.comm_le,
    ``LogRank.SlotTable.computes,
    ``LogRank.SlotMix.rank_limit,
    ``LogRank.SlotLetters.rank_le,
    ``LogRank.SlotLetters.signed_rank,
    ``LogRank.Weave.match_budget]),
  (``LogRank.SlotMix.separate, [
    ``LogRank.SlotMix.every,
    ``LogRank.large_block_of_two_covers,
    ``LogRank.Computes.pullInputs,
    ``LogRank.ProductRate.of_constant,
    ``LogRank.FourTree.beats_polynomial,
    ``LogRank.SlotMix.hard,
    ``LogRank.SlotMix.lower,
    ``LogRank.SlotMix.located,
    ``LogRank.SlotMix.price,
    ``LogRank.SlotMix.purchase,
    ``LogRank.SlotMix.distance,
    ``LogRank.SlotMix.left_cost,
    ``LogRank.SlotMix.right_cost,
    ``LogRank.SlotMix.cross,
    ``LogRank.SlotMix.Family.pair,
    ``LogRank.SlotMix.Family.pick,
    ``LogRank.SlotMix.Family.small,
    ``LogRank.SlotMix.deviation_eq,
    ``LogRank.SlotMix.dev_entry,
    ``LogRank.SlotMix.enough,
    ``LogRank.SlotMix.log_scale,
    ``LogRank.SlotMix.scale_le,
    ``LogRank.SlotMix.family_a,
    ``LogRank.SlotMix.family_b,
    ``LogRank.SlotMove.pair_of,
    ``LogRank.SlotLetters.signal,
    ``LogRank.SlotBases.a_orthogonal,
    ``LogRank.SlotBases.b_orthogonal,
    ``LogRank.SlotBases.a_unbiased,
    ``LogRank.SlotBases.b_unbiased,
    ``LogRank.SlotBases.cross_unbiased,
    ``LogRank.SlotFidelity.fidelity,
    ``LogRank.SlotFidelity.fidelity_mass,
    ``LogRank.SlotFidelity.root_pair,
    ``LogRank.SlotFidelity.powers_stormer,
    ``LogRank.SlotFidelity.nuclear_tensor,
    ``LogRank.SlotVariance.price,
    ``LogRank.SlotVariance.gram_mass,
    ``LogRank.SlotVariance.sum_identity,
    ``LogRank.SlotVariance.bound,
    ``LogRank.SlotVariance.centered_gram,
    ``LogRank.SlotPerturb.bound,
    ``LogRank.SlotPerturb.local_bound,
    ``LogRank.SlotSmooth.bound,
    ``LogRank.SlotSmooth.select,
    ``LogRank.SlotSmooth.advance,
    ``LogRank.SlotSmooth.average,
    ``LogRank.SlotSmooth.price,
    ``LogRank.SlotSmooth.smooth_control,
    ``LogRank.SlotSmooth.smooth_mass,
    ``LogRank.SlotSmooth.control,
    ``LogRank.SlotSmooth.scalar,
    ``LogRank.SlotEntropy.refresh,
    ``LogRank.StatePick.View.lower,
    ``LogRank.SlotMix.protocol,
    ``LogRank.SlotMix.letters_rank,
    ``LogRank.SlotLetters.comm_le,
    ``LogRank.SlotTable.computes,
    ``LogRank.SlotMix.rank_limit,
    ``LogRank.SlotLetters.rank_le,
    ``LogRank.SlotLetters.signed_rank,
    ``LogRank.Weave.match_budget]),
  (``LogRank.SlotMove.elementary, [
    ``LogRank.SlotTable.rank_le,
    ``LogRank.SlotTable.comm_le,
    ``LogRank.SlotTable.parity_orthogonal,
    ``LogRank.SlotMove.excludes,
    ``LogRank.SlotMove.bound,
    ``LogRank.SlotMove.fixed,
    ``LogRank.SlotMove.shift,
    ``LogRank.SlotMove.carry_dot,
    ``LogRank.SlotMove.carry_bound,
    ``LogRank.SlotMove.factor,
    ``LogRank.SlotMove.Walsh.loss,
    ``LogRank.SlotMove.Walsh.price,
    ``LogRank.SlotMove.Walsh.test,
    ``LogRank.SlotMove.pair_of,
    ``LogRank.SlotMove.read_side,
    ``LogRank.SlotEntropy.bound,
    ``LogRank.SlotEntropy.select,
    ``LogRank.SlotEntropy.step,
    ``LogRank.SlotEntropy.mixture,
    ``LogRank.SlotEntropy.refresh]),
  (``LogRank.SlotDual.withstand, [
    ``LogRank.SlotDual.all_table,
    ``LogRank.SlotMix.interval,
    ``LogRank.SlotMix.at_cap,
    ``LogRank.SlotMix.protocol,
    ``LogRank.SlotLetters.comm_le,
    ``LogRank.SlotDual.all_responses,
    ``LogRank.SlotDual.force,
    ``LogRank.SlotDual.selected,
    ``LogRank.SlotDual.robust,
    ``LogRank.SlotDual.perturb,
    ``LogRank.SlotDual.expand,
    ``LogRank.SlotDual.read_total,
    ``LogRank.SlotDual.read_bound,
    ``LogRank.SlotDual.affordable,
    ``LogRank.SlotDual.combine,
    ``LogRank.SlotDual.turn,
    ``LogRank.SlotDual.payoff,
    ``LogRank.SlotDual.pair_left,
    ``LogRank.SlotDual.pair_right,
    ``LogRank.SlotDual.chooseRoot,
    ``LogRank.SlotDual.twist_eq,
    ``LogRank.SlotMix.distance,
    ``LogRank.SlotMix.Family.pair,
    ``LogRank.SlotMix.Family.small,
    ``LogRank.SlotSmooth.bound,
    ``LogRank.SlotFidelity.powers_stormer,
    ``LogRank.SlotVariance.price,
    ``LogRank.SlotBases.cross_unbiased,
    ``LogRank.SlotLetters.signal]),
  (``LogRank.SlotMenu.tradeoff, [
    ``LogRank.SlotMenu.adaptive,
    ``LogRank.SlotMenu.gap,
    ``LogRank.SlotMenu.many,
    ``LogRank.SlotMenu.enough_groups,
    ``LogRank.SlotMenu.scarce,
    ``LogRank.SlotMenu.upper,
    ``LogRank.SlotMenu.cover,
    ``StructureCompetition.W_inf_le_W,
    ``LogRank.SlotMenu.selected,
    ``LogRank.SlotMenu.simultaneous,
    ``LogRank.SlotMenu.join,
    ``LogRank.SlotMenu.Policy.combine_left,
    ``LogRank.SlotMenu.Policy.combine_right,
    ``LogRank.SlotMenu.jointRows_rank,
    ``LogRank.SlotMenu.jointRows_dot,
    ``LogRank.SlotMenu.subfamily,
    ``LogRank.SlotMenu.lower,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.strategyErr_eq_infDist_S,
    ``LogRank.SlotDual.all_responses,
    ``LogRank.SlotDual.force,
    ``LogRank.SlotDual.selected,
    ``LogRank.SlotDual.robust,
    ``LogRank.SlotDual.perturb,
    ``LogRank.SlotDual.expand,
    ``LogRank.SlotDual.read_total,
    ``LogRank.SlotDual.read_bound,
    ``LogRank.SlotDual.affordable,
    ``LogRank.SlotDual.combine,
    ``LogRank.SlotDual.turn,
    ``LogRank.SlotDual.payoff,
    ``LogRank.SlotDual.pair_left,
    ``LogRank.SlotDual.pair_right,
    ``LogRank.SlotDual.chooseRoot,
    ``LogRank.SlotDual.twist_eq,
    ``LogRank.SlotMix.distance,
    ``LogRank.SlotMix.Family.pair,
    ``LogRank.SlotMix.Family.small,
    ``LogRank.SlotSmooth.bound,
    ``LogRank.SlotFidelity.powers_stormer,
    ``LogRank.SlotVariance.price,
    ``LogRank.SlotBases.cross_unbiased,
    ``LogRank.SlotLetters.signal]),
  (``LogRank.SlotMenu.exponential, [
    ``LogRank.SlotMenu.bit_fit,
    ``LogRank.SlotMenu.tradeoff,
    ``LogRank.SlotMenu.upper,
    ``LogRank.SlotMenu.selected,
    ``LogRank.SlotMenu.simultaneous,
    ``LogRank.SlotMenu.join,
    ``LogRank.SlotMenu.Policy.combine_left,
    ``LogRank.SlotMenu.Policy.combine_right,
    ``LogRank.SlotMenu.jointRows_rank,
    ``LogRank.SlotMenu.jointRows_dot,
    ``LogRank.SlotMenu.subfamily,
    ``LogRank.SlotMenu.lower,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.strategyErr_eq_infDist_S,
    ``LogRank.SlotDual.all_responses,
    ``LogRank.SlotDual.force,
    ``LogRank.SlotDual.selected,
    ``LogRank.SlotDual.robust,
    ``LogRank.SlotDual.perturb,
    ``LogRank.SlotDual.expand,
    ``LogRank.SlotDual.read_total,
    ``LogRank.SlotDual.read_bound,
    ``LogRank.SlotDual.affordable,
    ``LogRank.SlotDual.combine,
    ``LogRank.SlotDual.turn,
    ``LogRank.SlotDual.payoff,
    ``LogRank.SlotDual.pair_left,
    ``LogRank.SlotDual.pair_right,
    ``LogRank.SlotDual.chooseRoot,
    ``LogRank.SlotDual.twist_eq,
    ``LogRank.SlotMix.distance,
    ``LogRank.SlotMix.Family.pair,
    ``LogRank.SlotMix.Family.small,
    ``LogRank.SlotSmooth.bound,
    ``LogRank.SlotFidelity.powers_stormer,
    ``LogRank.SlotVariance.price,
    ``LogRank.SlotBases.cross_unbiased,
    ``LogRank.SlotLetters.signal]),
  (``LogRank.JointAddress.once, [
    ``LogRank.JointAddress.measure,
    ``LogRank.JointAddress.cost_short,
    ``LogRank.JointAddress.start_spec,
    ``LogRank.JointAddress.interval,
    ``LogRank.JointAddress.obstruction,
    ``LogRank.JointAddress.compare,
    ``LogRank.JointAddress.finish_spec,
    ``LogRank.JointAddress.common,
    ``LogRank.JointAddress.amplification,
    ``LogRank.JointAddress.amplify_resists,
    ``LogRank.JointAddress.fixed,
    ``LogRank.JointAddress.restriction,
    ``LogRank.JointAddress.mixed_block,
    ``LogRank.Cascade.witness,
    ``LogRank.Cascade.uniform,
    ``LogRank.JointAddress.size,
    ``LogRank.RelayCost.comm_le,
    ``LogRank.RelayCost.rank_le,
    ``LogRank.RelayCost.rank_power,
    ``LogRank.RelayCost.power_floor,
    ``LogRank.JointAddress.robust,
    ``LogRank.JointAddress.Resists.no_patch,
    ``LogRank.JointAddress.pair,
    ``LogRank.JointAddress.misses_bound,
    ``LogRank.JointAddress.exists_encoding,
    ``LogRank.JointAddress.Encoding.rank,
    ``LogRank.JointAddress.marked_rank,
    ``LogRank.SlotMenu.jointRows_rank,
    ``LogRank.RelayCover.cover,
    ``LogRank.RelayRead.list_bound,
    ``LogRank.SlotEntropy.bound,
    ``LogRank.JointAddress.fiber,
    ``LogRank.JointAddress.transport,
    ``LogRank.JointAddress.twist,
    ``LogRank.JointAddress.error,
    ``LogRank.JointAddress.translate,
    ``LogRank.RelayRead.robust,
    ``LogRank.SlotDual.robust,
    ``LogRank.SlotDual.perturb,
    ``LogRank.JointAddress.return_menu,
    ``LogRank.JointAddress.return_all,
    ``LogRank.JointAddress.fixed_address,
    ``LogRank.JointAddress.fixed_policy,
    ``LogRank.JointAddress.single_zero,
    ``LogRank.JointAddress.policy_cheap,
    ``LogRank.JointAddress.of_mixed,
    ``LogRank.JointSelect.escape,
    ``LogRank.JointSelect.avoid,
    ``LogRank.JointSelect.score_avg,
    ``LogRank.JointSelect.costs,
    ``LogRank.JointSelect.power,
    ``LogRank.JointSelect.select,
    ``LogRank.JointSelect.heavy,
    ``LogRank.JointSelect.good_mass,
    ``LogRank.JointSelect.step_bound,
    ``LogRank.JointSelect.tail_prop,
    ``LogRank.JointSelect.price_sum,
    ``LogRank.JointAddress.gap_of_avoids,
    ``LogRank.JointAddress.menuTradeoff,
    ``LogRank.JointAddress.menuLower,
    ``LogRank.JointAddress.menuSelected,
    ``LogRank.JointAddress.menuSimultaneous,
    ``LogRank.JointAddress.menuPair,
    ``LogRank.JointAddress.menuUpper,
    ``LogRank.SlotMenu.join,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.strategyErr_eq_infDist_S]),
  (``LogRank.JointAddress.interval, [
    ``LogRank.JointAddress.obstruction,
    ``LogRank.JointAddress.compare,
    ``LogRank.JointAddress.finish_spec,
    ``LogRank.JointAddress.common,
    ``LogRank.JointAddress.start_spec,
    ``LogRank.JointAddress.amplify_resists,
    ``LogRank.JointAddress.pair,
    ``LogRank.JointAddress.misses_bound,
    ``LogRank.JointAddress.exists_encoding,
    ``LogRank.JointAddress.Encoding.rank,
    ``LogRank.JointAddress.marked_rank,
    ``LogRank.SlotMenu.jointRows_rank,
    ``LogRank.RelayCover.cover,
    ``LogRank.RelayRead.list_bound,
    ``LogRank.SlotEntropy.bound,
    ``LogRank.JointAddress.fiber,
    ``LogRank.JointAddress.transport,
    ``LogRank.JointAddress.twist,
    ``LogRank.JointAddress.error,
    ``LogRank.JointAddress.translate,
    ``LogRank.RelayRead.robust,
    ``LogRank.SlotDual.robust,
    ``LogRank.SlotDual.perturb,
    ``LogRank.JointAddress.return_menu,
    ``LogRank.JointAddress.return_all,
    ``LogRank.JointAddress.fixed_address,
    ``LogRank.JointAddress.fixed_policy,
    ``LogRank.JointAddress.single_zero,
    ``LogRank.JointAddress.policy_cheap,
    ``LogRank.JointAddress.of_mixed,
    ``LogRank.JointSelect.escape,
    ``LogRank.JointSelect.avoid,
    ``LogRank.JointSelect.score_avg,
    ``LogRank.JointSelect.costs,
    ``LogRank.JointSelect.power,
    ``LogRank.JointSelect.select,
    ``LogRank.JointSelect.heavy,
    ``LogRank.JointSelect.good_mass,
    ``LogRank.JointSelect.step_bound,
    ``LogRank.JointSelect.tail_prop,
    ``LogRank.JointSelect.price_sum,
    ``LogRank.JointAddress.gap_of_avoids,
    ``LogRank.JointAddress.menuTradeoff,
    ``LogRank.JointAddress.menuLower,
    ``LogRank.JointAddress.menuSelected,
    ``LogRank.JointAddress.menuSimultaneous,
    ``LogRank.JointAddress.menuPair,
    ``LogRank.JointAddress.menuUpper,
    ``LogRank.SlotMenu.join,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.strategyErr_eq_infDist_S]),
  (``LogRank.JointAddress.example_gap, [
    ``LogRank.JointAddress.pair,
    ``LogRank.JointAddress.misses_bound,
    ``LogRank.JointAddress.exists_encoding,
    ``LogRank.JointAddress.Encoding.rank,
    ``LogRank.JointAddress.marked_rank,
    ``LogRank.SlotMenu.jointRows_rank,
    ``LogRank.RelayCover.cover,
    ``LogRank.RelayRead.list_bound,
    ``LogRank.SlotEntropy.bound,
    ``LogRank.JointAddress.fiber,
    ``LogRank.JointAddress.transport,
    ``LogRank.JointAddress.twist,
    ``LogRank.JointAddress.error,
    ``LogRank.JointAddress.translate,
    ``LogRank.RelayRead.robust,
    ``LogRank.SlotDual.robust,
    ``LogRank.SlotDual.perturb,
    ``LogRank.JointAddress.of_moment,
    ``LogRank.RelayGrid.avoid_of_price,
    ``LogRank.RelayGrid.word_panel,
    ``LogRank.RelayGrid.restricted_panel,
    ``LogRank.RelayGrid.word_eq,
    ``LogRank.RelayGrid.list_bound,
    ``LogRank.ParityGrid.price_upper,
    ``LogRank.JointAddress.gap_of_avoids,
    ``LogRank.JointAddress.menuTradeoff,
    ``LogRank.JointAddress.menuLower,
    ``LogRank.JointAddress.menuSelected,
    ``LogRank.JointAddress.menuSimultaneous,
    ``LogRank.JointAddress.menuPair,
    ``LogRank.JointAddress.menuUpper,
    ``LogRank.SlotMenu.join,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.strategyErr_eq_infDist_S]),
  (``LogRank.JointAddress.separation, [
    ``LogRank.JointAddress.resist,
    ``LogRank.JointAddress.robust,
    ``LogRank.JointAddress.depth,
    ``LogRank.JointAddress.needed,
    ``LogRank.JointAddress.scale,
    ``LogRank.JointAddress.send,
    ``LogRank.JointAddress.square,
    ``LogRank.JointAddress.lengths,
    ``LogRank.JointAddress.eventually_loss,
    ``LogRank.JointAddress.eventually_masks,
    ``LogRank.JointAddress.rank_min,
    ``LogRank.JointAddress.rank_max,
    ``LogRank.RelayCost.rank_power,
    ``LogRank.RelayCost.rank_le,
    ``LogRank.RelayCost.comm_le,
    ``LogRank.ParityGrid.upper_protocol,
    ``LogRank.JointAddress.pair,
    ``LogRank.JointAddress.misses_bound,
    ``LogRank.JointAddress.exists_encoding,
    ``LogRank.JointAddress.Encoding.rank,
    ``LogRank.JointAddress.marked_rank,
    ``LogRank.SlotMenu.jointRows_rank,
    ``LogRank.RelayCover.cover,
    ``LogRank.RelayRead.list_bound,
    ``LogRank.SlotEntropy.bound,
    ``LogRank.JointAddress.fiber,
    ``LogRank.JointAddress.transport,
    ``LogRank.JointAddress.twist,
    ``LogRank.JointAddress.error,
    ``LogRank.JointAddress.translate,
    ``LogRank.RelayRead.robust,
    ``LogRank.SlotDual.robust,
    ``LogRank.SlotDual.perturb,
    ``LogRank.JointAddress.of_moment,
    ``LogRank.RelayGrid.avoid_of_price,
    ``LogRank.RelayGrid.word_panel,
    ``LogRank.RelayGrid.restricted_panel,
    ``LogRank.RelayGrid.word_eq,
    ``LogRank.RelayGrid.list_bound,
    ``LogRank.ParityGrid.price_upper]),
  (``LogRank.JointAddress.extendPolicy_iff, [
    ``LogRank.JointAddress.extendPolicy,
    ``LogRank.JointAddress.cutLift,
    ``LogRank.ProductRate.pull]),
  (``LogRank.JointAddress.release, [
    ``LogRank.JointAddress.return_menu,
    ``LogRank.JointAddress.return_all,
    ``LogRank.JointAddress.fixed_address,
    ``LogRank.JointAddress.fixed_policy,
    ``LogRank.JointAddress.single_zero,
    ``LogRank.JointAddress.policy_cheap,
    ``LogRank.JointAddress.Resists.no_patch]),
  (``LogRank.ChoiceLocal.fixedLoss, [
    ``LogRank.ChoiceLocal.sharp,
    ``LogRank.ChoiceLocal.level,
    ``LogRank.ChoiceLocal.tree,
    ``LogRank.ChoiceLocal.seed,
    ``LogRank.ChoiceLocal.withstand,
    ``LogRank.ChoiceLocal.crossed,
    ``LogRank.ChoiceLocal.short,
    ``LogRank.ChoiceLocal.small_list,
    ``LogRank.ChoiceLocal.robust,
    ``LogRank.ChoiceLocal.select,
    ``LogRank.ChoiceLocal.unpad,
    ``LogRank.ChoiceLocal.center_bound,
    ``LogRank.ChoiceLocal.threshold,
    ``LogRank.ChoiceTree.Example.extend,
    ``LogRank.ChoiceTree.propagate,
    ``LogRank.ChoiceTree.inside,
    ``LogRank.ChoiceTree.realize,
    ``LogRank.ChoiceTree.many,
    ``LogRank.ChoiceTree.fiber_large,
    ``LogRank.ChoiceTree.control,
    ``LogRank.ChoiceTree.strong,
    ``LogRank.ChoiceTree.rate,
    ``LogRank.ChoiceTree.Cap.step_bound,
    ``LogRank.ChoiceTree.rank_upper_sharp,
    ``LogRank.ChoiceTree.communication,
    ``LogRank.Weave.uniform,
    ``LogRank.ChoiceWeight.count,
    ``LogRank.ChoiceWeight.weighted_count,
    ``LogRank.ChoiceWeight.gain,
    ``LogRank.ChoiceWeight.average,
    ``LogRank.SlotSmooth.price,
    ``LogRank.ChoiceVariance.small,
    ``LogRank.ChoiceVariance.perturb,
    ``LogRank.ChoiceVariance.price,
    ``LogRank.SlotDual.robust,
    ``LogRank.SlotLetters.signal]),
  (``LogRank.ChoiceLocal.boundary, [
    ``LogRank.ChoiceLocal.sharp,
    ``LogRank.ChoiceLocal.logs]),
  (``LogRank.ChoiceTree.subcritical, [
    ``LogRank.ChoiceTree.hardness,
    ``LogRank.ChoiceTree.level,
    ``LogRank.ChoiceTree.build,
    ``LogRank.ChoiceTree.seed,
    ``LogRank.ChoiceTree.leaf_resists,
    ``LogRank.ChoiceTree.leaf_escape,
    ``LogRank.ChoiceTree.leaf_floor,
    ``LogRank.ChoiceTree.log_slack,
    ``LogRank.ChoiceTree.scale_loss,
    ``LogRank.ChoiceTree.strong,
    ``LogRank.JointAddress.transport,
    ``LogRank.RelayRead.robust]),
  (``LogRank.ChoiceTree.rank_lower_product, [
    ]),
  (``LogRank.ChoiceTree.leaf_rank_exact, [
    ``LogRank.ChoiceTree.leaf_block_floor]),
  (``LogRank.ChoiceTree.tower_example, [
    ``LogRank.ChoiceTree.tower_size,
    ``LogRank.ChoiceTree.tower_rank,
    ``LogRank.ChoiceTree.tower_loss]),
  (``LogRank.ChoiceTree.reverse, [
    ``LogRank.ChoiceTree.tower_for_gain,
    ``LogRank.ChoiceTree.tower_floor,
    ``LogRank.ChoiceTree.tower_rank,
    ``LogRank.ChoiceTree.tower_size,
    ``LogRank.ChoiceTree.leaf_block_floor,
    ``LogRank.ChoiceTree.tower_resists,
    ``LogRank.JointAddress.fixed]),
  (``LogRank.ChoiceTree.reverse_all, [
    ``LogRank.ChoiceTree.reverse_depth,
    ``LogRank.ChoiceTree.reverse_tradeoff,
    ``LogRank.ChoiceTree.gain_price,
    ``LogRank.ChoiceTree.max_depth_le,
    ``LogRank.ChoiceTree.max_depth_mem,
    ``LogRank.ChoiceTree.max_bounds,
    ``LogRank.ChoiceTree.fit_cap,
    ``LogRank.ChoiceTree.at_cap,
    ``LogRank.ChoiceTree.tower_interval,
    ``LogRank.ChoiceTree.tower_floor,
    ``LogRank.ChoiceTree.onset_gt,
    ``LogRank.ChoiceTree.onset_bounds,
    ``LogRank.ChoiceTree.fixed_gain,
    ``LogRank.ChoiceTree.tower_for_gain,
    ``LogRank.ChoiceTree.tower_loss,
    ``LogRank.ChoiceTree.tower_resists,
    ``LogRank.ChoiceTree.propagate,
    ``LogRank.ChoiceTree.leaf_block_floor,
    ``LogRank.JointAddress.restriction]),
  (``LogRank.ChoiceTree.max_losses_mem, [
    ]),
  (``LogRank.Tile.both, [
    ``LogRank.Tile.two,
    ``LogRank.Tile.count_bound,
    ``LogRank.Tile.columns,
    ``LogRank.Tile.sturdy_points,
    ``LogRank.Tile.width_of_sturdy_strong,
    ``LogRank.Tile.width_points,
    ``LogRank.Tile.mesh_weak,
    ``LogRank.Tile.points,
    ``LogRank.Tile.capture,
    ``LogRank.Mail.optimized,
    ``LogRank.Mail.optimized_computes,
    ``LogRank.Mail.tradeoff,
    ``LogRank.Mail.of_sturdy_log,
    ``LogRank.Mail.of_sturdy,
    ``LogRank.Mail.select,
    ``LogRank.Mail.rank_drop,
    ``LogRank.Mail.of_local_sharp,
    ``LogRank.Mail.of_blocks,
    ``LogRank.Mail.Reply.of_labels,
    ``LogRank.Mail.Reply.computes,
    ``LogRank.Extracts.library,
    ``LogRank.Dyad.sum_atom,
    ``LogRank.Spread.inverse]),
  (``LogRank.Tile.split, [
    ``LogRank.Tile.columns,
    ``LogRank.Tile.sturdy_points,
    ``LogRank.Tile.capture,
    ``LogRank.Mail.of_sturdy_log,
    ``LogRank.Mail.of_local_sharp]),
  (``LogRank.Tile.capture, [
    ``LogRank.Tile.pick,
    ``LogRank.Tile.Best.affine,
    ``LogRank.Tile.Best.test,
    ``LogRank.Tile.Best.charge,
    ``LogRank.Tile.Weak.price_drop,
    ``LogRank.Tile.Weak.mod_price,
    ``LogRank.Tile.half,
    ``LogRank.Tile.half_exact,
    ``LogRank.Tile.half_matrix,
    ``LogRank.Tile.Weak.discount,
    ``LogRank.Tile.basis,
    ``LogRank.Tile.parity,
    ``LogRank.Tile.digits_strong,
    ``LogRank.Tile.digit_packing,
    ``LogRank.Tile.DigitPacking.append,
    ``LogRank.Tile.digit_lift,
    ``LogRank.Tile.pack_le,
    ``LogRank.Tile.Weak.yield_sum_ge,
    ``LogRank.Tile.eventually_card_mul_gram_le,
    ``LogRank.Tile.volume_closedBall_mul_sqrt_le,
    ``LogRank.Dyad.sum_atom,
    ``LogRank.Dyad.sum_atom_with,
    ``LogRank.Dyad.independent_atom,
    ``LogRank.Dyad.repeated_cost,
    ``LogRank.Dyad.certificate,
    ``LogRank.Dyad.terminal,
    ``LogRank.Dyad.Stationary.vanish,
    ``LogRank.Dyad.Stationary.total,
    ``LogRank.Dyad.quotient_inverse,
    ``LogRank.Dyad.start,
    ``LogRank.Dyad.cosets_of_zero,
    ``LogRank.Spread.inverse])]

private def checkList25 : List (Name × List Name) := [
  (``LogRank.Tile.ball, [
    ``LogRank.Tile.points,
    ``LogRank.Tile.count_aux,
    ``LogRank.Tile.parity_grid,
    ``LogRank.Tile.large_step,
    ``LogRank.Tile.capture]),
  (``LogRank.Tile.sturdy_points, [
    ``LogRank.Tile.width_of_sturdy_strong,
    ``LogRank.Tile.short_exact,
    ``LogRank.Tile.width_sample_weak,
    ``LogRank.Tile.short_dual_exact,
    ``LogRank.Tile.dual_span_price,
    ``LogRank.Tile.dual_price,
    ``LogRank.Tile.dual_complement,
    ``LogRank.Tile.kernel_tail,
    ``LogRank.Tile.sample_family,
    ``LogRank.Tile.sample_sq,
    ``LogRank.Tile.sample_loss,
    ``LogRank.Tile.width_energy,
    ``LogRank.Tile.width_zeros,
    ``LogRank.Tile.width_capture,
    ``LogRank.Tile.width_points,
    ``LogRank.Tile.mesh_weak,
    ``LogRank.Tile.points]),
  (``LogRank.Mail.lower, [
    ``LogRank.Mail.square_rank,
    ``LogRank.Mail.square_volume,
    ``LogRank.Mail.lookup_volume,
    ``LogRank.Mail.square_short,
    ``LogRank.Mail.square_bound]),
  (``LogRank.Mail.mirror_lower, [
    ``LogRank.Mail.lookup_dichotomy,
    ``LogRank.Mail.lookup_volume,
    ``LogRank.Mail.mirror_bound]),
  (``LogRank.Mail.book_both, [
    ``LogRank.Tile.both,
    ``LogRank.Tile.count_bound,
    ``LogRank.Tile.capture,
    ``LogRank.Dyad.sum_atom,
    ``LogRank.Mail.Reply.book_zero,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Mail.book_split, [
    ``LogRank.Tile.split,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Mail.book, [
    ``LogRank.Mail.book_value,
    ``LogRank.Mail.book_round,
    ``LogRank.Mail.answers_round,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Mail.book_mirror_half, [
    ``LogRank.Mail.book_mirror,
    ``LogRank.Mail.mirror_lower,
    ``LogRank.Mail.book_inf,
    ``LogRank.Mail.book_gap,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Turns.tree_exponent, [
    ``LogRank.Turns.exponent,
    ``LogRank.Turns.ceiling,
    ``LogRank.Turns.cost_floor,
    ``LogRank.Turns.tree_hard,
    ``LogRank.Turns.hard_rank,
    ``LogRank.Turns.of_switches,
    ``LogRank.Turns.of_tree,
    ``LogRank.Turns.cost_le,
    ``LogRank.Turns.price_handles,
    ``LogRank.Turns.Universal.tree,
    ``LogRank.Turns.Play.tree,
    ``LogRank.Turns.all_upper,
    ``LogRank.Turns.upper,
    ``LogRank.Turns.rates,
    ``LogRank.Turns.general,
    ``LogRank.Turns.stages,
    ``LogRank.Turns.add_message,
    ``LogRank.Turns.second,
    ``LogRank.Turns.slice,
    ``LogRank.Turns.step_arithmetic,
    ``LogRank.Turns.first,
    ``LogRank.Turns.cut,
    ``LogRank.Turns.batch,
    ``LogRank.Turns.fuse,
    ``LogRank.Tile.count_bound,
    ``LogRank.Tile.capture,
    ``LogRank.Dyad.sum_atom,
    ``LogRank.Rounds.subpolynomial,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.Turns.exponent, [
    ``LogRank.Turns.log_floor,
    ``LogRank.Turns.floor,
    ``LogRank.Turns.realizes,
    ``LogRank.Turns.all_upper,
    ``LogRank.Turns.one,
    ``LogRank.Turns.upper,
    ``LogRank.Turns.by_power,
    ``LogRank.Turns.rates,
    ``LogRank.Turns.ceiling,
    ``LogRank.Turns.price_le,
    ``LogRank.Turns.hard_rank,
    ``LogRank.Dyad.sum_atom,
    ``LogRank.Rounds.subpolynomial]),
  (``LogRank.Turns.flexible_exponent, [
    ``LogRank.Turns.least_le,
    ``LogRank.Turns.least_floor,
    ``LogRank.Turns.hard_rank,
    ``LogRank.Turns.exponent]),
  (``LogRank.Turns.tree_hard, [
    ``LogRank.Turns.of_switches,
    ``LogRank.Turns.of_tree,
    ``LogRank.Turns.flip,
    ``LogRank.Turns.hard_rank,
    ``LogRank.Turns.hard_both,
    ``LogRank.Turns.pad_rank,
    ``LogRank.Turns.pad_computes,
    ``LogRank.Turns.pad_symmetric,
    ``LogRank.Turns.paired_rank,
    ``LogRank.Turns.paired_computes,
    ``LogRank.Turns.paired_pull,
    ``LogRank.Turns.hard_family,
    ``LogRank.Turns.Resistant.step,
    ``LogRank.Turns.Resistant.cost,
    ``LogRank.Turns.eliminate,
    ``LogRank.Turns.free_position,
    ``LogRank.Turns.Play.drop_first,
    ``LogRank.Turns.PaddedIdentity.step,
    ``LogRank.Turns.indexed_rank]),
  (``LogRank.Turns.tree_upper, [
    ``LogRank.Turns.Universal.tree,
    ``LogRank.Turns.Play.tree,
    ``LogRank.Turns.all_upper,
    ``LogRank.Turns.upper,
    ``LogRank.Turns.general,
    ``LogRank.Turns.stages,
    ``LogRank.Turns.first,
    ``LogRank.Turns.second,
    ``LogRank.Mail.tradeoff,
    ``LogRank.Rounds.subpolynomial]),
  (``LogRank.Turns.hard, [
    ``LogRank.Turns.hard_exact,
    ``LogRank.Turns.hard_family,
    ``LogRank.Turns.indexed_reverse,
    ``LogRank.Turns.indexed_computes,
    ``LogRank.Turns.first_resists]),
  (``LogRank.Turns.Universal.both, [
    ``LogRank.Turns.Play.computes]),
  (``LogRank.Turns.general, [
    ``LogRank.Turns.stages,
    ``LogRank.Turns.add_message,
    ``LogRank.Turns.step_arithmetic,
    ``LogRank.Turns.cut,
    ``LogRank.Turns.batch,
    ``LogRank.Turns.fuse,
    ``LogRank.Turns.second,
    ``LogRank.Turns.slice,
    ``LogRank.Turns.blocks,
    ``LogRank.large_block_of_covers,
    ``LogRank.Mail.select,
    ``LogRank.Mail.rank_drop,
    ``LogRank.Extracts.library]),
  (``LogRank.Asym.directional, [
    ``LogRank.Asym.fast_left,
    ``LogRank.Asym.root_sizes,
    ``LogRank.Asym.sizes,
    ``LogRank.Asym.capacity_of_lengths,
    ``LogRank.Asym.rectangles,
    ``LogRank.Asym.clean,
    ``LogRank.Asym.pick_columns,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.Asym.Blocks.direction,
    ``LogRank.Asym.Within.swap,
    ``LogRank.Asym.depth_le,
    ``LogRank.StatePick.conflict,
    ``LogRank.StatePick.choose_set,
    ``LogRank.Blend.iterate_split,
    ``LogRank.Blend.initial_price,
    ``LogRank.Turns.blocks,
    ``LogRank.Extracts.library]),
  (``LogRank.Asym.rank_only, [
    ``LogRank.Asym.root_sizes,
    ``LogRank.Asym.sizes,
    ``LogRank.Asym.rectangles,
    ``LogRank.Asym.heavy,
    ``LogRank.Asym.fit,
    ``LogRank.Asym.start,
    ``LogRank.Asym.Capacity.radius,
    ``LogRank.Blend.iterate_split,
    ``LogRank.Blend.advance_split,
    ``LogRank.StatePick.terminal,
    ``LogRank.StatePick.every_row,
    ``LogRank.StatePick.choose_set,
    ``LogRank.StatePick.conflict,
    ``LogRank.Asym.clean]),
  (``LogRank.Asym.window, [
    ``LogRank.Asym.cost_upper,
    ``LogRank.Asym.schedule_price,
    ``LogRank.Asym.Blocks.price,
    ``LogRank.Asym.Blocks.play,
    ``LogRank.Asym.stages,
    ``LogRank.Asym.slice,
    ``LogRank.Asym.strip_rank,
    ``LogRank.Asym.heavy,
    ``LogRank.Asym.clean,
    ``LogRank.Asym.sizes,
    ``LogRank.Turns.schedule_sum,
    ``LogRank.Turns.tree_hard,
    ``LogRank.Turns.of_switches,
    ``LogRank.Turns.Play.tree,
    ``LogRank.Turns.cut,
    ``LogRank.Turns.batch,
    ``LogRank.Mail.select,
    ``LogRank.Tile.count_bound,
    ``LogRank.Dyad.sum_atom,
    ``LogRank.Asym.of_list,
    ``LogRank.Asym.list,
    ``LogRank.Asym.divide]),
  (``LogRank.Asym.sizes, [
    ``LogRank.Asym.heavy,
    ``LogRank.Asym.Capacity.count,
    ``LogRank.Asym.Capacity.letters,
    ``LogRank.Asym.Capacity.radius,
    ``LogRank.Asym.capacity_of_lengths,
    ``LogRank.Asym.clean,
    ``LogRank.Asym.pick_columns,
    ``LogRank.StatePick.terminal,
    ``LogRank.StatePick.conflict]),
  (``LogRank.Asym.uniform, [
    ``LogRank.Asym.of_list,
    ``LogRank.Asym.list,
    ``LogRank.Asym.slack,
    ``LogRank.Asym.divide,
    ``LogRank.Asym.sizes,
    ``LogRank.Asym.Blocks.play,
    ``LogRank.Asym.stages,
    ``LogRank.Asym.slice,
    ``LogRank.Turns.of_reply,
    ``LogRank.Tile.count_bound,
    ``LogRank.Turns.Play.tree,
    ``LogRank.Turns.schedule_sum,
    ``LogRank.Turns.one,
    ``LogRank.Dyad.sum_atom]),
  (``LogRank.Asym.uniform_lower, [
    ``LogRank.Asym.uniform,
    ``LogRank.Turns.tree_hard,
    ``LogRank.Turns.of_switches,
    ``LogRank.Turns.eliminate]),
  (``LogRank.Refine.leading, [
    ``LogRank.Refine.corrected,
    ``LogRank.Refine.parameters_sharp,
    ``LogRank.Refine.All.direct,
    ``LogRank.Refine.All.bound_sharp,
    ``LogRank.Refine.All.log_limit,
    ``LogRank.Refine.outcome,
    ``LogRank.Refine.discrete,
    ``LogRank.Refine.blocks,
    ``LogRank.Refine.after_clip,
    ``LogRank.Refine.iterate,
    ``LogRank.Refine.step,
    ``LogRank.Refine.refit,
    ``LogRank.Refine.lift_bound,
    ``LogRank.Refine.start,
    ``LogRank.Refine.passes_ready,
    ``LogRank.Refine.select_ready,
    ``LogRank.Refine.terminal,
    ``LogRank.Refine.alphabet,
    ``LogRank.Asym.clean,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.Turns.blocks,
    ``LogRank.Tuned.trace,
    ``LogRank.Volume.clip,
    ``LogRank.Grade.recover,
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.StatePick.conflict,
    ``LogRank.StatePick.choose_set,
    ``LogRank.StatePick.every_row]),
  (``LogRank.Refine.compare, [
    ``LogRank.Refine.common_scale,
    ``LogRank.Refine.uniform,
    ``LogRank.Refine.all_parameters,
    ``LogRank.Refine.outcome,
    ``LogRank.Refine.discrete,
    ``LogRank.Refine.blocks,
    ``LogRank.Refine.after_clip,
    ``LogRank.Refine.iterate,
    ``LogRank.Refine.step,
    ``LogRank.Refine.refit,
    ``LogRank.Refine.lift_bound,
    ``LogRank.Refine.start,
    ``LogRank.Refine.passes_ready,
    ``LogRank.Refine.select_ready,
    ``LogRank.Refine.terminal,
    ``LogRank.Refine.alphabet,
    ``LogRank.Asym.clean,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.Turns.blocks,
    ``LogRank.Tuned.trace,
    ``LogRank.Volume.clip,
    ``LogRank.Grade.recover,
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.StatePick.conflict,
    ``LogRank.StatePick.choose_set,
    ``LogRank.StatePick.every_row]),
  (``LogRank.Refine.uniform, [
    ``LogRank.Refine.all_parameters,
    ``LogRank.Refine.All.small,
    ``LogRank.Refine.All.bound,
    ``LogRank.Refine.outcome,
    ``LogRank.Refine.discrete,
    ``LogRank.Refine.blocks,
    ``LogRank.Asym.direct]),
  (``LogRank.Refine.eventual, [
    ``LogRank.Refine.eventually_parameters_of_lt,
    ``LogRank.Refine.Rate.bracket,
    ``LogRank.Refine.discrete,
    ``LogRank.Refine.blocks]),
  (``LogRank.Refine.discrete, [
    ``LogRank.Refine.blocks,
    ``LogRank.Refine.after_clip,
    ``LogRank.Refine.iterate,
    ``LogRank.Refine.step,
    ``LogRank.Refine.refit,
    ``LogRank.Refine.lift_bound,
    ``LogRank.Refine.start,
    ``LogRank.Refine.passes_ready,
    ``LogRank.Refine.select_ready,
    ``LogRank.Refine.terminal,
    ``LogRank.Refine.alphabet,
    ``LogRank.Asym.clean,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.Turns.blocks,
    ``LogRank.Tuned.trace,
    ``LogRank.Volume.clip,
    ``LogRank.Grade.recover,
    ``LogRank.Jet.crossed_contraction_rank,
    ``LogRank.StatePick.conflict,
    ``LogRank.StatePick.choose_set,
    ``LogRank.StatePick.every_row,
    ``LogRank.Refine.Parameters.length,
    ``LogRank.Refine.Parameters.count,
    ``LogRank.Refine.Parameters.letters,
    ``LogRank.Refine.Parameters.last,
    ``LogRank.Refine.Parameters.power_bound,
    ``LogRank.Refine.Reserve.rank,
    ``LogRank.Refine.Fit.price,
    ``LogRank.Refine.Fit.short,
    ``LogRank.Refine.Fit.scale,
    ``LogRank.Refine.Fit.tail]),
  (``LogRank.Refine.corrected, [
    ``LogRank.Refine.All.ratio,
    ``LogRank.Refine.All.drift,
    ``LogRank.Refine.parameters_sharp,
    ``LogRank.Refine.discrete]),
  (``LogRank.Rollover.uniform, [
    ``LogRank.Rollover.compare_aux,
    ``LogRank.Rollover.corrected,
    ``LogRank.Rollover.small,
    ``LogRank.Rollover.params,
    ``LogRank.Ribbon.discrete,
    ``LogRank.Ribbon.blocks,
    ``LogRank.Ribbon.after_clip,
    ``LogRank.Ribbon.iterate,
    ``LogRank.Ribbon.step,
    ``LogRank.Refine.refit,
    ``LogRank.Ribbon.start,
    ``LogRank.Ribbon.passes_of_power,
    ``LogRank.Ribbon.terminal,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.Grade.recover,
    ``LogRank.Grade.SharpCross.advance,
    ``LogRank.Jet.SharpCross.crossed_contraction_supported,
    ``LogRank.Jet.SharpCross.crossed_contraction_rank,
    ``LogRank.Ribbon.inject,
    ``LogRank.Ribbon.charges,
    ``LogRank.Beacon.masked,
    ``LogRank.Beacon.one,
    ``LogRank.Beacon.run,
    ``LogRank.Beacon.finish,
    ``LogRank.Beacon.chain,
    ``LogRank.Parcel.step_exists,
    ``LogRank.Ferry.large_branch_four,
    ``LogRank.Tandem.choose_asym,
    ``LogRank.Torch.start,
    ``LogRank.Mantle.endpoint,
    ``LogRank.Mantle.uniform,
    ``LogRank.Angle.transport]),
  (``LogRank.Rollover.leading, [
    ``LogRank.Rollover.convert,
    ``LogRank.Rollover.params,
    ``LogRank.Rollover.price,
    ``LogRank.Rollover.drift_limit,
    ``LogRank.Ribbon.discrete,
    ``LogRank.Ribbon.blocks,
    ``LogRank.Ribbon.after_clip,
    ``LogRank.Ribbon.iterate,
    ``LogRank.Ribbon.step,
    ``LogRank.Refine.refit,
    ``LogRank.Ribbon.start,
    ``LogRank.Ribbon.passes_of_power,
    ``LogRank.Ribbon.terminal,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.Grade.recover,
    ``LogRank.Grade.SharpCross.advance,
    ``LogRank.Jet.SharpCross.crossed_contraction_supported,
    ``LogRank.Jet.SharpCross.crossed_contraction_rank,
    ``LogRank.Ribbon.inject,
    ``LogRank.Ribbon.charges,
    ``LogRank.Beacon.masked,
    ``LogRank.Beacon.one,
    ``LogRank.Beacon.run,
    ``LogRank.Beacon.finish,
    ``LogRank.Beacon.chain,
    ``LogRank.Parcel.step_exists,
    ``LogRank.Ferry.large_branch_four,
    ``LogRank.Tandem.choose_asym,
    ``LogRank.Torch.start,
    ``LogRank.Mantle.endpoint,
    ``LogRank.Mantle.uniform,
    ``LogRank.Angle.transport]),
  (``LogRank.Rollover.corrected, [
    ``LogRank.Rollover.small,
    ``LogRank.Rollover.params,
    ``LogRank.Rollover.price,
    ``LogRank.Ribbon.discrete]),
  (``LogRank.Ribbon.discrete, [
    ``LogRank.Ribbon.blocks,
    ``LogRank.Ribbon.after_clip,
    ``LogRank.Ribbon.iterate,
    ``LogRank.Ribbon.step,
    ``LogRank.Refine.refit,
    ``LogRank.Ribbon.start,
    ``LogRank.Ribbon.passes_of_power,
    ``LogRank.Ribbon.terminal,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.Grade.recover,
    ``LogRank.Grade.SharpCross.advance,
    ``LogRank.Jet.SharpCross.crossed_contraction_supported,
    ``LogRank.Jet.SharpCross.crossed_contraction_rank,
    ``LogRank.Ribbon.inject,
    ``LogRank.Ribbon.charges,
    ``LogRank.Beacon.masked,
    ``LogRank.Beacon.one,
    ``LogRank.Beacon.run,
    ``LogRank.Beacon.finish,
    ``LogRank.Beacon.chain,
    ``LogRank.Parcel.step_exists,
    ``LogRank.Ferry.large_branch_four,
    ``LogRank.Tandem.choose_asym,
    ``LogRank.Torch.start,
    ``LogRank.Mantle.endpoint,
    ``LogRank.Mantle.uniform,
    ``LogRank.Angle.transport])]

private def checkList26 : List (Name × List Name) := [
  (``LogRank.Beacon.masked, [
    ``LogRank.Beacon.one,
    ``LogRank.Beacon.run,
    ``LogRank.Beacon.finish,
    ``LogRank.Beacon.chain,
    ``LogRank.Beacon.move,
    ``LogRank.Beacon.move_cost,
    ``LogRank.Parcel.step_exists,
    ``LogRank.Parcel.color,
    ``LogRank.Ferry.large_branch_four,
    ``LogRank.Tandem.choose_asym,
    ``LogRank.Tandem.choose_pair,
    ``LogRank.Tandem.choose_price,
    ``LogRank.Tandem.run,
    ``LogRank.Torch.start,
    ``LogRank.Torch.repeat_gain,
    ``LogRank.Mantle.endpoint,
    ``LogRank.Mantle.uniform,
    ``LogRank.Angle.transport]),
  (``LogRank.Jet.SharpCross.crossed_contraction_supported, [
    ``LogRank.Jet.SharpCross.crossed_contraction_cut,
    ``LogRank.Jet.SharpCross.crossed_contraction_rank,
    ``LogRank.Jet.SharpCross.impossible,
    ``LogRank.Jet.SharpCross.detector_stage]),
  (``LogRank.Ribbon.passes_of_power, [
    ``LogRank.Ribbon.select_ready,
    ``LogRank.Grade.SharpCross.advance,
    ``LogRank.Jet.SharpCross.crossed_contraction_supported,
    ``LogRank.Ribbon.clean_next]),
  (``LogRank.Slope.leading, [
    ``LogRank.Rollover.convert,
    ``LogRank.Slope.feasible,
    ``LogRank.Slope.discrete,
    ``LogRank.Slope.blocks,
    ``LogRank.Slope.after_clip,
    ``LogRank.Slope.start,
    ``LogRank.Slope.initial,
    ``LogRank.Slope.terminal,
    ``LogRank.Slope.charges,
    ``LogRank.Slope.total_cost,
    ``LogRank.Slope.alphabet,
    ``LogRank.Slope.letters,
    ``LogRank.Slope.iterate,
    ``LogRank.Slope.Plan.schedule,
    ``LogRank.Slope.Plan.block,
    ``LogRank.Slope.Plan.ramp,
    ``LogRank.Slope.step,
    ``LogRank.Slope.keep,
    ``LogRank.Slope.lift_price,
    ``LogRank.Slope.inject,
    ``LogRank.Slope.refit,
    ``LogRank.Slope.Fit.scale,
    ``LogRank.Slope.Fit.price,
    ``LogRank.Slope.Fit.short,
    ``LogRank.Slope.Fit.tail,
    ``LogRank.Slope.Fit.fourth,
    ``LogRank.Slope.Fit.unscale,
    ``LogRank.Ribbon.passes_of_power,
    ``LogRank.Grade.SharpCross.advance,
    ``LogRank.Jet.SharpCross.crossed_contraction_supported,
    ``LogRank.Beacon.masked,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.Grade.DoubleMark.Strong.recover_base,
    ``LogRank.Grade.DoubleMark.Strong.recover,
    ``LogRank.Grade.DoubleMark.Strong.broad_band_bound,
    ``LogRank.Grade.DoubleMark.Strong.tolerance_seven,
    ``LogRank.Grade.DoubleMark.Strong.project,
    ``LogRank.Grade.DoubleMark.Strong.watched_measure,
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse,
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse_envelope,
    ``LogRank.Square.Fast.DoubleMark.Strong.dot_bound,
    ``LogRank.Square.Fast.DoubleMark.Strong.output_price,
    ``LogRank.Square.Fast.DoubleMark.Strong.interpolation,
    ``LogRank.Square.Fast.DoubleMark.Strong.read_price,
    ``LogRank.Square.Fast.DoubleMark.Strong.peak_estimate,
    ``LogRank.Square.Fast.DoubleMark.Strong.tail_sum,
    ``LogRank.Square.Fast.DoubleMark.Strong.coupon_tail,
    ``LogRank.Square.Fast.DoubleMark.doubled_bound,
    ``LogRank.Square.Fast.DoubleMark.mark_bound,
    ``LogRank.Square.Fast.DoubleMark.mixed_price,
    ``LogRank.Square.Fast.DoubleMark.energy_ge,
    ``LogRank.Square.Fast.DoubleMark.allowance_le,
    ``LogRank.Square.Fast.DoubleMark.output_le]),
  (``LogRank.Slope.discrete, [
    ``LogRank.Slope.blocks,
    ``LogRank.Slope.after_clip,
    ``LogRank.Slope.start,
    ``LogRank.Slope.initial,
    ``LogRank.Slope.terminal,
    ``LogRank.Slope.charges,
    ``LogRank.Slope.total_cost,
    ``LogRank.Slope.alphabet,
    ``LogRank.Slope.letters,
    ``LogRank.Slope.iterate,
    ``LogRank.Slope.Plan.schedule,
    ``LogRank.Slope.Plan.block,
    ``LogRank.Slope.Plan.ramp,
    ``LogRank.Slope.step,
    ``LogRank.Slope.keep,
    ``LogRank.Slope.lift_price,
    ``LogRank.Slope.inject,
    ``LogRank.Slope.refit,
    ``LogRank.Slope.Fit.scale,
    ``LogRank.Slope.Fit.price,
    ``LogRank.Slope.Fit.short,
    ``LogRank.Slope.Fit.tail,
    ``LogRank.Slope.Fit.fourth,
    ``LogRank.Slope.Fit.unscale,
    ``LogRank.Ribbon.passes_of_power,
    ``LogRank.Grade.SharpCross.advance,
    ``LogRank.Jet.SharpCross.crossed_contraction_supported,
    ``LogRank.Beacon.masked,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.Grade.DoubleMark.Strong.recover_base,
    ``LogRank.Grade.DoubleMark.Strong.recover,
    ``LogRank.Grade.DoubleMark.Strong.broad_band_bound,
    ``LogRank.Grade.DoubleMark.Strong.tolerance_seven,
    ``LogRank.Grade.DoubleMark.Strong.project,
    ``LogRank.Grade.DoubleMark.Strong.watched_measure,
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse,
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse_envelope,
    ``LogRank.Square.Fast.DoubleMark.Strong.dot_bound,
    ``LogRank.Square.Fast.DoubleMark.Strong.output_price,
    ``LogRank.Square.Fast.DoubleMark.Strong.interpolation,
    ``LogRank.Square.Fast.DoubleMark.Strong.read_price,
    ``LogRank.Square.Fast.DoubleMark.Strong.peak_estimate,
    ``LogRank.Square.Fast.DoubleMark.Strong.tail_sum,
    ``LogRank.Square.Fast.DoubleMark.Strong.coupon_tail,
    ``LogRank.Square.Fast.DoubleMark.doubled_bound,
    ``LogRank.Square.Fast.DoubleMark.mark_bound,
    ``LogRank.Square.Fast.DoubleMark.mixed_price,
    ``LogRank.Square.Fast.DoubleMark.energy_ge,
    ``LogRank.Square.Fast.DoubleMark.allowance_le,
    ``LogRank.Square.Fast.DoubleMark.output_le]),
  (``LogRank.Slope.refit, [
    ``LogRank.Slope.Fit.price,
    ``LogRank.Slope.Fit.scale,
    ``LogRank.Slope.Fit.short,
    ``LogRank.Slope.Fit.fourth,
    ``LogRank.Grade.DoubleMark.Strong.recover_base,
    ``LogRank.Grade.DoubleMark.Strong.recover,
    ``LogRank.Grade.DoubleMark.Strong.broad_band_bound,
    ``LogRank.Grade.DoubleMark.Strong.tolerance_seven,
    ``LogRank.Grade.DoubleMark.Strong.project,
    ``LogRank.Grade.DoubleMark.Strong.watched_measure,
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse,
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse_envelope,
    ``LogRank.Square.Fast.DoubleMark.Strong.dot_bound,
    ``LogRank.Square.Fast.DoubleMark.Strong.output_price,
    ``LogRank.Square.Fast.DoubleMark.Strong.interpolation,
    ``LogRank.Square.Fast.DoubleMark.Strong.read_price,
    ``LogRank.Square.Fast.DoubleMark.Strong.peak_estimate,
    ``LogRank.Square.Fast.DoubleMark.Strong.tail_sum,
    ``LogRank.Square.Fast.DoubleMark.Strong.coupon_tail,
    ``LogRank.Square.Fast.DoubleMark.doubled_bound,
    ``LogRank.Square.Fast.DoubleMark.mark_bound,
    ``LogRank.Square.Fast.DoubleMark.mixed_price,
    ``LogRank.Square.Fast.DoubleMark.energy_ge,
    ``LogRank.Square.Fast.DoubleMark.allowance_le,
    ``LogRank.Square.Fast.DoubleMark.output_le]),
  (``LogRank.Grade.DoubleMark.Strong.recover_base, [
    ``LogRank.Grade.DoubleMark.Strong.recover,
    ``LogRank.Grade.DoubleMark.Strong.broad_band_bound,
    ``LogRank.Grade.DoubleMark.Strong.tolerance_seven,
    ``LogRank.Grade.DoubleMark.Strong.project,
    ``LogRank.Grade.DoubleMark.Strong.watched_measure,
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse,
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse_envelope,
    ``LogRank.Square.Fast.DoubleMark.Strong.dot_bound,
    ``LogRank.Square.Fast.DoubleMark.Strong.output_price,
    ``LogRank.Square.Fast.DoubleMark.Strong.interpolation,
    ``LogRank.Square.Fast.DoubleMark.Strong.read_price,
    ``LogRank.Square.Fast.DoubleMark.Strong.peak_estimate,
    ``LogRank.Square.Fast.DoubleMark.Strong.tail_sum,
    ``LogRank.Square.Fast.DoubleMark.Strong.coupon_tail,
    ``LogRank.Square.Fast.DoubleMark.doubled_bound,
    ``LogRank.Square.Fast.DoubleMark.mark_bound,
    ``LogRank.Square.Fast.DoubleMark.mixed_price,
    ``LogRank.Square.Fast.DoubleMark.energy_ge,
    ``LogRank.Square.Fast.DoubleMark.allowance_le,
    ``LogRank.Square.Fast.DoubleMark.output_le]),
  (``LogRank.Square.Fast.DoubleMark.Strong.inverse, [
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse_envelope,
    ``LogRank.Square.Fast.DoubleMark.Strong.dot_bound,
    ``LogRank.Square.Fast.DoubleMark.Strong.output_price,
    ``LogRank.Square.Fast.DoubleMark.Strong.interpolation,
    ``LogRank.Square.Fast.DoubleMark.Strong.read_price,
    ``LogRank.Square.Fast.DoubleMark.Strong.peak_estimate,
    ``LogRank.Square.Fast.DoubleMark.Strong.tail_sum,
    ``LogRank.Square.Fast.DoubleMark.Strong.coupon_tail,
    ``LogRank.Square.Fast.DoubleMark.doubled_bound,
    ``LogRank.Square.Fast.DoubleMark.mark_bound,
    ``LogRank.Square.Fast.DoubleMark.mixed_price,
    ``LogRank.Square.Fast.DoubleMark.energy_ge,
    ``LogRank.Square.Fast.DoubleMark.allowance_le,
    ``LogRank.Square.Fast.DoubleMark.output_le]),
  (``LogRank.Grade.DoubleMark.recover_base, [
    ``LogRank.Grade.DoubleMark.recover,
    ``LogRank.Grade.DoubleMark.broad_band_bound,
    ``LogRank.Square.Fast.DoubleMark.inverse,
    ``LogRank.Square.Fast.DoubleMark.doubled_bound]),
  (``LogRank.Slope.Plan.schedule, [
    ``LogRank.Slope.Plan.block,
    ``LogRank.Slope.Plan.ramp]),
  (``LogRank.Fork.ranked, [
    ``LogRank.Fork.cross,
    ``LogRank.Fork.walsh_adj,
    ``LogRank.Fork.test,
    ``LogRank.Fork.merge,
    ``LogRank.Fork.parseval,
    ``LogRank.Fork.pull,
    ``LogRank.Fork.restricted_test,
    ``LogRank.Fork.uniform_test,
    ``LogRank.Fork.matched,
    ``LogRank.Fork.collision_test,
    ``LogRank.Fork.collision,
    ``LogRank.Fork.translate_rank,
    ``LogRank.Fork.translate_rank_linear,
    ``LogRank.Fork.orbit_rank,
    ``LogRank.Fork.rank_entropy,
    ``LogRank.Fork.retained,
    ``LogRank.Fork.dispersion,
    ``LogRank.Fork.uniform,
    ``LogRank.Fork.first,
    ``LogRank.Fork.second,
    ``LogRank.Fork.transfer,
    ``LogRank.Fork.regular_shared,
    ``LogRank.Fork.projected,
    ``LogRank.Fork.project,
    ``LogRank.Fork.prepare_all,
    ``LogRank.Fork.prepare,
    ``LogRank.Fork.entry,
    ``LogRank.Fork.minimize,
    ``LogRank.Fork.Source.walk,
    ``LogRank.Fork.Source.low,
    ``LogRank.Fork.Source.split,
    ``LogRank.Fork.Source.bsg_cost,
    ``LogRank.Fork.Source.h_down,
    ``LogRank.Fork.Source.avg_down,
    ``LogRank.Fork.Source.avg_up,
    ``LogRank.Fork.Source.d_up,
    ``LogRank.Fork.propagate,
    ``LogRank.Fork.inverse_bound_sharp,
    ``LogRank.Fork.loss_mix,
    ``LogRank.Spread.inverse,
    ``LogRank.Spread.bsg,
    ``LogRank.Spread.fibers,
    ``LogRank.Spread.sum_drop]),
  (``LogRank.Fork.dispersion, [
    ``LogRank.Fork.uniform,
    ``LogRank.Fork.first,
    ``LogRank.Fork.second,
    ``LogRank.Fork.transfer,
    ``LogRank.Fork.regular_shared,
    ``LogRank.Fork.projected,
    ``LogRank.Fork.project,
    ``LogRank.Fork.prepare_all,
    ``LogRank.Fork.prepare,
    ``LogRank.Fork.entry,
    ``LogRank.Fork.minimize,
    ``LogRank.Fork.Source.walk,
    ``LogRank.Fork.Source.low,
    ``LogRank.Fork.Source.split,
    ``LogRank.Fork.Source.bsg_cost,
    ``LogRank.Fork.Source.h_down,
    ``LogRank.Fork.Source.avg_down,
    ``LogRank.Fork.Source.avg_up,
    ``LogRank.Fork.Source.d_up,
    ``LogRank.Fork.propagate,
    ``LogRank.Fork.inverse_bound_sharp,
    ``LogRank.Fork.loss_mix,
    ``LogRank.Spread.inverse,
    ``LogRank.Spread.bsg,
    ``LogRank.Spread.fibers,
    ``LogRank.Spread.sum_drop]),
  (``LogRank.Fork.Source.walk, [
    ``LogRank.Fork.Source.low,
    ``LogRank.Fork.Source.split,
    ``LogRank.Fork.Source.bsg_cost,
    ``LogRank.Fork.Source.h_down,
    ``LogRank.Fork.Source.avg_down,
    ``LogRank.Fork.Source.avg_up,
    ``LogRank.Fork.Source.d_up,
    ``LogRank.Fork.propagate,
    ``LogRank.Fork.inverse_bound_sharp,
    ``LogRank.Fork.loss_mix,
    ``LogRank.Spread.inverse,
    ``LogRank.Spread.bsg,
    ``LogRank.Spread.fibers,
    ``LogRank.Spread.sum_drop]),
  (``LogRank.Fork.matched, [
    ``LogRank.Fork.collision_test,
    ``LogRank.Fork.collision]),
  (``LogRank.Fork.cross, [
    ``LogRank.Fork.walsh_adj,
    ``LogRank.Fork.test,
    ``LogRank.Fork.merge,
    ``LogRank.Fork.restricted_test,
    ``LogRank.Fork.dispersion]),
  (``LogRank.Fork.Source.low, [
    ``LogRank.Fork.Source.d_up,
    ``LogRank.Fork.inverse_bound_sharp,
    ``LogRank.Fork.Source.bsg_cost]),
  (``LogRank.Prism.rich, [
    ``LogRank.Prism.hard,
    ``LogRank.Prism.Expands.sumset,
    ``LogRank.Prism.Expands.uniform,
    ``LogRank.Prism.Tree.cost,
    ``LogRank.Prism.worst_shift,
    ``LogRank.Prism.kernel_comp,
    ``LogRank.Prism.tree_bound,
    ``LogRank.Prism.stage,
    ``LogRank.Prism.rank_restrict,
    ``LogRank.Prism.spec_image,
    ``LogRank.Prism.spec_rank,
    ``LogRank.Prism.covered,
    ``LogRank.Prism.loss_dom,
    ``LogRank.Fork.loss_mix,
    ``LogRank.Fork.dispersion,
    ``LogRank.Fork.walsh_adj,
    ``LogRank.Fork.translate_rank,
    ``LogRank.Spread.inverse,
    ``LogRank.Spread.bsg]),
  (``LogRank.Prism.tree, [
    ``LogRank.Prism.tree_bound,
    ``LogRank.Prism.spec_rank,
    ``LogRank.Prism.stage,
    ``LogRank.Prism.expands_of_image,
    ``LogRank.Prism.spec_image,
    ``LogRank.Prism.drops,
    ``LogRank.Fork.dispersion,
    ``LogRank.Fork.walsh_adj,
    ``LogRank.Fork.loss_mix,
    ``LogRank.Spread.inverse]),
  (``LogRank.Prism.stage, [
    ``LogRank.Prism.covered,
    ``LogRank.Prism.loss_dom,
    ``LogRank.Prism.height_cost,
    ``LogRank.Prism.spec_image,
    ``LogRank.Fork.dispersion,
    ``LogRank.Fork.walsh_adj,
    ``LogRank.Spread.inverse]),
  (``LogRank.Prism.Tree.cost, [
    ``LogRank.Prism.worst_shift,
    ``LogRank.Prism.kernel_comp]),
  (``LogRank.Prism.hard, [
    ``LogRank.Prism.Tree.cost,
    ``LogRank.Prism.tree_bound,
    ``LogRank.Prism.rank_restrict,
    ``LogRank.Prism.stage]),
  (``LogRank.Halo.amplify, [
    ``LogRank.Halo.seed,
    ``LogRank.Halo.col_rank,
    ``LogRank.Halo.start,
    ``LogRank.RankDesign.optimal,
    ``LogRank.Halo.Joint.normalize,
    ``LogRank.Halo.frame,
    ``LogRank.Halo.lifting,
    ``LogRank.Halo.adjust,
    ``LogRank.Halo.Joint.shells_joint,
    ``LogRank.Halo.Joint.fuse,
    ``LogRank.Halo.exact_product,
    ``LogRank.Halo.diagonals,
    ``LogRank.Halo.price_nat,
    ``LogRank.Halo.price_upper,
    ``LogRank.Halo.price_closed,
    ``LogRank.Halo.inherit_col,
    ``LogRank.Halo.shells_width,
    ``LogRank.Halo.degree_width]),
  (``LogRank.Halo.Joint.power_read, [
    ``LogRank.Halo.Joint.normalize,
    ``LogRank.Halo.Joint.shells_joint,
    ``LogRank.Halo.fuse_width,
    ``LogRank.Halo.capacity,
    ``LogRank.Halo.width,
    ``LogRank.Halo.price_upper]),
  (``LogRank.Halo.defects, [
    ``LogRank.Halo.exact_product]),
  (``LogRank.Halo.cube_log, [
    ``LogRank.Halo.cube_rms,
    ``LogRank.Halo.cube_noisy,
    ``LogRank.Halo.cube_energy,
    ``LogRank.Halo.cube_variational,
    ``LogRank.Halo.trace_compare]),
  (``LogRank.Halo.cube_harmonic, [
    ``LogRank.Halo.cube_noisy,
    ``LogRank.Halo.cube_entropy,
    ``LogRank.Halo.cube_cosh,
    ``LogRank.Halo.cube_mean_compare]),
  (``LogRank.Halo.cube_unit, [
    ``LogRank.Halo.cube_harmonic,
    ``LogRank.Halo.cube_dual]),
  (``LogRank.Halo.cube_strong, [
    ``LogRank.Halo.cube_weighted,
    ``LogRank.Halo.pairCost_le,
    ``LogRank.Halo.scalar_moment,
    ``LogRank.Halo.cube_mean]),
  (``LogRank.Halo.walsh_lower, [
    ``LogRank.Fork.parseval,
    ``LogRank.Fork.walshChar_mult]),
  (``LogRank.Halo.cube_rms, [
    ``LogRank.Halo.cube_noisy,
    ``LogRank.Halo.cube_entropy,
    ``LogRank.Halo.cube_energy]),
  (``LogRank.Layers.full_read, [
    ``LogRank.Layers.peel,
    ``LogRank.Layers.stitch,
    ``LogRank.Layers.drop_degree,
    ``LogRank.Layers.degree_le_volume,
    ``LogRank.Layers.at_rate,
    ``LogRank.Layers.growth,
    ``LogRank.Layers.staircase,
    ``LogRank.Layers.degree_ratio,
    ``LogRank.Layers.mass_step,
    ``LogRank.Layers.support,
    ``LogRank.Layers.weighted,
    ``LogRank.Layers.projection,
    ``LogRank.Layers.minimax,
    ``LogRank.Layers.compact_feasible,
    ``LogRank.Halo.Joint.raw,
    ``LogRank.Halo.adjust,
    ``LogRank.Halo.lifting]),
  (``LogRank.Layers.threshold, [
    ``LogRank.Layers.at_rate,
    ``LogRank.Layers.degree_ratio,
    ``LogRank.Layers.staircase,
    ``LogRank.Layers.mass_step,
    ``LogRank.Layers.support,
    ``LogRank.Layers.weighted,
    ``LogRank.Layers.projection,
    ``LogRank.Layers.minimax,
    ``LogRank.Layers.compact_feasible,
    ``LogRank.Layers.cube_rank,
    ``LogRank.Layers.cube_lower,
    ``LogRank.Layers.cube_trace,
    ``LogRank.Layers.weighted_shadow,
    ``LogRank.Layers.cube_support,
    ``LogRank.Fork.parseval])]

private def checkList27 : List (Name × List Name) := [
  (``LogRank.Layers.saturates, [
    ``LogRank.Layers.threshold,
    ``LogRank.Layers.cube_rank,
    ``LogRank.Layers.cube_lower]),
  (``LogRank.Layers.cube_trace, [
    ``LogRank.Layers.weighted_shadow,
    ``LogRank.Layers.cube_support,
    ``LogRank.Layers.cube_shift,
    ``LogRank.Layers.Shadow.up_edges,
    ``LogRank.Fork.parseval,
    ``LogRank.Halo.Joint.raw]),
  (``LogRank.Layers.support, [
    ``LogRank.Layers.select,
    ``LogRank.Layers.witness,
    ``LogRank.Layers.weighted,
    ``LogRank.Layers.projection,
    ``LogRank.Layers.minimax,
    ``LogRank.Layers.compact_feasible,
    ``LogRank.Layers.convex_feasible]),
  (``LogRank.Halo.design, [
    ``LogRank.Halo.design_nonneg,
    ``LogRank.Halo.design_weights,
    ``LogRank.RankDesign.leverage,
    ``LogRank.Angle.root_exists]),
  (``LogRank.Shell.trade, [
    ``LogRank.Shell.compress,
    ``LogRank.Shell.rate_bound,
    ``LogRank.Shell.volume_bound,
    ``LogRank.Layers.full_read,
    ``LogRank.Layers.peel,
    ``LogRank.Layers.support,
    ``LogRank.Layers.minimax,
    ``LogRank.Shell.cube_width,
    ``LogRank.Shell.shattered,
    ``LogRank.Shell.noise_limit,
    ``LogRank.Shell.trace_limit,
    ``LogRank.Shell.mass_floor,
    ``LogRank.Shell.moment,
    ``LogRank.Shell.poly_bound_strong,
    ``LogRank.Shell.poly_layers,
    ``LogRank.Shell.pairWeight_mass,
    ``LogRank.Shell.pairWeight_fourier,
    ``LogRank.Shell.noise_trace,
    ``LogRank.Shell.affinity_noise,
    ``LogRank.Shell.sqrt_order]),
  (``LogRank.Shell.floor_of_grams, [
    ``LogRank.Shell.weight_bounds,
    ``LogRank.Shell.pairWeight_second,
    ``LogRank.Shell.pairWeight_mass,
    ``LogRank.Shell.sqrt_order,
    ``LogRank.Shell.mass_floor,
    ``LogRank.Shell.jensen,
    ``LogRank.Shell.poly_bound_strong,
    ``LogRank.Shell.poly_layers]),
  (``LogRank.Shell.noise_all, [
    ``LogRank.Shell.noise_trace_full,
    ``LogRank.Shell.affinity_noise,
    ``LogRank.Shell.trace_limit,
    ``LogRank.Shell.mass_floor,
    ``LogRank.Shell.moment,
    ``LogRank.Shell.poly_layers,
    ``LogRank.Shell.poly_bound_strong]),
  (``LogRank.Shell.shattered, [
    ``LogRank.Shell.noise_limit,
    ``LogRank.Shell.pairWeight_affinity,
    ``LogRank.Shell.pairWeight_fourier,
    ``LogRank.Shell.pairWeight_mass,
    ``LogRank.Shell.sharpen,
    ``LogRank.Shell.jensen,
    ``LogRank.Shell.avg_poly]),
  (``LogRank.Layers.extremal_protocol, [
    ``LogRank.Layers.support,
    ``LogRank.Layers.degree_ratio,
    ``LogRank.Layers.rigid_columns,
    ``LogRank.Layers.rigid_protocol,
    ``LogRank.Layers.rigid_growth,
    ``LogRank.Layers.rigid_code,
    ``LogRank.Layers.opposite_rank,
    ``LogRank.Layers.pair_dual]),
  (``LogRank.Layers.hard_discount, [
    ``LogRank.Layers.extremal_protocol,
    ``LogRank.Layers.minimax,
    ``LogRank.Layers.rigid_protocol]),
  (``LogRank.Rigid.dichotomy, [
    ``LogRank.Rigid.full_of_inc,
    ``LogRank.Rigid.common,
    ``LogRank.Rigid.smaller_rate,
    ``LogRank.Rigid.link_from_two,
    ``LogRank.Rigid.inc_restrict,
    ``LogRank.Layers.stitch,
    ``LogRank.Layers.support,
    ``LogRank.Layers.minimax,
    ``LogRank.Rigid.clique_protocol,
    ``LogRank.Rigid.deficient,
    ``LogRank.Rigid.quadratic_sum,
    ``LogRank.Rigid.clique_bound,
    ``LogRank.Rigid.low_vertex]),
  (``LogRank.Rigid.either_side, [
    ``LogRank.Rigid.side_sum,
    ``LogRank.Rigid.quadratic_sum,
    ``LogRank.Rigid.full_of_inc,
    ``LogRank.Rigid.inc_restrict,
    ``LogRank.Rigid.link_from_two,
    ``LogRank.Rigid.width_bound,
    ``LogRank.Halo.Joint.raw]),
  (``LogRank.Rigid.clique_protocol, [
    ``LogRank.Rigid.clique_columns,
    ``LogRank.Rigid.opposite_staircase,
    ``LogRank.Rigid.row_layers,
    ``LogRank.Rigid.transpose_width,
    ``LogRank.Rigid.quadratic_sum,
    ``LogRank.Rigid.clique_bound]),
  (``LogRank.Layers.Split.bound, [
    ``LogRank.Layers.Split.reduction,
    ``LogRank.Layers.Split.combine,
    ``LogRank.Layers.Split.split_columns,
    ``LogRank.Layers.Split.active_rank,
    ``LogRank.Layers.Split.large_rank,
    ``LogRank.Layers.Split.parallel_count,
    ``LogRank.Layers.Split.kernel_dim]),
  (``LogRank.Rigid.full_of_inc, [
    ``LogRank.Rigid.width_bound,
    ``LogRank.Rigid.common,
    ``LogRank.Rigid.inc_restrict,
    ``LogRank.Rigid.smaller_curve,
    ``LogRank.Rigid.link_rate,
    ``LogRank.Rigid.cumstep,
    ``LogRank.Layers.minimax,
    ``LogRank.Layers.projection,
    ``LogRank.Layers.stitch,
    ``LogRank.Halo.adjust]),
  (``LogRank.Readout.cube_competition, [
    ``LogRank.Readout.competition,
    ``LogRank.Readout.square_estimate,
    ``LogRank.Readout.adaptive,
    ``LogRank.Readout.capacity,
    ``LogRank.Readout.lower,
    ``LogRank.Readout.pick,
    ``LogRank.Readout.finite_cover,
    ``LogRank.Readout.restrict_catalogue,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.Readout.margin,
    ``LogRank.Readout.charge,
    ``LogRank.Readout.bill,
    ``LogRank.Photon.robust_charge,
    ``LogRank.Photon.robust_mean,
    ``LogRank.Photon.robust_scalar,
    ``LogRank.Photon.row_budget,
    ``LogRank.Photon.binary_merge,
    ``LogRank.Photon.binary_entropy,
    ``LogRank.Photon.scalar,
    ``LogRank.Photon.variational,
    ``LogRank.Photon.entropy_cap,
    ``LogRank.Layers.cube_rank,
    ``LogRank.Readout.cube_distinct,
    ``LogRank.Readout.cube_easy]),
  (``LogRank.Readout.protocol, [
    ``LogRank.Readout.compression,
    ``LogRank.Readout.capacity,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``LogRank.Readout.realizations,
    ``LogRank.Photon.linear_cost,
    ``LogRank.Photon.binary_linear_sharp,
    ``LogRank.Photon.robust_charge,
    ``LogRank.Photon.robust_mix,
    ``LogRank.Photon.variational,
    ``LogRank.Photon.scalar,
    ``LogRank.row_separator,
    ``LogRank.computes_row_count]),
  (``LogRank.Readout.upper, [
    ``LogRank.Readout.residual,
    ``LogRank.Readout.exact_menu,
    ``LogRank.Readout.build,
    ``LogRank.Readout.profile_mem,
    ``LogRank.Shell.compress,
    ``LogRank.Layers.full_read,
    ``LogRank.Layers.support,
    ``LogRank.Layers.minimax,
    ``StructureCompetition.W_le_menuErr]),
  (``LogRank.Photon.Branch.width, [
    ``LogRank.Photon.Branch.earn,
    ``LogRank.Photon.filter_charge,
    ``LogRank.Photon.filtered_mix,
    ``LogRank.Photon.Observation.gain,
    ``LogRank.Photon.Observation.dpi,
    ``LogRank.Photon.qubit_gain,
    ``LogRank.Photon.variational_max,
    ``LogRank.Photon.Earn.bound,
    ``LogRank.Photon.signal_budget]),
  (``LogRank.Photon.easy, [
    ``LogRank.Photon.linear_protocol,
    ``LogRank.Photon.all_tests,
    ``LogRank.Photon.decode,
    ``LogRank.Photon.Tests.tree,
    ``LogRank.Photon.Tests.charge,
    ``LogRank.Photon.two,
    ``LogRank.Photon.two_test,
    ``LogRank.Photon.scalar,
    ``LogRank.Photon.variational]),
  (``LogRank.Photon.project_step, [
    ``LogRank.Photon.independent,
    ``LogRank.Photon.flex,
    ``LogRank.Photon.flex_relative,
    ``LogRank.Photon.flex_test,
    ``LogRank.Photon.variational,
    ``LogRank.Photon.scalar]),
  (``LogRank.Photon.measured, [
    ``LogRank.Photon.project_test,
    ``LogRank.Photon.scalar,
    ``LogRank.Photon.cross_log,
    ``LogRank.Photon.variational]),
  (``LogRank.Photon.error_charge, [
    ``LogRank.Photon.robust_choice,
    ``LogRank.Photon.robust_scalar,
    ``LogRank.Photon.robust_mix,
    ``LogRank.Photon.robust_mean,
    ``LogRank.Photon.variational]),
  (``LogRank.Echo.alternative, [
    ``LogRank.Echo.small,
    ``LogRank.Echo.choose_stable,
    ``LogRank.Erasure.Each.cost,
    ``LogRank.stable_sides,
    ``LogRank.Echo.geometry,
    ``LogRank.Echo.shift,
    ``LogRank.Echo.prescribed,
    ``LogRank.Echo.projection,
    ``LogRank.Echo.cone,
    ``LogRank.Echo.positive,
    ``LogRank.Echo.predict,
    ``LogRank.Echo.sample,
    ``LogRank.Echo.both,
    ``LogRank.Echo.centre,
    ``LogRank.Echo.inside,
    ``LogRank.Echo.cap,
    ``LogRank.Echo.frequent_le,
    ``LogRank.Echo.noisy,
    ``LogRank.Echo.close,
    ``LogRank.Echo.count,
    ``LogRank.Echo.hit,
    ``LogRank.Erasure.threshold_small,
    ``LogRank.Asym.clean]),
  (``LogRank.Echo.both, [
    ``LogRank.Echo.centre,
    ``LogRank.Echo.cap,
    ``LogRank.Echo.score_rank,
    ``LogRank.Echo.frequent_le,
    ``LogRank.Echo.noisy,
    ``LogRank.Echo.close,
    ``LogRank.Echo.hit,
    ``LogRank.Asym.clean]),
  (``LogRank.Echo.projection, [
    ``LogRank.Echo.isolated,
    ``LogRank.Echo.cone,
    ``LogRank.Echo.positive,
    ``LogRank.Echo.predict,
    ``LogRank.Echo.sample,
    ``LogRank.Echo.covered,
    ``LogRank.Echo.count,
    ``LogRank.Echo.support,
    ``LogRank.Exposes.decrease]),
  (``LogRank.Echo.shift, [
    ``LogRank.Echo.prescribed,
    ``LogRank.Echo.support,
    ``LogRank.Echo.patch,
    ``LogRank.Exposes.decrease]),
  (``LogRank.Bracket.alternative, [
    ``LogRank.Bracket.wide,
    ``LogRank.Bracket.multiple,
    ``LogRank.Bracket.cost_paid,
    ``LogRank.Bracket.universal,
    ``LogRank.Bracket.from_cover,
    ``LogRank.Bracket.common,
    ``LogRank.Bracket.single,
    ``LogRank.Bracket.sparse,
    ``LogRank.Asym.clean,
    ``LogRank.Bracket.gap_count,
    ``LogRank.Bracket.cover,
    ``LogRank.Bracket.pivot,
    ``LogRank.Bracket.assemble,
    ``LogRank.Bracket.trace_bound,
    ``LogRank.Echo.count,
    ``LogRank.Flips.net,
    ``LogRank.Flips.sample,
    ``LogRank.Flips.dense,
    ``LogRank.Flips.inject,
    ``LogRank.Echo.small,
    ``LogRank.Echo.centre,
    ``LogRank.Echo.cap]),
  (``LogRank.Bracket.multiple, [
    ``LogRank.Bracket.universal,
    ``LogRank.Bracket.from_cover,
    ``LogRank.Bracket.sparse,
    ``LogRank.Bracket.total,
    ``LogRank.Flips.net,
    ``LogRank.Flips.record,
    ``LogRank.Flips.sample,
    ``LogRank.Flips.inject,
    ``LogRank.Bracket.gap_count]),
  (``LogRank.Bracket.finite, [
    ``LogRank.Bracket.inner,
    ``LogRank.Bracket.from_cover,
    ``LogRank.Bracket.single,
    ``LogRank.Bracket.pool_limit,
    ``LogRank.Echo.hit]),
  (``LogRank.Bracket.universal, [
    ``LogRank.Bracket.cover,
    ``LogRank.Bracket.drop,
    ``LogRank.Bracket.gap_count,
    ``LogRank.Flips.dense,
    ``LogRank.Flips.sample,
    ``LogRank.Bracket.economical]),
  (``LogRank.SpanList.alternative, [
    ``LogRank.Echo.small,
    ``LogRank.Echo.choose_stable,
    ``LogRank.SpanList.exhibits_of_stable,
    ``LogRank.SpanList.bases,
    ``LogRank.SpanList.pack,
    ``LogRank.SpanList.simplex,
    ``LogRank.SpanList.supply,
    ``LogRank.SpanList.capacity,
    ``LogRank.SpanList.simultaneously,
    ``LogRank.SpanList.block,
    ``LogRank.SpanList.full,
    ``LogRank.SpanList.family,
    ``LogRank.SpanList.outside,
    ``LogRank.SpanList.avoid,
    ``LogRank.SpanList.trace,
    ``LogRank.Bracket.multiple,
    ``LogRank.Bracket.cover,
    ``LogRank.Flips.inject,
    ``LogRank.Echo.centre,
    ``LogRank.Echo.cap])]

private def checkList28 : List (Name × List Name) := [
  (``LogRank.SpanList.bases, [
    ``LogRank.SpanList.simultaneously,
    ``LogRank.SpanList.avoid,
    ``LogRank.SpanList.family,
    ``LogRank.SpanList.outside,
    ``LogRank.Bracket.multiple,
    ``LogRank.Bracket.economical,
    ``LogRank.Bracket.pivot,
    ``LogRank.Flips.inject]),
  (``LogRank.SpanList.simultaneously, [
    ``LogRank.SpanList.trace,
    ``LogRank.SpanList.family,
    ``LogRank.SpanList.full,
    ``LogRank.SpanList.enough,
    ``LogRank.SpanList.outside,
    ``LogRank.Greedy.rrank_insert]),
  (``LogRank.Braid.alternative, [
    ``LogRank.Braid.select,
    ``LogRank.stable_sides,
    ``LogRank.Braid.rules,
    ``LogRank.Braid.basis,
    ``LogRank.Braid.library,
    ``LogRank.Braid.multiply,
    ``LogRank.Braid.content,
    ``LogRank.Stable.exposed_swap,
    ``LogRank.Braid.quadrant,
    ``LogRank.Braid.sampling,
    ``LogRank.Braid.insertions,
    ``LogRank.Braid.inside_pair,
    ``LogRank.Braid.retain,
    ``LogRank.Braid.all_words,
    ``LogRank.Braid.safeguards,
    ``LogRank.Braid.tests,
    ``LogRank.Braid.axis,
    ``LogRank.Braid.distance,
    ``LogRank.Braid.transfer,
    ``LogRank.Braid.additive,
    ``LogRank.Braid.binary,
    ``LogRank.Braid.dichotomy,
    ``LogRank.SpanList.simultaneously,
    ``LogRank.SpanList.outside,
    ``LogRank.Bracket.single,
    ``LogRank.Bracket.total,
    ``LogRank.Bracket.pivot,
    ``LogRank.Flips.inject]),
  (``LogRank.Braid.basis, [
    ``LogRank.Braid.library,
    ``LogRank.Braid.amount_le,
    ``LogRank.Braid.bill_le,
    ``LogRank.Braid.sampling,
    ``LogRank.Braid.all_words,
    ``LogRank.Braid.safeguards,
    ``LogRank.SpanList.simultaneously,
    ``LogRank.SpanList.family,
    ``LogRank.Bracket.single,
    ``LogRank.Bracket.economical,
    ``LogRank.Bracket.pivot,
    ``LogRank.Flips.inject]),
  (``LogRank.Braid.tests, [
    ``LogRank.Braid.axis,
    ``LogRank.Braid.pair_word,
    ``LogRank.Braid.distance,
    ``LogRank.Braid.detect,
    ``LogRank.Braid.transfer,
    ``LogRank.Braid.binary,
    ``LogRank.Braid.dichotomy,
    ``LogRank.Braid.additive]),
  (``LogRank.Glide.alternative, [
    ``LogRank.Braid.select,
    ``LogRank.stable_sides,
    ``LogRank.Glide.from_stable,
    ``LogRank.Glide.choose,
    ``LogRank.Glide.small,
    ``LogRank.Glide.large,
    ``LogRank.Glide.law,
    ``LogRank.Glide.relation,
    ``LogRank.Glide.decode,
    ``LogRank.Literals.local_pin,
    ``LogRank.Literals.small_quad,
    ``LogRank.Glide.projection,
    ``LogRank.Glide.counterfactual,
    ``LogRank.Glide.rare,
    ``LogRank.Glide.sparse_trim,
    ``LogRank.Glide.correct,
    ``LogRank.Glide.unique,
    ``LogRank.Glide.count,
    ``LogRank.Glide.covered,
    ``LogRank.Braid.content,
    ``LogRank.Braid.all_words,
    ``LogRank.Braid.sampling,
    ``LogRank.Braid.retain,
    ``LogRank.Bracket.single,
    ``LogRank.SpanList.simultaneously]),
  (``LogRank.Glide.large, [
    ``LogRank.Glide.correct,
    ``LogRank.Glide.projection,
    ``LogRank.Glide.law,
    ``LogRank.Literals.local_pin,
    ``LogRank.Glide.predictable,
    ``LogRank.Glide.realize,
    ``LogRank.Glide.rare,
    ``LogRank.Glide.counterfactual,
    ``LogRank.Braid.content]),
  (``LogRank.Glide.choose, [
    ``LogRank.Braid.amount_le,
    ``LogRank.Braid.bill_le,
    ``LogRank.Braid.sampling,
    ``LogRank.Braid.all_words,
    ``LogRank.Bracket.pivot,
    ``LogRank.Flips.inject,
    ``LogRank.SpanList.family]),
  (``LogRank.Oracle.alternative, [
    ``LogRank.Braid.select,
    ``LogRank.stable_sides,
    ``LogRank.Oracle.extract,
    ``LogRank.Oracle.menu,
    ``LogRank.Oracle.volume,
    ``LogRank.Oracle.listed,
    ``LogRank.Oracle.atom,
    ``LogRank.Oracle.covers,
    ``LogRank.Oracle.tests,
    ``LogRank.Oracle.list_bound,
    ``LogRank.Oracle.found,
    ``LogRank.Oracle.pole_count,
    ``LogRank.Oracle.collapse,
    ``LogRank.Oracle.fixed,
    ``LogRank.Oracle.model,
    ``LogRank.Oracle.pair,
    ``LogRank.Oracle.classify,
    ``LogRank.Oracle.unchanged,
    ``LogRank.Oracle.pin,
    ``LogRank.Latch.slopes,
    ``LogRank.Latch.extend,
    ``LogRank.Latch.same,
    ``LogRank.Latch.member,
    ``LogRank.Latch.basis,
    ``LogRank.Latch.escape,
    ``LogRank.Latch.prune,
    ``LogRank.Latch.conditional,
    ``LogRank.Latch.tiny,
    ``LogRank.Latch.retains,
    ``LogRank.Latch.tail,
    ``LogRank.Latch.guard,
    ``LogRank.Bracket.single,
    ``LogRank.SpanList.simultaneously,
    ``LogRank.Glide.correct]),
  (``LogRank.Oracle.menu, [
    ``LogRank.Oracle.covers,
    ``LogRank.Oracle.classify,
    ``LogRank.Oracle.fixed,
    ``LogRank.Oracle.model,
    ``LogRank.Latch.guard,
    ``LogRank.Latch.conditional,
    ``LogRank.Latch.tail,
    ``LogRank.Latch.escape]),
  (``LogRank.Latch.basis, [
    ``LogRank.Latch.escape,
    ``LogRank.Latch.retains,
    ``LogRank.Latch.tiny,
    ``LogRank.Latch.prune,
    ``LogRank.Latch.guard,
    ``LogRank.Latch.conditional,
    ``LogRank.Latch.tail,
    ``LogRank.Bracket.single,
    ``LogRank.SpanList.simultaneously,
    ``LogRank.SpanList.outside]),
  (``LogRank.Oracle.tree, [
    ``LogRank.Oracle.Queries.short]),
  (``LogRank.Pledge.alternative, [
    ``LogRank.Braid.select,
    ``LogRank.stable_sides,
    ``LogRank.Pledge.extract,
    ``LogRank.Pledge.select,
    ``LogRank.Pledge.estimate,
    ``LogRank.Pledge.independent,
    ``LogRank.Pledge.merge,
    ``LogRank.Pledge.pad,
    ``LogRank.Pledge.mass,
    ``LogRank.Pledge.restrict,
    ``LogRank.Pledge.actual,
    ``LogRank.Pledge.hits,
    ``LogRank.Pledge.matched,
    ``LogRank.Pledge.strip,
    ``LogRank.Pledge.classification,
    ``LogRank.Pledge.Chart.connected,
    ``LogRank.Pledge.Chart.sides,
    ``LogRank.Pledge.Chart.link,
    ``LogRank.Pledge.Chart.bridge,
    ``LogRank.Latch.basis,
    ``LogRank.Latch.retains,
    ``LogRank.Latch.tiny,
    ``LogRank.Latch.slopes,
    ``LogRank.Latch.escape,
    ``LogRank.Latch.same,
    ``LogRank.Latch.prune,
    ``LogRank.Glide.unique,
    ``LogRank.Oracle.list_bound,
    ``LogRank.Oracle.listed,
    ``LogRank.Oracle.atom,
    ``LogRank.Bracket.single,
    ``LogRank.SpanList.simultaneously]),
  (``LogRank.Pledge.actual, [
    ``LogRank.Pledge.hits,
    ``LogRank.Pledge.matched,
    ``LogRank.Pledge.strip,
    ``LogRank.Pledge.agrees_on,
    ``LogRank.Pledge.classification,
    ``LogRank.Pledge.Chart.bridge,
    ``LogRank.Pledge.Chart.sides,
    ``LogRank.Latch.slopes]),
  (``LogRank.Pledge.independent, [
    ``LogRank.Pledge.merge,
    ``LogRank.Pledge.number,
    ``LogRank.Pledge.pad]),
  (``LogRank.Precision.leading, [
    ``LogRank.Rollover.convert,
    ``LogRank.Precision.rounded,
    ``LogRank.Precision.exponent_bound,
    ``LogRank.Precision.radix,
    ``LogRank.Slope.feasible,
    ``LogRank.Precision.discrete,
    ``LogRank.Precision.Radix.budget,
    ``LogRank.Precision.Radix.retain,
    ``LogRank.Precision.inject,
    ``LogRank.Precision.lift_price,
    ``LogRank.Precision.terminal,
    ``LogRank.Precision.start,
    ``LogRank.Precision.initial,
    ``LogRank.Precision.marks,
    ``LogRank.Precision.letters,
    ``LogRank.Precision.alphabet,
    ``LogRank.Precision.Run.schedule,
    ``LogRank.Precision.Run.block,
    ``LogRank.Precision.Run.ramp,
    ``LogRank.Precision.step,
    ``LogRank.Precision.iterate,
    ``LogRank.Precision.after_clip,
    ``LogRank.Precision.blocks,
    ``LogRank.Precision.protocol_bound,
    ``LogRank.Slope.refit,
    ``LogRank.Slope.Fit.price,
    ``LogRank.Grade.DoubleMark.Strong.recover_base,
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse,
    ``LogRank.Beacon.masked,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.MatchScale.passes,
    ``LogRank.MatchScale.select,
    ``LogRank.MatchScale.advance,
    ``LogRank.MatchScale.crossed_contraction_supported,
    ``LogRank.MatchScale.crossed_contraction_cut,
    ``LogRank.MatchScale.crossed_contraction_rank,
    ``LogRank.MatchScale.impossible,
    ``LogRank.MatchScale.Witness.sketch,
    ``LogRank.MatchScale.detector_stage,
    ``LogRank.MatchScale.choose,
    ``LogRank.MatchScale.level,
    ``LogRank.MatchScale.threshold,
    ``LogRank.MatchScale.rare,
    ``LogRank.MatchScale.match_error,
    ``LogRank.MatchScale.match_cost,
    ``LogRank.MatchScale.independent_cost,
    ``LogRank.MatchScale.rank_bound,
    ``LogRank.MatchScale.slots,
    ``LogRank.MatchScale.missing,
    ``LogRank.MatchScale.descent,
    ``LogRank.MatchScale.length_le]),
  (``LogRank.Precision.discrete, [
    ``LogRank.Precision.Radix.budget,
    ``LogRank.Precision.Radix.retain,
    ``LogRank.Precision.inject,
    ``LogRank.Precision.lift_price,
    ``LogRank.Precision.terminal,
    ``LogRank.Precision.start,
    ``LogRank.Precision.initial,
    ``LogRank.Precision.marks,
    ``LogRank.Precision.letters,
    ``LogRank.Precision.alphabet,
    ``LogRank.Precision.Run.schedule,
    ``LogRank.Precision.Run.block,
    ``LogRank.Precision.Run.ramp,
    ``LogRank.Precision.step,
    ``LogRank.Precision.iterate,
    ``LogRank.Precision.after_clip,
    ``LogRank.Precision.blocks,
    ``LogRank.Precision.protocol_bound,
    ``LogRank.Slope.refit,
    ``LogRank.Slope.Fit.price,
    ``LogRank.Grade.DoubleMark.Strong.recover_base,
    ``LogRank.Square.Fast.DoubleMark.Strong.inverse,
    ``LogRank.Beacon.masked,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.MatchScale.passes,
    ``LogRank.MatchScale.select,
    ``LogRank.MatchScale.advance,
    ``LogRank.MatchScale.crossed_contraction_supported,
    ``LogRank.MatchScale.crossed_contraction_cut,
    ``LogRank.MatchScale.crossed_contraction_rank,
    ``LogRank.MatchScale.impossible,
    ``LogRank.MatchScale.Witness.sketch,
    ``LogRank.MatchScale.detector_stage,
    ``LogRank.MatchScale.choose,
    ``LogRank.MatchScale.level,
    ``LogRank.MatchScale.threshold,
    ``LogRank.MatchScale.rare,
    ``LogRank.MatchScale.match_error,
    ``LogRank.MatchScale.match_cost,
    ``LogRank.MatchScale.independent_cost,
    ``LogRank.MatchScale.rank_bound,
    ``LogRank.MatchScale.slots,
    ``LogRank.MatchScale.missing,
    ``LogRank.MatchScale.descent,
    ``LogRank.MatchScale.length_le]),
  (``LogRank.MatchScale.crossed_contraction_supported, [
    ``LogRank.MatchScale.crossed_contraction_cut,
    ``LogRank.MatchScale.crossed_contraction_rank,
    ``LogRank.MatchScale.impossible,
    ``LogRank.MatchScale.Witness.sketch,
    ``LogRank.MatchScale.detector_stage,
    ``LogRank.MatchScale.choose,
    ``LogRank.MatchScale.level,
    ``LogRank.MatchScale.threshold,
    ``LogRank.MatchScale.rare,
    ``LogRank.MatchScale.match_error,
    ``LogRank.MatchScale.match_cost,
    ``LogRank.MatchScale.independent_cost,
    ``LogRank.MatchScale.rank_bound,
    ``LogRank.MatchScale.slots,
    ``LogRank.MatchScale.missing,
    ``LogRank.MatchScale.descent,
    ``LogRank.MatchScale.length_le]),
  (``LogRank.Precision.Run.schedule, [
    ``LogRank.Precision.Run.ramp,
    ``LogRank.Precision.Run.block]),
  (``LogRank.QuadraticScale.leading, [
    ``LogRank.Rollover.convert,
    ``LogRank.Precision.radix,
    ``LogRank.Slope.feasible,
    ``LogRank.QuadraticScale.exponent_bound,
    ``LogRank.QuadraticScale.rounded,
    ``LogRank.QuadraticScale.discrete,
    ``LogRank.QuadraticScale.budget,
    ``LogRank.QuadraticScale.retain,
    ``LogRank.QuadraticScale.step,
    ``LogRank.QuadraticScale.lift_price,
    ``LogRank.QuadraticScale.inject,
    ``LogRank.QuadraticScale.last,
    ``LogRank.QuadraticScale.letters,
    ``LogRank.QuadraticScale.alphabet,
    ``LogRank.QuadraticScale.marks,
    ``LogRank.QuadraticScale.terminal,
    ``LogRank.QuadraticScale.after_clip,
    ``LogRank.QuadraticScale.start,
    ``LogRank.QuadraticScale.initial,
    ``LogRank.QuadraticScale.iterate,
    ``LogRank.QuadraticScale.Run.schedule,
    ``LogRank.QuadraticScale.Run.ramp,
    ``LogRank.QuadraticScale.Run.block,
    ``LogRank.QuadraticScale.refit,
    ``LogRank.QuadraticScale.unscale,
    ``LogRank.QuadraticScale.powers,
    ``LogRank.QuadraticScale.tolerance_price,
    ``LogRank.QuadraticScale.price,
    ``LogRank.QuadraticScale.blocks,
    ``LogRank.Precision.protocol_bound,
    ``LogRank.Precision.charge_bound,
    ``LogRank.Grade.LinearRecovery.recover_base,
    ``LogRank.Beacon.masked,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.MatchScale.passes,
    ``LogRank.MatchScale.select,
    ``LogRank.MatchScale.advance,
    ``LogRank.MatchScale.crossed_contraction_supported,
    ``LogRank.MatchScale.crossed_contraction_cut,
    ``LogRank.MatchScale.crossed_contraction_rank,
    ``LogRank.MatchScale.impossible,
    ``LogRank.MatchScale.Witness.sketch,
    ``LogRank.MatchScale.detector_stage,
    ``LogRank.MatchScale.choose,
    ``LogRank.MatchScale.level,
    ``LogRank.MatchScale.threshold,
    ``LogRank.MatchScale.rare,
    ``LogRank.MatchScale.match_error,
    ``LogRank.MatchScale.match_cost,
    ``LogRank.MatchScale.independent_cost,
    ``LogRank.MatchScale.rank_bound,
    ``LogRank.MatchScale.slots,
    ``LogRank.MatchScale.missing,
    ``LogRank.MatchScale.descent,
    ``LogRank.MatchScale.length_le,
    ``LogRank.Grade.LinearRecovery.recover,
    ``LogRank.Grade.LinearRecovery.broad_band_bound,
    ``LogRank.Grade.LinearRecovery.band_damping,
    ``LogRank.Grade.DoubleMark.Strong.watched_measure,
    ``LogRank.Grade.LinearRecovery.project,
    ``LogRank.Grade.LinearRecovery.broad_pair_bound,
    ``LogRank.Square.Fast.Sobolev.inverse,
    ``LogRank.Square.Fast.Sobolev.inverse_envelope,
    ``LogRank.Square.Fast.Sobolev.peak_estimate,
    ``LogRank.Square.Fast.Sobolev.tails_le,
    ``LogRank.Square.Fast.Sobolev.term_tail,
    ``LogRank.Square.Fast.Sobolev.update,
    ``LogRank.Square.Fast.Sobolev.direct,
    ``LogRank.Square.Fast.Sobolev.note_estimate,
    ``LogRank.Square.Fast.Sobolev.mixed_price,
    ``LogRank.Square.Fast.Sobolev.blend_bound,
    ``LogRank.Square.Fast.Sobolev.stack_change,
    ``LogRank.Square.Fast.Sobolev.join_cost,
    ``LogRank.Square.Fast.Sobolev.ratio_row,
    ``LogRank.Square.Fast.Sobolev.ratio_tail,
    ``LogRank.Square.Fast.Sobolev.tail_sum,
    ``LogRank.Square.Fast.Sobolev.w_inv,
    ``LogRank.Square.Fast.Sobolev.output_price,
    ``LogRank.Square.Fast.Sobolev.read_price,
    ``LogRank.Square.Fast.Sobolev.perturb,
    ``LogRank.Square.Fast.Sobolev.output_le,
    ``LogRank.Square.Fast.Sobolev.band_price,
    ``LogRank.Square.Fast.Sobolev.energy_ge,
    ``LogRank.Square.Fast.Sobolev.genuine,
    ``LogRank.Square.Fast.Sobolev.dot_bound,
    ``LogRank.Square.Fast.Sobolev.dot_tail,
    ``LogRank.Square.Fast.Sobolev.up_cost,
    ``LogRank.Square.Fast.Sobolev.interpolation]),
  (``LogRank.QuadraticScale.discrete, [
    ``LogRank.QuadraticScale.budget,
    ``LogRank.QuadraticScale.retain,
    ``LogRank.QuadraticScale.step,
    ``LogRank.QuadraticScale.lift_price,
    ``LogRank.QuadraticScale.inject,
    ``LogRank.QuadraticScale.last,
    ``LogRank.QuadraticScale.letters,
    ``LogRank.QuadraticScale.alphabet,
    ``LogRank.QuadraticScale.marks,
    ``LogRank.QuadraticScale.terminal,
    ``LogRank.QuadraticScale.after_clip,
    ``LogRank.QuadraticScale.start,
    ``LogRank.QuadraticScale.initial,
    ``LogRank.QuadraticScale.iterate,
    ``LogRank.QuadraticScale.Run.schedule,
    ``LogRank.QuadraticScale.Run.ramp,
    ``LogRank.QuadraticScale.Run.block,
    ``LogRank.QuadraticScale.refit,
    ``LogRank.QuadraticScale.unscale,
    ``LogRank.QuadraticScale.powers,
    ``LogRank.QuadraticScale.tolerance_price,
    ``LogRank.QuadraticScale.price,
    ``LogRank.QuadraticScale.blocks,
    ``LogRank.Precision.protocol_bound,
    ``LogRank.Precision.charge_bound,
    ``LogRank.Grade.LinearRecovery.recover_base,
    ``LogRank.Beacon.masked,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.MatchScale.passes,
    ``LogRank.MatchScale.select,
    ``LogRank.MatchScale.advance,
    ``LogRank.MatchScale.crossed_contraction_supported,
    ``LogRank.MatchScale.crossed_contraction_cut,
    ``LogRank.MatchScale.crossed_contraction_rank,
    ``LogRank.MatchScale.impossible,
    ``LogRank.MatchScale.Witness.sketch,
    ``LogRank.MatchScale.detector_stage,
    ``LogRank.MatchScale.choose,
    ``LogRank.MatchScale.level,
    ``LogRank.MatchScale.threshold,
    ``LogRank.MatchScale.rare,
    ``LogRank.MatchScale.match_error,
    ``LogRank.MatchScale.match_cost,
    ``LogRank.MatchScale.independent_cost,
    ``LogRank.MatchScale.rank_bound,
    ``LogRank.MatchScale.slots,
    ``LogRank.MatchScale.missing,
    ``LogRank.MatchScale.descent,
    ``LogRank.MatchScale.length_le,
    ``LogRank.Grade.LinearRecovery.recover,
    ``LogRank.Grade.LinearRecovery.broad_band_bound,
    ``LogRank.Grade.LinearRecovery.band_damping,
    ``LogRank.Grade.DoubleMark.Strong.watched_measure,
    ``LogRank.Grade.LinearRecovery.project,
    ``LogRank.Grade.LinearRecovery.broad_pair_bound,
    ``LogRank.Square.Fast.Sobolev.inverse,
    ``LogRank.Square.Fast.Sobolev.inverse_envelope,
    ``LogRank.Square.Fast.Sobolev.peak_estimate,
    ``LogRank.Square.Fast.Sobolev.tails_le,
    ``LogRank.Square.Fast.Sobolev.term_tail,
    ``LogRank.Square.Fast.Sobolev.update,
    ``LogRank.Square.Fast.Sobolev.direct,
    ``LogRank.Square.Fast.Sobolev.note_estimate,
    ``LogRank.Square.Fast.Sobolev.mixed_price,
    ``LogRank.Square.Fast.Sobolev.blend_bound,
    ``LogRank.Square.Fast.Sobolev.stack_change,
    ``LogRank.Square.Fast.Sobolev.join_cost,
    ``LogRank.Square.Fast.Sobolev.ratio_row,
    ``LogRank.Square.Fast.Sobolev.ratio_tail,
    ``LogRank.Square.Fast.Sobolev.tail_sum,
    ``LogRank.Square.Fast.Sobolev.w_inv,
    ``LogRank.Square.Fast.Sobolev.output_price,
    ``LogRank.Square.Fast.Sobolev.read_price,
    ``LogRank.Square.Fast.Sobolev.perturb,
    ``LogRank.Square.Fast.Sobolev.output_le,
    ``LogRank.Square.Fast.Sobolev.band_price,
    ``LogRank.Square.Fast.Sobolev.energy_ge,
    ``LogRank.Square.Fast.Sobolev.genuine,
    ``LogRank.Square.Fast.Sobolev.dot_bound,
    ``LogRank.Square.Fast.Sobolev.dot_tail,
    ``LogRank.Square.Fast.Sobolev.up_cost,
    ``LogRank.Square.Fast.Sobolev.interpolation]),
  (``LogRank.Grade.LinearRecovery.recover_base, [
    ``LogRank.Grade.LinearRecovery.recover,
    ``LogRank.Grade.LinearRecovery.broad_band_bound,
    ``LogRank.Grade.LinearRecovery.band_damping,
    ``LogRank.Grade.DoubleMark.Strong.watched_measure,
    ``LogRank.Grade.LinearRecovery.project,
    ``LogRank.Grade.LinearRecovery.broad_pair_bound,
    ``LogRank.Square.Fast.Sobolev.inverse,
    ``LogRank.Square.Fast.Sobolev.inverse_envelope,
    ``LogRank.Square.Fast.Sobolev.peak_estimate,
    ``LogRank.Square.Fast.Sobolev.tails_le,
    ``LogRank.Square.Fast.Sobolev.term_tail,
    ``LogRank.Square.Fast.Sobolev.update,
    ``LogRank.Square.Fast.Sobolev.direct,
    ``LogRank.Square.Fast.Sobolev.note_estimate,
    ``LogRank.Square.Fast.Sobolev.mixed_price,
    ``LogRank.Square.Fast.Sobolev.blend_bound,
    ``LogRank.Square.Fast.Sobolev.stack_change,
    ``LogRank.Square.Fast.Sobolev.join_cost,
    ``LogRank.Square.Fast.Sobolev.ratio_row,
    ``LogRank.Square.Fast.Sobolev.ratio_tail,
    ``LogRank.Square.Fast.Sobolev.tail_sum,
    ``LogRank.Square.Fast.Sobolev.w_inv,
    ``LogRank.Square.Fast.Sobolev.output_price,
    ``LogRank.Square.Fast.Sobolev.read_price,
    ``LogRank.Square.Fast.Sobolev.perturb,
    ``LogRank.Square.Fast.Sobolev.output_le,
    ``LogRank.Square.Fast.Sobolev.band_price,
    ``LogRank.Square.Fast.Sobolev.energy_ge,
    ``LogRank.Square.Fast.Sobolev.genuine,
    ``LogRank.Square.Fast.Sobolev.dot_bound,
    ``LogRank.Square.Fast.Sobolev.dot_tail,
    ``LogRank.Square.Fast.Sobolev.up_cost,
    ``LogRank.Square.Fast.Sobolev.interpolation]),
  (``LogRank.Square.Fast.Sobolev.inverse, [
    ``LogRank.Square.Fast.Sobolev.inverse_envelope,
    ``LogRank.Square.Fast.Sobolev.peak_estimate,
    ``LogRank.Square.Fast.Sobolev.tails_le,
    ``LogRank.Square.Fast.Sobolev.term_tail,
    ``LogRank.Square.Fast.Sobolev.update,
    ``LogRank.Square.Fast.Sobolev.direct,
    ``LogRank.Square.Fast.Sobolev.note_estimate,
    ``LogRank.Square.Fast.Sobolev.mixed_price,
    ``LogRank.Square.Fast.Sobolev.blend_bound,
    ``LogRank.Square.Fast.Sobolev.stack_change,
    ``LogRank.Square.Fast.Sobolev.join_cost,
    ``LogRank.Square.Fast.Sobolev.ratio_row,
    ``LogRank.Square.Fast.Sobolev.ratio_tail,
    ``LogRank.Square.Fast.Sobolev.tail_sum,
    ``LogRank.Square.Fast.Sobolev.w_inv,
    ``LogRank.Square.Fast.Sobolev.output_price,
    ``LogRank.Square.Fast.Sobolev.read_price,
    ``LogRank.Square.Fast.Sobolev.perturb,
    ``LogRank.Square.Fast.Sobolev.output_le,
    ``LogRank.Square.Fast.Sobolev.band_price,
    ``LogRank.Square.Fast.Sobolev.energy_ge,
    ``LogRank.Square.Fast.Sobolev.genuine,
    ``LogRank.Square.Fast.Sobolev.dot_bound,
    ``LogRank.Square.Fast.Sobolev.dot_tail,
    ``LogRank.Square.Fast.Sobolev.up_cost,
    ``LogRank.Square.Fast.Sobolev.interpolation]),
  (``LogRank.Square.Fast.Sobolev.product, [
    ``LogRank.Square.Fast.Sobolev.join_cost,
    ``LogRank.Square.Fast.Sobolev.ratio_row,
    ``LogRank.Square.Fast.Sobolev.tail_sum]),
  (``LogRank.ThinRun.leading, [
    ``LogRank.Rollover.convert,
    ``LogRank.Precision.radix,
    ``LogRank.Slope.feasible,
    ``LogRank.ThinRun.exponent_bound,
    ``LogRank.ThinRun.rounded,
    ``LogRank.ThinRun.discrete,
    ``LogRank.ThinRun.budget,
    ``LogRank.ThinRun.retain,
    ``LogRank.ThinRun.step,
    ``LogRank.ThinRun.lift_price,
    ``LogRank.ThinRun.inject,
    ``LogRank.ThinRun.last,
    ``LogRank.ThinRun.letters,
    ``LogRank.ThinRun.alphabet,
    ``LogRank.ThinRun.marks,
    ``LogRank.ThinRun.terminal,
    ``LogRank.ThinRun.after_clip,
    ``LogRank.ThinRun.start,
    ``LogRank.ThinRun.initial,
    ``LogRank.ThinRun.iterate,
    ``LogRank.ThinRun.Run.schedule,
    ``LogRank.ThinRun.Run.ramp,
    ``LogRank.ThinRun.Run.block,
    ``LogRank.ThinRun.refit,
    ``LogRank.QuadraticScale.unscale,
    ``LogRank.QuadraticScale.powers,
    ``LogRank.QuadraticScale.tolerance_price,
    ``LogRank.QuadraticScale.price,
    ``LogRank.ThinRun.blocks,
    ``LogRank.Precision.protocol_bound,
    ``LogRank.Precision.charge_bound,
    ``LogRank.Beacon.masked,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.MatchScale.select,
    ``LogRank.MatchScale.advance,
    ``LogRank.MatchScale.crossed_contraction_supported,
    ``LogRank.MatchScale.crossed_contraction_cut,
    ``LogRank.MatchScale.crossed_contraction_rank,
    ``LogRank.MatchScale.impossible,
    ``LogRank.MatchScale.Witness.sketch,
    ``LogRank.MatchScale.detector_stage,
    ``LogRank.MatchScale.choose,
    ``LogRank.MatchScale.level,
    ``LogRank.MatchScale.threshold,
    ``LogRank.MatchScale.rare,
    ``LogRank.MatchScale.match_error,
    ``LogRank.MatchScale.match_cost,
    ``LogRank.MatchScale.independent_cost,
    ``LogRank.MatchScale.rank_bound,
    ``LogRank.MatchScale.slots,
    ``LogRank.MatchScale.missing,
    ``LogRank.MatchScale.descent,
    ``LogRank.MatchScale.length_le,
    ``LogRank.Square.Fast.Sobolev.inverse,
    ``LogRank.Square.Fast.Sobolev.inverse_envelope,
    ``LogRank.Square.Fast.Sobolev.peak_estimate,
    ``LogRank.Square.Fast.Sobolev.tails_le,
    ``LogRank.Square.Fast.Sobolev.term_tail,
    ``LogRank.Square.Fast.Sobolev.update,
    ``LogRank.Square.Fast.Sobolev.direct,
    ``LogRank.Square.Fast.Sobolev.note_estimate,
    ``LogRank.Square.Fast.Sobolev.mixed_price,
    ``LogRank.Square.Fast.Sobolev.blend_bound,
    ``LogRank.Square.Fast.Sobolev.stack_change,
    ``LogRank.Square.Fast.Sobolev.join_cost,
    ``LogRank.Square.Fast.Sobolev.ratio_row,
    ``LogRank.Square.Fast.Sobolev.ratio_tail,
    ``LogRank.Square.Fast.Sobolev.tail_sum,
    ``LogRank.Square.Fast.Sobolev.w_inv,
    ``LogRank.Square.Fast.Sobolev.output_price,
    ``LogRank.Square.Fast.Sobolev.read_price,
    ``LogRank.Square.Fast.Sobolev.perturb,
    ``LogRank.Square.Fast.Sobolev.output_le,
    ``LogRank.Square.Fast.Sobolev.band_price,
    ``LogRank.Square.Fast.Sobolev.energy_ge,
    ``LogRank.Square.Fast.Sobolev.genuine,
    ``LogRank.Square.Fast.Sobolev.dot_bound,
    ``LogRank.Square.Fast.Sobolev.dot_tail,
    ``LogRank.Square.Fast.Sobolev.up_cost,
    ``LogRank.Square.Fast.Sobolev.interpolation,
    ``LogRank.WeightToll.one,
    ``LogRank.WeightToll.small,
    ``LogRank.WeightToll.down,
    ``LogRank.WeightToll.recur,
    ``LogRank.WeightToll.eval_grow,
    ``LogRank.WeightToll.cost_step,
    ``LogRank.WeightToll.bond,
    ``LogRank.WeightToll.advance,
    ``LogRank.WeightToll.next_bound,
    ``LogRank.WeightToll.passes,
    ``LogRank.WeightToll.large,
    ``LogRank.WeightToll.enough,
    ``LogRank.WeightToll.scaled,
    ``LogRank.WeightToll.forward,
    ``LogRank.WeightToll.initial,
    ``LogRank.WeightToll.relax,
    ``LogRank.WeightToll.shift,
    ``LogRank.WeightToll.active,
    ``LogRank.Grade.TraceCap.broad_band_bound,
    ``LogRank.Grade.TraceCap.recover,
    ``LogRank.Grade.TraceCap.project,
    ``LogRank.Grade.TraceCap.watched_measure,
    ``LogRank.Grade.TraceCap.broad_close,
    ``LogRank.Grade.TraceCap.tail,
    ``LogRank.Grade.TraceCap.active_snapshot,
    ``LogRank.Grade.TraceCap.screen_short,
    ``LogRank.Grade.TraceCap.keeps,
    ``LogRank.Grade.TraceCap.central_low,
    ``LogRank.Grade.TraceCap.low_left,
    ``LogRank.Grade.TraceCap.cutoff_diff,
    ``LogRank.Grade.TraceCap.supported,
    ``LogRank.Grade.TraceCap.screened_snapshot,
    ``LogRank.Grade.TraceCap.residual,
    ``LogRank.Grade.TraceCap.recover_base,
    ``LogRank.Grade.LinearRecovery.broad_pair_bound,
    ``LogRank.Grade.LinearRecovery.band_damping,
    ``LogRank.ThinRun.old_inject]),
  (``LogRank.ThinRun.discrete, [
    ``LogRank.ThinRun.budget,
    ``LogRank.ThinRun.retain,
    ``LogRank.ThinRun.step,
    ``LogRank.ThinRun.lift_price,
    ``LogRank.ThinRun.inject,
    ``LogRank.ThinRun.last,
    ``LogRank.ThinRun.letters,
    ``LogRank.ThinRun.alphabet,
    ``LogRank.ThinRun.marks,
    ``LogRank.ThinRun.terminal,
    ``LogRank.ThinRun.after_clip,
    ``LogRank.ThinRun.start,
    ``LogRank.ThinRun.initial,
    ``LogRank.ThinRun.iterate,
    ``LogRank.ThinRun.Run.schedule,
    ``LogRank.ThinRun.Run.ramp,
    ``LogRank.ThinRun.Run.block,
    ``LogRank.ThinRun.refit,
    ``LogRank.QuadraticScale.unscale,
    ``LogRank.QuadraticScale.powers,
    ``LogRank.QuadraticScale.tolerance_price,
    ``LogRank.QuadraticScale.price,
    ``LogRank.ThinRun.blocks,
    ``LogRank.Precision.protocol_bound,
    ``LogRank.Precision.charge_bound,
    ``LogRank.Beacon.masked,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.MatchScale.select,
    ``LogRank.MatchScale.advance,
    ``LogRank.MatchScale.crossed_contraction_supported,
    ``LogRank.MatchScale.crossed_contraction_cut,
    ``LogRank.MatchScale.crossed_contraction_rank,
    ``LogRank.MatchScale.impossible,
    ``LogRank.MatchScale.Witness.sketch,
    ``LogRank.MatchScale.detector_stage,
    ``LogRank.MatchScale.choose,
    ``LogRank.MatchScale.level,
    ``LogRank.MatchScale.threshold,
    ``LogRank.MatchScale.rare,
    ``LogRank.MatchScale.match_error,
    ``LogRank.MatchScale.match_cost,
    ``LogRank.MatchScale.independent_cost,
    ``LogRank.MatchScale.rank_bound,
    ``LogRank.MatchScale.slots,
    ``LogRank.MatchScale.missing,
    ``LogRank.MatchScale.descent,
    ``LogRank.MatchScale.length_le,
    ``LogRank.Square.Fast.Sobolev.inverse,
    ``LogRank.Square.Fast.Sobolev.inverse_envelope,
    ``LogRank.Square.Fast.Sobolev.peak_estimate,
    ``LogRank.Square.Fast.Sobolev.tails_le,
    ``LogRank.Square.Fast.Sobolev.term_tail,
    ``LogRank.Square.Fast.Sobolev.update,
    ``LogRank.Square.Fast.Sobolev.direct,
    ``LogRank.Square.Fast.Sobolev.note_estimate,
    ``LogRank.Square.Fast.Sobolev.mixed_price,
    ``LogRank.Square.Fast.Sobolev.blend_bound,
    ``LogRank.Square.Fast.Sobolev.stack_change,
    ``LogRank.Square.Fast.Sobolev.join_cost,
    ``LogRank.Square.Fast.Sobolev.ratio_row,
    ``LogRank.Square.Fast.Sobolev.ratio_tail,
    ``LogRank.Square.Fast.Sobolev.tail_sum,
    ``LogRank.Square.Fast.Sobolev.w_inv,
    ``LogRank.Square.Fast.Sobolev.output_price,
    ``LogRank.Square.Fast.Sobolev.read_price,
    ``LogRank.Square.Fast.Sobolev.perturb,
    ``LogRank.Square.Fast.Sobolev.output_le,
    ``LogRank.Square.Fast.Sobolev.band_price,
    ``LogRank.Square.Fast.Sobolev.energy_ge,
    ``LogRank.Square.Fast.Sobolev.genuine,
    ``LogRank.Square.Fast.Sobolev.dot_bound,
    ``LogRank.Square.Fast.Sobolev.dot_tail,
    ``LogRank.Square.Fast.Sobolev.up_cost,
    ``LogRank.Square.Fast.Sobolev.interpolation,
    ``LogRank.WeightToll.one,
    ``LogRank.WeightToll.small,
    ``LogRank.WeightToll.down,
    ``LogRank.WeightToll.recur,
    ``LogRank.WeightToll.eval_grow,
    ``LogRank.WeightToll.cost_step,
    ``LogRank.WeightToll.bond,
    ``LogRank.WeightToll.advance,
    ``LogRank.WeightToll.next_bound,
    ``LogRank.WeightToll.passes,
    ``LogRank.WeightToll.large,
    ``LogRank.WeightToll.enough,
    ``LogRank.WeightToll.scaled,
    ``LogRank.WeightToll.forward,
    ``LogRank.WeightToll.initial,
    ``LogRank.WeightToll.relax,
    ``LogRank.WeightToll.shift,
    ``LogRank.WeightToll.active,
    ``LogRank.Grade.TraceCap.broad_band_bound,
    ``LogRank.Grade.TraceCap.recover,
    ``LogRank.Grade.TraceCap.project,
    ``LogRank.Grade.TraceCap.watched_measure,
    ``LogRank.Grade.TraceCap.broad_close,
    ``LogRank.Grade.TraceCap.tail,
    ``LogRank.Grade.TraceCap.active_snapshot,
    ``LogRank.Grade.TraceCap.screen_short,
    ``LogRank.Grade.TraceCap.keeps,
    ``LogRank.Grade.TraceCap.central_low,
    ``LogRank.Grade.TraceCap.low_left,
    ``LogRank.Grade.TraceCap.cutoff_diff,
    ``LogRank.Grade.TraceCap.supported,
    ``LogRank.Grade.TraceCap.screened_snapshot,
    ``LogRank.Grade.TraceCap.residual,
    ``LogRank.Grade.TraceCap.recover_base,
    ``LogRank.Grade.LinearRecovery.broad_pair_bound,
    ``LogRank.Grade.LinearRecovery.band_damping,
    ``LogRank.ThinRun.old_inject]),
  (``LogRank.Grade.TraceCap.recover_base, [
    ``LogRank.Grade.TraceCap.broad_band_bound,
    ``LogRank.Grade.TraceCap.recover,
    ``LogRank.Grade.TraceCap.project,
    ``LogRank.Grade.TraceCap.watched_measure,
    ``LogRank.Grade.TraceCap.broad_close,
    ``LogRank.Grade.TraceCap.tail,
    ``LogRank.Grade.TraceCap.active_snapshot,
    ``LogRank.Grade.TraceCap.screen_short,
    ``LogRank.Grade.TraceCap.keeps,
    ``LogRank.Grade.TraceCap.central_low,
    ``LogRank.Grade.TraceCap.low_left,
    ``LogRank.Grade.TraceCap.cutoff_diff,
    ``LogRank.Grade.TraceCap.supported,
    ``LogRank.Grade.TraceCap.screened_snapshot,
    ``LogRank.Grade.TraceCap.residual,
    ``LogRank.Square.Fast.Sobolev.inverse,
    ``LogRank.Grade.LinearRecovery.broad_pair_bound,
    ``LogRank.Grade.LinearRecovery.band_damping]),
  (``LogRank.WeightToll.passes, [
    ``LogRank.WeightToll.next_bound,
    ``LogRank.WeightToll.cost_step,
    ``LogRank.MatchScale.select,
    ``LogRank.MatchScale.crossed_contraction_supported]),
  (``LogRank.ArcRun.leading, [
    ``LogRank.Rollover.convert,
    ``LogRank.Precision.radix,
    ``LogRank.Slope.feasible,
    ``LogRank.ArcRun.exponent_bound,
    ``LogRank.ArcRun.rounded,
    ``LogRank.ArcRun.discrete,
    ``LogRank.ArcRun.budget,
    ``LogRank.ArcRun.retain,
    ``LogRank.ArcRun.step,
    ``LogRank.ArcRun.lift_price,
    ``LogRank.ArcRun.inject,
    ``LogRank.ArcRun.last,
    ``LogRank.ThinRun.letters,
    ``LogRank.ThinRun.alphabet,
    ``LogRank.ArcRun.marks,
    ``LogRank.ArcRun.terminal,
    ``LogRank.ArcRun.after_clip,
    ``LogRank.ArcRun.start,
    ``LogRank.ArcRun.initial,
    ``LogRank.ArcRun.iterate,
    ``LogRank.ArcRun.Run.schedule,
    ``LogRank.ArcRun.Run.ramp,
    ``LogRank.ArcRun.Run.block,
    ``LogRank.ArcRun.refit,
    ``LogRank.QuadraticScale.unscale,
    ``LogRank.QuadraticScale.powers,
    ``LogRank.QuadraticScale.tolerance_price,
    ``LogRank.QuadraticScale.price,
    ``LogRank.ArcRun.blocks,
    ``LogRank.Precision.protocol_bound,
    ``LogRank.Precision.charge_bound,
    ``LogRank.Beacon.masked,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.MatchScale.select,
    ``LogRank.MatchScale.advance,
    ``LogRank.MatchScale.crossed_contraction_supported,
    ``LogRank.MatchScale.crossed_contraction_cut,
    ``LogRank.MatchScale.crossed_contraction_rank,
    ``LogRank.MatchScale.impossible,
    ``LogRank.MatchScale.Witness.sketch,
    ``LogRank.MatchScale.detector_stage,
    ``LogRank.MatchScale.choose,
    ``LogRank.MatchScale.level,
    ``LogRank.MatchScale.threshold,
    ``LogRank.MatchScale.rare,
    ``LogRank.MatchScale.match_error,
    ``LogRank.MatchScale.match_cost,
    ``LogRank.MatchScale.independent_cost,
    ``LogRank.MatchScale.rank_bound,
    ``LogRank.MatchScale.slots,
    ``LogRank.MatchScale.missing,
    ``LogRank.MatchScale.descent,
    ``LogRank.MatchScale.length_le,
    ``LogRank.WeightToll.one,
    ``LogRank.WeightToll.small,
    ``LogRank.WeightToll.down,
    ``LogRank.WeightToll.recur,
    ``LogRank.WeightToll.eval_grow,
    ``LogRank.WeightToll.cost_step,
    ``LogRank.WeightToll.bond,
    ``LogRank.WeightToll.advance,
    ``LogRank.WeightToll.next_bound,
    ``LogRank.WeightToll.passes,
    ``LogRank.WeightToll.large,
    ``LogRank.WeightToll.enough,
    ``LogRank.WeightToll.scaled,
    ``LogRank.WeightToll.forward,
    ``LogRank.WeightToll.initial,
    ``LogRank.WeightToll.relax,
    ``LogRank.WeightToll.shift,
    ``LogRank.WeightToll.active,
    ``LogRank.Grade.ArcCap.broad_band_bound,
    ``LogRank.Grade.ArcCap.recover,
    ``LogRank.Grade.TraceCap.project,
    ``LogRank.Grade.TraceCap.watched_measure,
    ``LogRank.Grade.TraceCap.broad_close,
    ``LogRank.Grade.TraceCap.tail,
    ``LogRank.Grade.TraceCap.active_snapshot,
    ``LogRank.Grade.TraceCap.screen_short,
    ``LogRank.Grade.TraceCap.keeps,
    ``LogRank.Grade.TraceCap.central_low,
    ``LogRank.Grade.TraceCap.low_left,
    ``LogRank.Grade.TraceCap.cutoff_diff,
    ``LogRank.Grade.TraceCap.supported,
    ``LogRank.Grade.TraceCap.screened_snapshot,
    ``LogRank.Grade.TraceCap.residual,
    ``LogRank.Grade.ArcCap.recover_base,
    ``LogRank.ArcRun.old_inject,
    ``LogRank.ArcRun.obs,
    ``LogRank.Grade.ArcCap.band_damping,
    ``LogRank.Square.Fast.Sobolev.blend_bound,
    ``LogRank.Square.Fast.Sobolev.sum_shared,
    ``LogRank.Square.Fast.Sobolev.interpolation,
    ``LogRank.Square.Fast.Arc.weighted_inverse,
    ``LogRank.Square.Fast.Arc.inverse,
    ``LogRank.Square.Fast.Arc.inverse_envelope,
    ``LogRank.Square.Fast.Arc.peak_estimate,
    ``LogRank.Square.Fast.Arc.all_terms,
    ``LogRank.Square.Fast.Arc.full_term,
    ``LogRank.Square.Fast.Arc.direct,
    ``LogRank.Square.Fast.Arc.update,
    ``LogRank.Square.Fast.Arc.permit,
    ``LogRank.Square.Fast.Arc.budget,
    ``LogRank.Square.Fast.Arc.ready,
    ``LogRank.Square.Fast.Arc.drift,
    ``LogRank.Square.Fast.Arc.transport,
    ``LogRank.Square.Fast.Arc.term_budget,
    ``LogRank.Square.Fast.Arc.taylor_budget,
    ``LogRank.Square.Fast.Arc.taylor_four,
    ``LogRank.Square.Fast.Arc.strokes_taylor,
    ``LogRank.Square.Fast.Arc.gain_ratio,
    ``LogRank.Square.Fast.Arc.price_desc,
    ``LogRank.Square.Fast.Arc.weighted_mark,
    ``LogRank.Square.Fast.Arc.marked_bound,
    ``LogRank.Square.Fast.Arc.swap_bound,
    ``LogRank.Square.Fast.Arc.couple_bound,
    ``LogRank.Square.Fast.Arc.bridge_bound,
    ``LogRank.Square.Fast.Arc.bridge_taylor,
    ``LogRank.Square.Fast.Arc.gate_cost,
    ``LogRank.Square.Fast.Arc.gate_change,
    ``LogRank.Square.Fast.Arc.wideStack_diff,
    ``LogRank.Square.Fast.Arc.wideCoupon_full,
    ``LogRank.Square.Fast.Arc.wideCoupon_change,
    ``LogRank.Square.Fast.Arc.wideJoined_change,
    ``LogRank.Square.Fast.Arc.left_wide,
    ``LogRank.Square.Fast.Arc.output_price,
    ``LogRank.Square.Fast.Arc.read_price,
    ``LogRank.Square.Fast.Arc.bent_reads_degree,
    ``LogRank.Square.Fast.Arc.stem_reads_degree,
    ``LogRank.Square.Fast.Arc.stem_energy,
    ``LogRank.Square.Fast.Arc.dot_bound,
    ``LogRank.Square.Fast.Arc.G_change,
    ``LogRank.Square.Fast.Arc.bandMix_symm,
    ``LogRank.Square.Fast.Arc.G_probe,
    ``LogRank.Square.Fast.Arc.G_sq]),
  (``LogRank.ArcRun.discrete, [
    ``LogRank.ArcRun.discrete,
    ``LogRank.ArcRun.budget,
    ``LogRank.ArcRun.retain,
    ``LogRank.ArcRun.step,
    ``LogRank.ArcRun.lift_price,
    ``LogRank.ArcRun.inject,
    ``LogRank.ArcRun.last,
    ``LogRank.ThinRun.letters,
    ``LogRank.ThinRun.alphabet,
    ``LogRank.ArcRun.marks,
    ``LogRank.ArcRun.terminal,
    ``LogRank.ArcRun.after_clip,
    ``LogRank.ArcRun.start,
    ``LogRank.ArcRun.initial,
    ``LogRank.ArcRun.iterate,
    ``LogRank.ArcRun.Run.schedule,
    ``LogRank.ArcRun.Run.ramp,
    ``LogRank.ArcRun.Run.block,
    ``LogRank.ArcRun.refit,
    ``LogRank.QuadraticScale.unscale,
    ``LogRank.QuadraticScale.powers,
    ``LogRank.QuadraticScale.tolerance_price,
    ``LogRank.QuadraticScale.price,
    ``LogRank.ArcRun.blocks,
    ``LogRank.Precision.protocol_bound,
    ``LogRank.Precision.charge_bound,
    ``LogRank.Beacon.masked,
    ``LogRank.Asym.Blocks.protocol,
    ``LogRank.Asym.Blocks.bits,
    ``LogRank.MatchScale.select,
    ``LogRank.MatchScale.advance,
    ``LogRank.MatchScale.crossed_contraction_supported,
    ``LogRank.MatchScale.crossed_contraction_cut,
    ``LogRank.MatchScale.crossed_contraction_rank,
    ``LogRank.MatchScale.impossible,
    ``LogRank.MatchScale.Witness.sketch,
    ``LogRank.MatchScale.detector_stage,
    ``LogRank.MatchScale.choose,
    ``LogRank.MatchScale.level,
    ``LogRank.MatchScale.threshold,
    ``LogRank.MatchScale.rare,
    ``LogRank.MatchScale.match_error,
    ``LogRank.MatchScale.match_cost,
    ``LogRank.MatchScale.independent_cost,
    ``LogRank.MatchScale.rank_bound,
    ``LogRank.MatchScale.slots,
    ``LogRank.MatchScale.missing,
    ``LogRank.MatchScale.descent,
    ``LogRank.MatchScale.length_le,
    ``LogRank.WeightToll.one,
    ``LogRank.WeightToll.small,
    ``LogRank.WeightToll.down,
    ``LogRank.WeightToll.recur,
    ``LogRank.WeightToll.eval_grow,
    ``LogRank.WeightToll.cost_step,
    ``LogRank.WeightToll.bond,
    ``LogRank.WeightToll.advance,
    ``LogRank.WeightToll.next_bound,
    ``LogRank.WeightToll.passes,
    ``LogRank.WeightToll.large,
    ``LogRank.WeightToll.enough,
    ``LogRank.WeightToll.scaled,
    ``LogRank.WeightToll.forward,
    ``LogRank.WeightToll.initial,
    ``LogRank.WeightToll.relax,
    ``LogRank.WeightToll.shift,
    ``LogRank.WeightToll.active,
    ``LogRank.Grade.ArcCap.broad_band_bound,
    ``LogRank.Grade.ArcCap.recover,
    ``LogRank.Grade.TraceCap.project,
    ``LogRank.Grade.TraceCap.watched_measure,
    ``LogRank.Grade.TraceCap.broad_close,
    ``LogRank.Grade.TraceCap.tail,
    ``LogRank.Grade.TraceCap.active_snapshot,
    ``LogRank.Grade.TraceCap.screen_short,
    ``LogRank.Grade.TraceCap.keeps,
    ``LogRank.Grade.TraceCap.central_low,
    ``LogRank.Grade.TraceCap.low_left,
    ``LogRank.Grade.TraceCap.cutoff_diff,
    ``LogRank.Grade.TraceCap.supported,
    ``LogRank.Grade.TraceCap.screened_snapshot,
    ``LogRank.Grade.TraceCap.residual,
    ``LogRank.Grade.ArcCap.recover_base,
    ``LogRank.ArcRun.old_inject,
    ``LogRank.ArcRun.obs,
    ``LogRank.Grade.ArcCap.band_damping,
    ``LogRank.Square.Fast.Sobolev.blend_bound,
    ``LogRank.Square.Fast.Sobolev.sum_shared,
    ``LogRank.Square.Fast.Sobolev.interpolation,
    ``LogRank.Square.Fast.Arc.weighted_inverse,
    ``LogRank.Square.Fast.Arc.inverse,
    ``LogRank.Square.Fast.Arc.inverse_envelope,
    ``LogRank.Square.Fast.Arc.peak_estimate,
    ``LogRank.Square.Fast.Arc.all_terms,
    ``LogRank.Square.Fast.Arc.full_term,
    ``LogRank.Square.Fast.Arc.direct,
    ``LogRank.Square.Fast.Arc.update,
    ``LogRank.Square.Fast.Arc.permit,
    ``LogRank.Square.Fast.Arc.budget,
    ``LogRank.Square.Fast.Arc.ready,
    ``LogRank.Square.Fast.Arc.drift,
    ``LogRank.Square.Fast.Arc.transport,
    ``LogRank.Square.Fast.Arc.term_budget,
    ``LogRank.Square.Fast.Arc.taylor_budget,
    ``LogRank.Square.Fast.Arc.taylor_four,
    ``LogRank.Square.Fast.Arc.strokes_taylor,
    ``LogRank.Square.Fast.Arc.gain_ratio,
    ``LogRank.Square.Fast.Arc.price_desc,
    ``LogRank.Square.Fast.Arc.weighted_mark,
    ``LogRank.Square.Fast.Arc.marked_bound,
    ``LogRank.Square.Fast.Arc.swap_bound,
    ``LogRank.Square.Fast.Arc.couple_bound,
    ``LogRank.Square.Fast.Arc.bridge_bound,
    ``LogRank.Square.Fast.Arc.bridge_taylor,
    ``LogRank.Square.Fast.Arc.gate_cost,
    ``LogRank.Square.Fast.Arc.gate_change,
    ``LogRank.Square.Fast.Arc.wideStack_diff,
    ``LogRank.Square.Fast.Arc.wideCoupon_full,
    ``LogRank.Square.Fast.Arc.wideCoupon_change,
    ``LogRank.Square.Fast.Arc.wideJoined_change,
    ``LogRank.Square.Fast.Arc.left_wide,
    ``LogRank.Square.Fast.Arc.output_price,
    ``LogRank.Square.Fast.Arc.read_price,
    ``LogRank.Square.Fast.Arc.bent_reads_degree,
    ``LogRank.Square.Fast.Arc.stem_reads_degree,
    ``LogRank.Square.Fast.Arc.stem_energy,
    ``LogRank.Square.Fast.Arc.dot_bound,
    ``LogRank.Square.Fast.Arc.G_change,
    ``LogRank.Square.Fast.Arc.bandMix_symm,
    ``LogRank.Square.Fast.Arc.G_probe,
    ``LogRank.Square.Fast.Arc.G_sq]),
  (``LogRank.Square.Fast.Arc.inverse, [
    ``LogRank.Square.Fast.Arc.all_terms,
    ``LogRank.Square.Fast.Arc.full_term,
    ``LogRank.Square.Fast.Arc.direct,
    ``LogRank.Square.Fast.Arc.update,
    ``LogRank.Square.Fast.Arc.permit,
    ``LogRank.Square.Fast.Arc.budget,
    ``LogRank.Square.Fast.Arc.ready,
    ``LogRank.Square.Fast.Arc.drift,
    ``LogRank.Square.Fast.Arc.transport,
    ``LogRank.Square.Fast.Arc.term_budget,
    ``LogRank.Square.Fast.Arc.taylor_budget,
    ``LogRank.Square.Fast.Arc.taylor_four,
    ``LogRank.Square.Fast.Arc.strokes_taylor,
    ``LogRank.Square.Fast.Arc.gain_ratio,
    ``LogRank.Square.Fast.Arc.price_desc,
    ``LogRank.Square.Fast.Arc.weighted_mark,
    ``LogRank.Square.Fast.Arc.marked_bound,
    ``LogRank.Square.Fast.Arc.swap_bound,
    ``LogRank.Square.Fast.Arc.couple_bound,
    ``LogRank.Square.Fast.Arc.bridge_bound,
    ``LogRank.Square.Fast.Arc.bridge_taylor,
    ``LogRank.Square.Fast.Arc.gate_cost,
    ``LogRank.Square.Fast.Arc.gate_change,
    ``LogRank.Square.Fast.Arc.wideStack_diff,
    ``LogRank.Square.Fast.Arc.wideCoupon_full,
    ``LogRank.Square.Fast.Arc.wideCoupon_change,
    ``LogRank.Square.Fast.Arc.wideJoined_change,
    ``LogRank.Square.Fast.Arc.left_wide,
    ``LogRank.Square.Fast.Arc.output_price,
    ``LogRank.Square.Fast.Arc.read_price,
    ``LogRank.Square.Fast.Arc.bent_reads_degree,
    ``LogRank.Square.Fast.Arc.stem_reads_degree,
    ``LogRank.Square.Fast.Arc.stem_energy,
    ``LogRank.Square.Fast.Arc.dot_bound,
    ``LogRank.Square.Fast.Arc.G_change,
    ``LogRank.Square.Fast.Arc.bandMix_symm,
    ``LogRank.Square.Fast.Arc.G_probe,
    ``LogRank.Square.Fast.Arc.G_sq]),
  (``LogRank.Grade.ArcCap.recover_base, [
    ``LogRank.Grade.ArcCap.broad_band_bound,
    ``LogRank.Grade.ArcCap.band_damping,
    ``LogRank.Grade.TraceCap.broad_close,
    ``LogRank.Grade.TraceCap.project,
    ``LogRank.Grade.TraceCap.watched_measure])]

private def expected : List (Name × List Name) :=
  [checkList0, checkList1, checkList2, checkList3, checkList4, checkList5, checkList6, checkList7, checkList8, checkList9, checkList10, checkList11, checkList12, checkList13, checkList14, checkList15, checkList16, checkList17, checkList18, checkList19, checkList20, checkList21, checkList22, checkList23, checkList24, checkList25, checkList26, checkList27, checkList28].flatten

private def inProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i]!
  return (`LogRank).isPrefixOf m || (`PolygonXC).isPrefixOf m || (`StructureCompetition).isPrefixOf m

private def checkProof (env : Environment) (root : Name) (deps : List Name) :
    Elab.Command.CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut work := [root]
  while let n :: todo := work do
    work := todo
    if seen.contains n then continue
    seen := seen.insert n
    if !inProject env n then continue
    let some info := env.find? n | throwError "Missing declaration {n}"
    if let some e := info.value? true then
      for d in e.getUsedConstants do
        if !seen.contains d then work := d :: work
  if [``LogRank.Asym.directional, ``LogRank.Asym.window, ``LogRank.Asym.uniform,
      ``LogRank.Asym.uniform_lower, ``LogRank.Asym.sizes, ``LogRank.Asym.rank_only,
      ``LogRank.Refine.leading,
      ``LogRank.Refine.compare,
      ``LogRank.Refine.uniform,
      ``LogRank.Refine.eventual,
      ``LogRank.Refine.discrete,
      ``LogRank.Refine.corrected].contains root then
    for prior in [``LogRank.Rounds.subpolynomial, ``LogRank.Grade.uniform, ``LogRank.Tuned.uniform,
        ``LogRank.StatePick.uniform, ``LogRank.Turns.general, ``LogRank.Turns.slice,
        ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Rollover.uniform,
      ``LogRank.Rollover.leading,
      ``LogRank.Rollover.corrected,
      ``LogRank.Ribbon.discrete,
      ``LogRank.Beacon.masked,
      ``LogRank.Jet.SharpCross.crossed_contraction_supported,
      ``LogRank.Ribbon.passes_of_power].contains root then
    for prior in [``LogRank.Rounds.subpolynomial, ``LogRank.Grade.uniform, ``LogRank.Tuned.uniform,
        ``LogRank.StatePick.uniform, ``LogRank.Turns.general, ``LogRank.Turns.slice,
        ``LogRank.Refine.discrete, ``LogRank.Refine.corrected, ``LogRank.Refine.uniform,
        ``LogRank.StatePick.conflict, ``LogRank.StatePick.choose_set,
        ``LogRank.Jet.crossed_contraction_rank,
        ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Slope.leading,
      ``LogRank.Slope.discrete,
      ``LogRank.Slope.refit,
      ``LogRank.Grade.DoubleMark.Strong.recover_base,
      ``LogRank.Square.Fast.DoubleMark.Strong.inverse].contains root then
    for prior in [``LogRank.Rounds.subpolynomial,
      ``LogRank.Grade.uniform,
      ``LogRank.Tuned.uniform,
      ``LogRank.StatePick.uniform,
      ``LogRank.Turns.general,
      ``LogRank.Turns.slice,
      ``LogRank.Refine.discrete,
      ``LogRank.Refine.corrected,
      ``LogRank.Refine.uniform,
      ``LogRank.Ribbon.discrete,
      ``LogRank.Rollover.corrected,
      ``LogRank.Rollover.leading,
      ``LogRank.Rollover.uniform,
      ``LogRank.Grade.recover,
      ``LogRank.Grade.DoubleMark.recover,
      ``LogRank.Square.Fast.DoubleMark.inverse,
      ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Fork.ranked, ``LogRank.Fork.dispersion, ``LogRank.Fork.cross].contains root then
    for prior in [``LogRank.Rounds.subpolynomial, ``LogRank.Grade.uniform, ``LogRank.Tuned.uniform,
        ``LogRank.Slope.leading, ``LogRank.Beacon.masked,
        ``LogRank.Jet.SharpCross.crossed_contraction_supported,
        ``LogRank.Jet.crossed_contraction_rank, ``LogRank.StatePick.uniform,
        ``LogRank.Spread.protocol_bound, ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Prism.rich, ``LogRank.Prism.tree, ``LogRank.Prism.stage].contains root then
    for prior in [``LogRank.Fork.ranked, ``LogRank.Fork.cross, ``LogRank.Rounds.subpolynomial,
        ``LogRank.Grade.uniform, ``LogRank.Tuned.uniform,
        ``LogRank.Slope.leading, ``LogRank.Beacon.masked,
        ``LogRank.Jet.SharpCross.crossed_contraction_supported,
        ``LogRank.Jet.crossed_contraction_rank, ``LogRank.StatePick.uniform,
        ``LogRank.Spread.protocol_bound, ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Halo.amplify, ``LogRank.Halo.cube_rms, ``LogRank.Halo.walsh_lower].contains root then
    for prior in [``LogRank.Prism.rich, ``LogRank.Fork.ranked, ``LogRank.Fork.dispersion,
        ``LogRank.Slope.leading, ``LogRank.Beacon.masked,
        ``LogRank.Weave.whole, ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Layers.full_read, ``LogRank.Layers.threshold, ``LogRank.Layers.cube_trace].contains root then
    for prior in [``LogRank.Halo.amplify, ``LogRank.Halo.cube_log, ``LogRank.Halo.walsh_lower,
        ``LogRank.Prism.rich, ``LogRank.Fork.dispersion, ``LogRank.Slope.leading,
        ``LogRank.Beacon.masked, ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Shell.trade, ``LogRank.Shell.noise_all, ``LogRank.Layers.extremal_protocol].contains root then
    for prior in [``LogRank.Halo.amplify, ``LogRank.Halo.cube_rms, ``LogRank.Halo.walsh_lower,
        ``LogRank.Prism.rich, ``LogRank.Slope.leading, ``LogRank.Beacon.masked,
        ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Rigid.dichotomy, ``LogRank.Rigid.either_side, ``LogRank.Layers.Split.bound].contains root then
    for prior in [``LogRank.Layers.full_read, ``LogRank.Layers.rigid_protocol, ``LogRank.Halo.amplify, ``LogRank.Shell.trade,
        ``LogRank.Slope.leading, ``LogRank.Beacon.masked, ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Readout.cube_competition, ``LogRank.Readout.protocol, ``LogRank.Photon.Branch.width, ``LogRank.Photon.easy].contains root then
    for prior in [``LogRank.Shell.trade, ``LogRank.Shell.shattered, ``LogRank.Halo.cube_rms, ``LogRank.Halo.walsh_lower,
        ``LogRank.Layers.threshold, ``LogRank.Layers.full_read, ``LogRank.Rigid.dichotomy,
        ``LogRank.Slope.leading, ``LogRank.Beacon.masked, ``LogRank.Mail.book_value] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Echo.alternative, ``LogRank.Echo.both, ``LogRank.Echo.projection, ``LogRank.Echo.shift].contains root then
    for prior in [``LogRank.Slope.leading, ``LogRank.Beacon.masked, ``LogRank.Readout.cube_competition, ``LogRank.Readout.protocol,
        ``LogRank.Photon.easy, ``LogRank.Rigid.clique_protocol, ``LogRank.Prism.rich] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Bracket.alternative, ``LogRank.Bracket.multiple, ``LogRank.Bracket.universal].contains root then
    for prior in [``LogRank.Slope.leading, ``LogRank.Beacon.masked, ``LogRank.Readout.cube_competition, ``LogRank.Readout.protocol,
        ``LogRank.Echo.both, ``LogRank.Echo.alternative, ``LogRank.Echo.sample, ``LogRank.Echo.hit, ``LogRank.Bracket.inner, ``LogRank.Bracket.finite] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.SpanList.alternative, ``LogRank.SpanList.bases, ``LogRank.SpanList.simultaneously].contains root then
    for prior in [``LogRank.Bracket.alternative, ``LogRank.Bracket.finite, ``LogRank.Slope.leading, ``LogRank.Beacon.masked,
        ``LogRank.Echo.both, ``LogRank.Echo.alternative, ``LogRank.Readout.cube_competition, ``LogRank.Readout.protocol] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Braid.alternative, ``LogRank.Braid.basis, ``LogRank.Braid.tests].contains root then
    for prior in [``LogRank.Slope.leading, ``LogRank.Beacon.masked, ``LogRank.Echo.alternative, ``LogRank.Bracket.alternative, ``LogRank.SpanList.alternative,
        ``LogRank.Readout.cube_competition, ``LogRank.Readout.protocol, ``LogRank.Bracket.multiple, ``LogRank.Echo.both] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Glide.alternative, ``LogRank.Glide.large, ``LogRank.Glide.choose].contains root then
    for prior in [``LogRank.Slope.leading, ``LogRank.Beacon.masked, ``LogRank.Bracket.alternative, ``LogRank.SpanList.alternative,
        ``LogRank.Braid.alternative, ``LogRank.Braid.rules, ``LogRank.Braid.binary, ``LogRank.Braid.axis, ``LogRank.Braid.multiply, ``LogRank.Bracket.multiple, ``LogRank.Echo.both] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Oracle.alternative, ``LogRank.Oracle.menu, ``LogRank.Latch.basis].contains root then
    for prior in [``LogRank.Slope.leading, ``LogRank.Beacon.masked, ``LogRank.Bracket.alternative, ``LogRank.SpanList.alternative, ``LogRank.Braid.alternative,
        ``LogRank.Glide.alternative, ``LogRank.Glide.large, ``LogRank.Braid.sampling, ``LogRank.Braid.multiply, ``LogRank.Bracket.multiple, ``LogRank.Echo.both] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Pledge.alternative, ``LogRank.Pledge.actual, ``LogRank.Pledge.independent].contains root then
    for prior in [``LogRank.Slope.leading, ``LogRank.Beacon.masked, ``LogRank.Braid.alternative, ``LogRank.Bracket.alternative, ``LogRank.SpanList.alternative,
        ``LogRank.Oracle.alternative, ``LogRank.Oracle.collapse, ``LogRank.Oracle.fixed, ``LogRank.Oracle.menu, ``LogRank.Oracle.classify, ``LogRank.Oracle.tree, ``LogRank.Glide.alternative] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.Precision.leading, ``LogRank.Precision.discrete, ``LogRank.MatchScale.crossed_contraction_supported].contains root then
    for prior in [``LogRank.Slope.leading, ``LogRank.Slope.discrete, ``LogRank.Slope.step, ``LogRank.Ribbon.discrete, ``LogRank.Ribbon.passes_of_power, ``LogRank.Rollover.leading, ``LogRank.Jet.SharpCross.crossed_contraction_supported, ``LogRank.Grade.SharpCross.advance, ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.QuadraticScale.leading, ``LogRank.QuadraticScale.discrete, ``LogRank.Grade.LinearRecovery.recover_base, ``LogRank.Square.Fast.Sobolev.inverse].contains root then
    for prior in [``LogRank.Precision.leading, ``LogRank.Precision.discrete, ``LogRank.Precision.step, ``LogRank.Slope.leading, ``LogRank.Slope.discrete, ``LogRank.Slope.step,
        ``LogRank.Slope.refit, ``LogRank.Grade.DoubleMark.Strong.recover_base, ``LogRank.Square.Fast.DoubleMark.Strong.inverse, ``LogRank.Square.Fast.DoubleMark.inverse,
        ``LogRank.Rollover.leading, ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.ThinRun.leading, ``LogRank.ThinRun.discrete, ``LogRank.Grade.TraceCap.recover_base, ``LogRank.WeightToll.passes].contains root then
    for prior in [``LogRank.Precision.leading, ``LogRank.Precision.discrete, ``LogRank.Precision.step, ``LogRank.Slope.leading, ``LogRank.Slope.discrete, ``LogRank.Slope.step,
        ``LogRank.Slope.refit, ``LogRank.Grade.DoubleMark.Strong.recover_base, ``LogRank.Square.Fast.DoubleMark.Strong.inverse, ``LogRank.Square.Fast.DoubleMark.inverse,
        ``LogRank.QuadraticScale.leading, ``LogRank.QuadraticScale.discrete, ``LogRank.QuadraticScale.step, ``LogRank.QuadraticScale.refit, ``LogRank.Grade.LinearRecovery.recover_base,
        ``LogRank.Grade.broad_close, ``LogRank.Grade.broad_snapshot, ``LogRank.MatchScale.passes, ``LogRank.Rollover.leading, ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"

  if [``LogRank.ArcRun.leading, ``LogRank.ArcRun.discrete, ``LogRank.Square.Fast.Arc.inverse].contains root then
    for prior in [``LogRank.ThinRun.leading, ``LogRank.ThinRun.discrete, ``LogRank.ThinRun.step, ``LogRank.ThinRun.refit, ``LogRank.Grade.TraceCap.recover_base,
        ``LogRank.QuadraticScale.leading, ``LogRank.QuadraticScale.discrete, ``LogRank.QuadraticScale.refit, ``LogRank.Precision.leading, ``LogRank.Slope.leading, ``LogRank.Grade.LinearRecovery.recover_base,
        ``LogRank.Square.Fast.Sobolev.inverse, ``LogRank.Square.Fast.Sobolev.peak_estimate, ``LogRank.Square.Fast.DoubleMark.Strong.inverse, ``LogRank.Rollover.leading,
        ``StructureCompetition.W_le_iff_closed_nbhd_cover] do
      if seen.contains prior then throwError "Unexpected dependency {root} -> {prior}"
      logInfo m!"EXCLUDES {root} -> {prior}"
  for dep in deps do
    unless seen.contains dep do throwError "Missing proof dependency {root} -> {dep}"
    logInfo m!"PROOF {root} -> {dep}"

set_option maxHeartbeats 120000000 in
run_cmd
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  let mut mods : Nat := 0
  let mut thms : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !((`LogRank).isPrefixOf m || (`PolygonXC).isPrefixOf m || (`StructureCompetition).isPrefixOf m) then continue
    mods := mods + 1
    logInfo m!"MODULE {m}"
    for n in data.constNames do
      let some info := env.find? n | throwError "Missing declaration {n}"
      if info.isTheorem then thms := thms + 1
      let axs ← collectAxioms n
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unapproved dependency {n} -> {ax}"
      count := count + 1
  unless count > 0 ∧ thms > 0 do throwError "Empty project audit"
  for (n, ds) in expected do
    checkProof env n ds
  logInfo m!"PASS {mods} modules, {count} declarations, {thms} theorem constants"
