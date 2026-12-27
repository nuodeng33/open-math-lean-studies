import RA18

open Lean

#print axioms RA18.valid_iff
#print axioms RA18.basic_product
#print axioms RA18.one_direction
#print axioms RA18.counting_product
#print axioms RA18.no_strict_scalar_gap
#print axioms RA18.Prices.simultaneous
#print axioms RA18.floor_block
#print axioms RA18.full_cost_other
#print axioms RA18.menu_misses
#print axioms RA18.incomplete
#print axioms RA18.zero_iff
#print axioms RA18.last_value
#print axioms RA18.Weight.uniform
#print axioms RA18.Weight.weighted_of_original
#print axioms RA18.Weight.original_iff_weighted
#print axioms RA18.Weight.independent_support
#print axioms RA18.Weight.support_card
#print axioms RA18.Weight.original_iff_sparse
#print axioms RA18.Weight.original_iff_unit
#print axioms RA18.Weight.original_iff_strict
#print axioms RA18.Weight.boundary_iff
#print axioms RA18.Weight.boundary_drop
#print axioms RA18.Weight.feasible_compact
#print axioms RA18.Weight.costs_compact
#print axioms RA18.Weight.failing_iff
#print axioms RA18.Weight.minimum_exists
#print axioms RA18.Weight.contact_spans
#print axioms RA18.Weight.Effective.proportional
#print axioms RA18.Weight.contact_count
#print axioms RA18.Weight.total_contacts
#print axioms RA18.Weight.failure_iff_contacts
#print axioms RA18.Weight.paired_exists
#print axioms RA18.Weight.Paired.identity
#print axioms RA18.Weight.Paired.win_iff
#print axioms RA18.Weight.Paired.zero
#print axioms RA18.Weight.Paired.lost
#print axioms RA18.Weight.obstructed_lower
#print axioms RA18.Weight.Extremal.size
#print axioms RA18.Weight.Extremal.rank
#print axioms RA18.Weight.Extremal.six
#print axioms RA18.Weight.Extremal.dual
#print axioms RA18.Weight.obstruction_iff
#print axioms RA18.Weight.weighted_one
#print axioms RA18.Weight.weighted_two
#print axioms RA18.Weight.triple_reduction
#print axioms RA18.Weight.rank_or_corank_two
#print axioms RA18.Weight.rank_or_corank_three
#print axioms RA18.Weight.line_threshold
#print axioms RA18.Weight.axes_intrinsic
#print axioms RA18.Weight.axes_span
#print axioms RA18.Weight.contact_menu
#print axioms RA18.Weight.contact_euclidean
#print axioms RA18.Weight.failure_iff_menu
#print axioms RA18.Weight.Clique.lower
#print axioms RA18.Weight.Clique.normalized
#print axioms RA18.Weight.missing_deletion
#print axioms RA18.Weight.missing_extension
#print axioms RA18.Weight.row_gap
#print axioms RA18.Weight.col_gap
#print axioms RA18.Weight.multiple_exchange
#print axioms RA18.Weight.multiple_exit
#print axioms RA18.Weight.positive_price
#print axioms RA18.Weight.price_sum
#print axioms RA18.Weight.tighten
#print axioms RA18.Weight.neutral
#print axioms RA18.Weight.prices
#print axioms RA18.Weight.TightMin.units
#print axioms RA18.Weight.Extremal.unit_partner
#print axioms RA18.Weight.failure_iff_unit_rows
#print axioms RA18.Weight.unit_reduction
#print axioms RA18.Weight.unit_triple
#print axioms RA18.Weight.unit_three_suffices
#print axioms RA18.Weight.paired_units
#print axioms RA18.Weight.three_iff_pair
#print axioms RA18.Weight.Minimum.move_support
#print axioms RA18.Weight.Minimum.no_drift
#print axioms RA18.Weight.Minimum.read_all
#print axioms RA18.Weight.Minimum.read_prices
#print axioms RA18.Weight.Minimum.label_count
#print axioms RA18.Weight.nonneg_price
#print axioms RA18.Weight.Joint.no_descent
#print axioms RA18.Weight.Joint.certificate
#print axioms RA18.Weight.Joint.decompose
#print axioms RA18.Weight.Joint.Certificate.parseval
#print axioms RA18.Weight.Joint.Certificate.linear
#print axioms RA18.Weight.Joint.Certificate.direction
#print axioms RA18.Weight.Joint.Certificate.by_label
#print axioms RA18.Weight.Joint.Certificate.price_total
#print axioms RA18.Weight.Link.price_cut
#print axioms RA18.Weight.Link.outside
#print axioms RA18.Weight.Link.detected
#print axioms RA18.Weight.Link.tangent_restrict
#print axioms RA18.Weight.Link.tangent
#print axioms RA18.Weight.Link.two_signs
#print axioms RA18.Weight.Link.same_cap
#print axioms RA18.Weight.Link.finite_misses
#print axioms RA18.Weight.Link.hits_at
#print axioms RA18.Weight.Link.hits_le
#print axioms RA18.Weight.Link.count
#print axioms RA18.Weight.Link.weak_cover
#print axioms RA18.Weight.Link.strict_cover
#print axioms RA18.Weight.Link.zero_menu
#print axioms RA18.Weight.Link.threshold
#print axioms RA18.Weight.Link.rank_three_menu
#print axioms RA18.Weight.Side.positive_plane
#print axioms RA18.Weight.Side.complement_inertia
#print axioms RA18.Weight.extremal_tested
#print axioms RA18.Weight.three_iff_tested
#print axioms RA18.Weight.Positive.leverage
#print axioms RA18.Weight.Positive.positive_null
#print axioms RA18.Weight.Positive.exchange
#print axioms RA18.Weight.Positive.lower
#print axioms RA18.Weight.Positive.total_gain
#print axioms RA18.Weight.Positive.BasisRows.exchange
#print axioms RA18.Weight.Positive.no_spread
#print axioms RA18.Weight.Index.mode_of_not_two
#print axioms RA18.Weight.Index.normal_failure
#print axioms RA18.Weight.Index.choose_one
#print axioms RA18.Weight.Index.prices_exist
#print axioms RA18.Weight.Index.Prices.centered
#print axioms RA18.Weight.Index.Prices.X_orthogonal_B
#print axioms RA18.Weight.Index.Prices.TX_sq
#print axioms RA18.Weight.Index.Prices.TB_sq
#print axioms RA18.Weight.Index.acute
#print axioms RA18.Weight.Index.Prices.exterior
#print axioms RA18.Weight.Index.Prices.interior
#print axioms RA18.Weight.Index.Normal.single
#print axioms RA18.Weight.Index.Prices.lower_column
#print axioms RA18.Weight.Index.Normal.upper_column
#print axioms RA18.Weight.Index.Normal.nonneg
#print axioms RA18.Weight.Index.Normal.covers
#print axioms RA18.Weight.Index.Normal.overlaps
#print axioms RA18.Weight.Index.Normal.impossible
#print axioms RA18.Weight.Minimum.exterior_two
#print axioms RA18.Weight.plane_kernel
#print axioms RA18.Weight.complement_line
#print axioms RA18.Weight.both_lines
#print axioms RA18.Weight.obstruction_iff_planes
#print axioms RA18.Weight.Saturated.witnesses
#print axioms RA18.Weight.Saturated.not_flat
#print axioms RA18.Weight.Saturated.rank_lt
#print axioms RA18.Weight.Saturated.kernel_iff
#print axioms RA18.Weight.Saturated.coordinates
#print axioms RA18.Weight.Saturated.slack_eval
#print axioms RA18.Weight.Saturated.replace
#print axioms RA18.Weight.Saturated.outside
#print axioms RA18.Weight.Saturated.inside
#print axioms RA18.Weight.Saturated.impossible
#print axioms RA18.Weight.Saturated.young
#print axioms RA18.Weight.Saturated.credit_pos
#print axioms RA18.Weight.Saturated.head_pos
#print axioms RA18.Weight.Saturated.gains
#print axioms RA18.Weight.Saturated.choose
#print axioms RA18.Weight.Saturated.extremal
#print axioms RA18.Weight.Saturated.rank_bound
#print axioms RA18.Weight.Saturated.rank_one_spans
#print axioms RA18.Weight.Saturated.three

#print axioms RA18.Weight.Minimum.universal_two
#print axioms RA18.Weight.Minimum.balanced_two
#print axioms RA18.Weight.Universal.Data.failed
#print axioms RA18.Weight.Universal.Data.relation
#print axioms RA18.Weight.Universal.Data.total
#print axioms RA18.Weight.Universal.contract
#print axioms RA18.Weight.Universal.projected
#print axioms RA18.Weight.Universal.Data.cap
#print axioms RA18.Weight.Universal.Data.domination
#print axioms RA18.Weight.Universal.Data.cross
#print axioms RA18.Weight.Universal.Data.pay_sq
#print axioms RA18.Weight.Universal.Data.variance
#print axioms RA18.Weight.Universal.exists_data
#print axioms RA18.Weight.Cubic.symmetric
#print axioms RA18.Weight.Cubic.plane
#print axioms RA18.Weight.Cubic.scalar_det
#print axioms RA18.Weight.Cubic.negative
#print axioms RA18.Weight.Cubic.neg_at
#print axioms RA18.Weight.Cubic.strictly_negative
#print axioms RA18.Weight.Cubic.no_selection
#print axioms RA18.Weight.Cubic.full
#print axioms RA18.Weight.Cubic.failure
#print axioms RA18.Weight.Cubic.good
#print axioms RA18.Weight.Cubic.isOpen_good
#print axioms RA18.Weight.Cubic.dense
#print axioms RA18.Weight.Cubic.check_iff
#print axioms RA18.Weight.Cubic.failure_iff_rat
#print axioms RA18.Weight.Cubic.copies_pos
#print axioms RA18.Weight.Cubic.copies_eq
#print axioms RA18.Weight.Cubic.size_lt
#print axioms RA18.Weight.Cubic.size_lower
#print axioms RA18.Weight.Cubic.from_counts
#print axioms RA18.Weight.Cubic.original_rank_three
#print axioms RA18.Weight.Cubic.through_three
#print axioms RA18.Weight.obstruction_iff_universal
#print axioms RA18.Weight.Minimum.triple_line
#print axioms RA18.Weight.Minimum.triple_pair
#print axioms RA18.Weight.Minimum.all_contacts
#print axioms RA18.Weight.Universal.single_gain
#print axioms RA18.Weight.Universal.witness_pair
#print axioms RA18.Weight.Minimum.nonpositive_bound
#print axioms RA18.Weight.Minimum.deletion
#print axioms RA18.Weight.Minimum.drop_one
#print axioms RA18.Weight.Minimum.drop_pair
#print axioms RA18.Weight.Universal.required
#print axioms RA18.Weight.Universal.pair
#print axioms RA18.Weight.Universal.split
#print axioms RA18.Weight.Universal.signs
#print axioms RA18.Weight.Universal.Data.nonpositive_normal
#print axioms RA18.Weight.Universal.Data.nonpositive_inj
#print axioms RA18.Weight.Universal.Data.chosen
#print axioms RA18.Weight.Universal.Data.energy
#print axioms RA18.Weight.Universal.Data.orientation
#print axioms RA18.Weight.Universal.Data.nonpositive_bound
#print axioms RA18.Weight.Universal.Data.beyond

#print axioms RA18.Weight.Excess.Local.excess
#print axioms RA18.Weight.Excess.choose_few
#print axioms RA18.Weight.Excess.Chart.impossible
#print axioms RA18.Weight.Excess.Chart.projection
#print axioms RA18.Weight.Excess.Chart.unique
#print axioms RA18.Weight.Excess.Chart.same_support
#print axioms RA18.Weight.Excess.Chart.equal_card
#print axioms RA18.Weight.Excess.Chart.reciprocal
#print axioms RA18.Weight.Excess.Chart.identical
#print axioms RA18.Weight.Excess.Chart.omission
#print axioms RA18.Weight.Excess.simultaneous
#print axioms RA18.Weight.Excess.Chart.aligned
#print axioms RA18.Weight.Excess.Chart.highest
#print axioms RA18.Weight.Excess.Chart.bound
#print axioms RA18.Weight.Excess.Chart.nonneg_coeff
#print axioms RA18.Weight.Excess.Chart.tilt_bound
#print axioms RA18.Weight.Excess.Chart.mass_b
#print axioms RA18.Weight.Excess.Chart.orth_rows
#print axioms RA18.Weight.Excess.Chart.variation
#print axioms RA18.Weight.Excess.Chart.bent_test
#print axioms RA18.Weight.Excess.Chart.orth_bend
#print axioms RA18.Weight.Excess.Chart.onto
#print axioms RA18.Weight.Excess.Chart.injective
#print axioms RA18.Weight.Excess.Chart.normalize
#print axioms RA18.Weight.Excess.Chart.prices
#print axioms RA18.Weight.Excess.Chart.no_descent
#print axioms RA18.Weight.Excess.Chart.cover_column
#print axioms RA18.Weight.Excess.Few.protected
#print axioms RA18.Weight.Excess.Zone.near
#print axioms RA18.Weight.Excess.Test.exact_fit
#print axioms RA18.Weight.Excess.Local.chart
#print axioms RA18.Weight.Excess.make_pair
#print axioms RA18.Weight.Excess.three_minimum
#print axioms RA18.Weight.Excess.endpoint
#print axioms RA18.Weight.Excess.at_minimum
#print axioms RA18.Weight.Excess.minimum_zone
#print axioms RA18.Weight.Excess.competition
#print axioms RA18.Weight.Excess.intrinsic
#print axioms RA18.Weight.Excess.stable_lower
#print axioms RA18.Weight.Excess.prices_positive
#print axioms RA18.Weight.Excess.all_zero
#print axioms RA18.Weight.Excess.transport
#print axioms RA18.Weight.Excess.exact_core
#print axioms RA18.Weight.Excess.in_locus
#print axioms RA18.Weight.Excess.interior_strict
#print axioms RA18.Weight.Excess.strict_lift
#print axioms RA18.Weight.Excess.robust_selector
#print axioms RA18.Weight.Excess.one_label
#print axioms RA18.Weight.Excess.misses_anywhere
#print axioms RA18.Weight.Excess.defeat
#print axioms RA18.Weight.Excess.escape
#print axioms RA18.Weight.Excess.can_lower
#print axioms RA18.Weight.Excess.slacken
#print axioms RA18.Weight.Excess.Simplex.minimum
#print axioms RA18.Weight.Excess.Simplex.loss_all
#print axioms RA18.Weight.Excess.Simplex.direction
#print axioms StructureCompetition.theorem1_simultaneous_minimum
#print axioms StructureCompetition.theorem2_errors
#print axioms StructureCompetition.W_M_eq_W_R_of_stableCore_eq_robustLocus
#print axioms StructureCompetition.W_le_iff_closed_nbhd_cover
#print axioms StructureCompetition.W_le_of_domination
#print axioms StructureCompetition.robustLocus_subset_stableCore
#print axioms RA18.Weight.Minimum.outgoing
#print axioms RA18.Weight.Minimum.incoming
#print axioms RA18.Weight.Minimum.detected
#print axioms RA18.Weight.Universal.outward_pair
#print axioms RA18.Weight.Universal.inward_pair
#print axioms RA18.Weight.Universal.Data.exchange
#print axioms RA18.Weight.Universal.Data.reverse
#print axioms RA18.Weight.Universal.Data.outward_energy
#print axioms RA18.Weight.Universal.Data.inward_energy
#print axioms RA18.Weight.Universal.Data.inward
#print axioms RA18.Weight.Universal.Data.outward
#print axioms RA18.Weight.Universal.Data.estimate
#print axioms RA18.Weight.Universal.Data.energy_exact
#print axioms RA18.Weight.Universal.Data.products_unit
#print axioms RA18.Weight.Universal.same_read
#print axioms RA18.Weight.Excess.rank_two
#print axioms RA18.Weight.Excess.six_competition
#print axioms RA18.Weight.Excess.at_simplex
#print axioms RA18.Weight.Excess.minimum_more
#print axioms RA18.Weight.Excess.Zone.endpoint
#print axioms RA18.Weight.Excess.Zone.small

#print axioms RA18.Weight.Decoder.allows
#print axioms RA18.Weight.Decoder.allows_combo
#print axioms RA18.Weight.Decoder.equality
#print axioms RA18.Weight.Decoder.exists_law
#print axioms RA18.Weight.Decoder.sparse_law
#print axioms RA18.Weight.Decoder.convex
#print axioms RA18.Weight.Decoder.small_menu
#print axioms RA18.Weight.Decoder.allows_principal
#print axioms RA18.Weight.Decoder.change_basis
#print axioms RA18.Weight.Decoder.decoded
#print axioms RA18.Weight.Decoder.describe
#print axioms RA18.Weight.Decoder.full_menu
#print axioms RA18.Weight.Decoder.frame
#print axioms RA18.Weight.Decoder.failure_iff
#print axioms RA18.Weight.Decoder.original_three
#print axioms RA18.Weight.Decoder.threshold
#print axioms RA18.Weight.Decoder.six_threshold
#print axioms RA18.Weight.Excess.Chart.allowance
#print axioms RA18.Weight.Excess.Chart.charges
#print axioms RA18.Weight.Excess.Chart.Barrier.variation
#print axioms RA18.Weight.Excess.Chart.Barrier.orth_rows
#print axioms RA18.Weight.Excess.Chart.Barrier.aligned
#print axioms RA18.Weight.Excess.Chart.Barrier.same_support
#print axioms RA18.Weight.Excess.Chart.Barrier.projected_bound
#print axioms RA18.Weight.Excess.Chart.Barrier.impossible
#print axioms RA18.Weight.Excess.Chart.fall
#print axioms RA18.Weight.Decoder.sparse_normalized
#print axioms RA18.Weight.Decoder.Falls.mono
#print axioms RA18.Weight.Decoder.fall_menu
#print axioms RA18.Weight.Decoder.fall_all
#print axioms RA18.Weight.Decoder.six_fall
#print axioms RA18.Weight.Mixture.at_price
#print axioms RA18.Weight.Mixture.onto
#print axioms RA18.Weight.Mixture.weak_test
#print axioms RA18.Weight.Mixture.sharp_of_weighted
#print axioms RA18.Weight.Mixture.bad_not_sharp
#print axioms RA18.Weight.Mixture.sharp_excludes
#print axioms RA18.Weight.Mixture.distribution
#print axioms RA18.Weight.Mixture.thin
#print axioms RA18.Weight.Mixture.sharp_paid
#print axioms RA18.Weight.Mixture.read_loss
#print axioms RA18.Weight.Mixture.sharp_of_paid
#print axioms RA18.Weight.Mixture.short_of_paid
#print axioms RA18.Weight.Mixture.short
#print axioms RA18.Weight.Mixture.Short.paid
#print axioms RA18.Weight.Mixture.spans
#print axioms RA18.Weight.Mixture.Short.correlation
#print axioms RA18.Weight.Mixture.separator
#print axioms RA18.Weight.Mixture.Correlation.paid
#print axioms RA18.Weight.Mixture.sharp_iff
#print axioms RA18.Weight.Mixture.select_endpoint
#print axioms RA18.Weight.Mixture.minimax_lower
#print axioms RA18.Weight.Mixture.minimax_upper
#print axioms RA18.Weight.Mixture.reaches_iff
#print axioms RA18.Weight.Mixture.single
#print axioms RA18.Weight.Mixture.Cap.blocks
#print axioms RA18.Weight.Mixture.guarantee
#print axioms RA18.Weight.Mixture.critical
#print axioms RA18.Weight.Mixture.level
#print axioms RA18.Weight.Mixture.original_iff
#print axioms RA18.Weight.Mixture.three_iff
#print axioms RA18.Weight.Mixture.six_value
#print axioms StructureCompetition.MomentComparison.Cone.finite_moments
#print axioms StructureCompetition.MomentComparison.Cone.moments_add
#print axioms StructureCompetition.MomentComparison.Cone.atom_mem
#print axioms StructureCompetition.MomentComparison.Cone.moments_scale
#print axioms StructureCompetition.MomentComparison.Conic.sum
#print axioms StructureCompetition.MomentComparison.quad_outer
#print axioms StructureCompetition.MomentComparison.observe_atom
#print axioms RA18.Weight.Decoder.bad_fails
#print axioms RA18.Weight.Decoder.extremal_bad
#print axioms RA18.Weight.Decoder.recovered
#print axioms RA18.Weight.Mixture.six_cut
#print axioms RA18.Weight.Shear.keeps
#print axioms RA18.Weight.Shear.floor
#print axioms RA18.Weight.Shear.Split.nearby
#print axioms RA18.Weight.Shear.Split.fixed
#print axioms RA18.Weight.Shear.coordinates
#print axioms RA18.Weight.Shear.Coordinates.solves
#print axioms RA18.Weight.Shear.Coordinates.covariance
#print axioms RA18.Weight.Shear.Coordinates.comparison
#print axioms RA18.Weight.Shear.Coordinates.necessary
#print axioms RA18.Weight.Shear.partition
#print axioms RA18.Weight.Shear.seven
#print axioms RA18.Weight.Mixture.hot
#print axioms RA18.Weight.Mixture.table_at
#print axioms RA18.Weight.Mixture.pos_sq
#print axioms RA18.Weight.Mixture.step_at
#print axioms RA18.Weight.Mixture.step_bill
#print axioms RA18.Weight.Mixture.step_sq
#print axioms RA18.Weight.Mixture.step_grows
#print axioms RA18.Weight.Mixture.tilt_pos
#print axioms RA18.Weight.Mixture.off_le
#print axioms RA18.Weight.Mixture.delta_mass
#print axioms RA18.Weight.Mixture.on_le
#print axioms RA18.Weight.Mixture.step_error
#print axioms RA18.Weight.Mixture.stationary
#print axioms RA18.Weight.Mixture.room
#print axioms RA18.Weight.Mixture.slope_raw
#print axioms RA18.Weight.Mixture.slope
#print axioms RA18.Weight.Mixture.costs
#print axioms RA18.Weight.Mixture.add_load
#print axioms RA18.Weight.Mixture.Works.tight
#print axioms RA18.Weight.Mixture.Works.detect
#print axioms RA18.Weight.Mixture.charged
#print axioms RA18.Weight.Mixture.price_other
#print axioms RA18.Weight.Mixture.aggreg
#print axioms RA18.Weight.Mixture.escape_laws
#print axioms RA18.Weight.Mixture.by_weight
#print axioms RA18.Weight.Mixture.normalize_work
#print axioms RA18.Weight.Mixture.able
#print axioms RA18.Weight.Mixture.start
#print axioms RA18.Weight.Mixture.curve_continuous
#print axioms RA18.Weight.Mixture.simplex_compact
#print axioms RA18.Weight.Mixture.winning_compact
#print axioms RA18.Weight.Mixture.graph_closed
#print axioms RA18.Weight.Mixture.avoid
#print axioms RA18.Weight.Mixture.near_disjoint
#print axioms RA18.Weight.Mixture.many
#print axioms RA18.Weight.Mixture.forced
#print axioms RA18.Weight.Mixture.six_infinite

private def expected : List (Name × List Name) := [
  (``RA18.basic_product, [``RA18.one_direction,
    ``RA18.Prices.simultaneous,
    ``RA18.dominated_rep,
    ``RA18.reduce,
    ``brouwer_fixed_point]),
  (``RA18.incomplete, [``StructureCompetition.exists_attaining_menu,
    ``RA18.menu_misses,
    ``RA18.full_cost_other,
    ``RA18.repair,
    ``RA18.polar_factor]),
  (``RA18.last_value, [``RA18.zero_iff,
    ``RA18.threshold_iff,
    ``RA18.inverse_iff,
    ``RA18.op_bound_iff,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``RA18.Weight.original_iff_weighted, [``RA18.Weight.weighted_of_original,
    ``RA18.Weight.original_of_weighted,
    ``RA18.Weight.lower_cut,
    ``RA18.Weight.strict,
    ``RA18.Weight.uniform,
    ``RA18.Weight.whiten,
    ``RA18.inverse_iff,
    ``RA18.valid_iff]),
  (``RA18.Weight.original_iff_sparse, [``RA18.Weight.original_iff_weighted,
    ``RA18.Weight.weighted_iff_sparse,
    ``RA18.Weight.weighted_of_sparse,
    ``RA18.Weight.independent_support,
    ``RA18.Weight.cut_injective,
    ``RA18.Weight.support_card,
    ``RA18.Weight.moment_transfer,
    ``RA18.Weight.lift_selection]),
  (``RA18.Weight.original_iff_strict, [``RA18.Weight.original_iff_sparse,
    ``RA18.Weight.sparse_iff_strict,
    ``RA18.Weight.sparse_of_strict,
    ``RA18.Weight.strict_of_unit,
    ``RA18.Weight.lower_cut]),
  (``RA18.Weight.original_iff_unit, [``RA18.Weight.original_iff_sparse,
    ``RA18.Weight.sparse_iff_unit]),
  (``RA18.Weight.minimum_exists, [``RA18.Weight.failing_exists,
    ``RA18.Weight.costs_compact,
    ``RA18.Weight.feasible_compact,
    ``RA18.Weight.threshold_of_cost,
    ``RA18.Weight.boundary_drop,
    ``RA18.Weight.drop_zero,
    ``RA18.Weight.positive_boundary,
    ``RA18.Weight.compress_threshold,
    ``RA18.Weight.independent_support,
    ``RA18.Weight.make_frame]),
  (``RA18.Weight.contact_spans, [``RA18.Weight.Split.protected_all,
    ``RA18.Weight.Split.collapsed,
    ``RA18.Weight.Split.one_copy,
    ``RA18.Weight.move_detected,
    ``RA18.Weight.move_missed,
    ``RA18.Weight.not_minimum_of_protected]),
  (``RA18.Weight.failure_iff_contacts, [``RA18.Weight.minimum_exists,
    ``RA18.Weight.total_contacts,
    ``RA18.Weight.contact_count,
    ``RA18.Weight.contact_spans]),
  (``RA18.Weight.Paired.lost, [``RA18.Weight.Paired.zero,
    ``RA18.Weight.Paired.win,
    ``RA18.Weight.Paired.matching,
    ``RA18.Weight.Paired.identity,
    ``RA18.Weight.Wins.interpolate]),
  (``RA18.Weight.obstruction_iff, [``RA18.Weight.failure_iff_contacts,
    ``RA18.Weight.Extremal.size,
    ``RA18.Weight.Extremal.dual,
    ``RA18.Weight.balanced_independent,
    ``RA18.Weight.Paired.win_iff,
    ``RA18.Weight.paired_exists,
    ``RA18.Weight.obstructed_lower,
    ``RA18.Weight.Paired.lost]),
  (``RA18.Weight.triple_reduction, [``RA18.Weight.compress_threshold,
    ``RA18.Weight.below_three,
    ``RA18.Weight.weighted_one,
    ``RA18.Weight.weighted_two,
    ``RA18.Weight.obstructed_lower]),
  (``RA18.Weight.rank_or_corank_two, [``RA18.Weight.uniform_claim,
    ``RA18.Weight.selects_complement,
    ``RA18.Weight.Paired.win,
    ``RA18.Weight.weighted_two,
    ``RA18.valid_iff,
    ``RA18.inverse_iff]),
  (``RA18.Weight.rank_or_corank_three, [``RA18.Weight.triple_reduction,
    ``RA18.Weight.rank_or_corank_two]),
  (``RA18.Weight.axes_intrinsic, [``RA18.Weight.Effective.proportional,
    ``RA18.Weight.gap_translate]),
  (``RA18.Weight.failure_iff_menu, [``RA18.Weight.obstruction_iff,
    ``RA18.Weight.minimum_exists,
    ``RA18.Weight.contact_spans,
    ``RA18.Weight.axes_span,
    ``RA18.Weight.contact_menu,
    ``RA18.Weight.contact_euclidean,
    ``RA18.Weight.line_threshold,
    ``RA18.Weight.line_threshold_lower,
    ``RA18.Weight.line_threshold_upper,
    ``StructureCompetition.smooth_norm_strict_advantage_of_span,
    ``StructureCompetition.boundary_smooth_norm_iff_span,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``RA18.Weight.missing_deletion, [``RA18.Weight.Clique.lower,
    ``RA18.Weight.Clique.normalize,
    ``RA18.Weight.Clique.normalized,
    ``RA18.Weight.Clique.all_rows,
    ``RA18.Weight.Clique.signed_energy,
    ``RA18.Weight.Clique.pair_bound,
    ``RA18.Weight.Clique.dependence]),
  (``RA18.Weight.missing_extension, [``RA18.Weight.missing_deletion,
    ``RA18.Weight.paired_exists,
    ``RA18.Weight.Paired.lost,
    ``RA18.Weight.Paired.win_iff]),
  (``RA18.Weight.multiple_exchange, [``RA18.Weight.missing_deletion,
    ``RA18.Weight.contact_count]),
  (``RA18.Weight.multiple_exit, [``RA18.Weight.multiple_exchange,
    ``RA18.Weight.Extremal.dual,
    ``RA18.Weight.Paired.zero]),
  (``RA18.Weight.unit_reduction, [``RA18.Weight.failure_iff_unit_rows,
    ``RA18.Weight.minimum_exists,
    ``RA18.Weight.Extremal.unit_partner,
    ``RA18.Weight.TightMin.units,
    ``RA18.Weight.tighten,
    ``RA18.Weight.witness_full,
    ``RA18.Weight.contact_spans,
    ``RA18.Weight.prices,
    ``RA18.Weight.neutral,
    ``RA18.Weight.price_sum,
    ``RA18.Weight.positive_price,
    ``RA18.Weight.whiten]),
  (``RA18.Weight.unit_three_suffices, [``RA18.Weight.unit_triple,
    ``RA18.Weight.rank_or_corank_three]),
  (``RA18.Weight.paired_units, [``RA18.Weight.tight_card_dual,
    ``RA18.Weight.Extremal.dual,
    ``RA18.Weight.TightMin.units]),
  (``RA18.Weight.three_iff_pair, [``RA18.Weight.paired_units,
    ``RA18.Weight.minimum_exists,
    ``RA18.Weight.triple_reduction,
    ``RA18.Weight.multiple_exchange,
    ``RA18.Weight.missing_extension]),
  (``RA18.Weight.three_iff_tested, [``RA18.Weight.paired_units,
    ``RA18.Weight.extremal_tested,
    ``RA18.Weight.Minimum.read_all,
    ``RA18.Weight.Minimum.no_drift,
    ``RA18.Weight.Minimum.move_support,
    ``RA18.Weight.drift_translate,
    ``RA18.Weight.contact_spans,
    ``RA18.Weight.Minimum.read_prices,
    ``RA18.Weight.Joint.certificate,
    ``RA18.Weight.Joint.table_prices,
    ``RA18.Weight.nonneg_price,
    ``RA18.Weight.Joint.no_descent,
    ``RA18.Weight.Joint.Certificate.parseval,
    ``RA18.Weight.Joint.Certificate.by_label,
    ``RA18.Weight.Joint.Certificate.price_total,
    ``RA18.Weight.Link.price_cut,
    ``RA18.Weight.Link.outside,
    ``RA18.Weight.Link.finite_misses,
    ``RA18.Weight.Link.orient_inj,
    ``RA18.Weight.Link.same_cap,
    ``RA18.Weight.Link.two_signs,
    ``RA18.Weight.Link.rank_three_menu,
    ``RA18.Weight.Link.zero_menu,
    ``RA18.Weight.Link.strict_cover,
    ``RA18.Weight.Link.weak_cover,
    ``RA18.Weight.Link.count,
    ``RA18.Weight.Link.hits_le,
    ``RA18.Weight.Link.hits_at,
    ``RA18.Weight.Link.tangent_restrict,
    ``RA18.Weight.Link.detected,
    ``RA18.Weight.missing_extension,
    ``RA18.Weight.Side.complement_inertia,
    ``RA18.Weight.Side.positive_plane,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_attaining_menu]),
  (``RA18.Weight.obstruction_iff_planes, [``RA18.Weight.failure_iff_unit_rows,
    ``RA18.Weight.Minimum.exterior_two,
    ``RA18.Weight.Index.mode_of_not_two,
    ``RA18.Weight.Index.normal_failure,
    ``RA18.Weight.Index.Normal.impossible,
    ``RA18.Weight.Index.Normal.single,
    ``RA18.Weight.Index.normal_exists,
    ``RA18.Weight.Index.choose_one,
    ``RA18.Weight.Index.prices_exist,
    ``RA18.Weight.Joint.certificate,
    ``RA18.Weight.Joint.no_descent,
    ``RA18.Weight.Index.Prices.centered,
    ``RA18.Weight.Index.Prices.X_orthogonal_B,
    ``RA18.Weight.Index.Prices.TX_sq,
    ``RA18.Weight.Index.Prices.TB_sq,
    ``RA18.Weight.Index.acute,
    ``RA18.Weight.Index.Prices.exterior,
    ``RA18.Weight.Index.Prices.interior,
    ``RA18.Weight.Index.Prices.lower_column,
    ``RA18.Weight.Index.Normal.upper_column,
    ``RA18.Weight.Index.Normal.nonneg,
    ``RA18.Weight.Index.Normal.covers,
    ``RA18.Weight.Index.Normal.overlaps,
    ``RA18.Weight.Positive.positive_null,
    ``RA18.Weight.Positive.exchange,
    ``RA18.Weight.Positive.lower,
    ``RA18.Weight.Positive.total_gain,
    ``RA18.Weight.Positive.BasisRows.exchange,
    ``RA18.Weight.Positive.no_spread,
    ``RA18.Weight.Positive.leverage]),
  (``RA18.Weight.both_lines, [``RA18.Weight.plane_kernel,
    ``RA18.Weight.complement_line,
    ``RA18.Weight.Minimum.exterior_two]),
  (``RA18.Weight.Saturated.rank_one_spans, [``RA18.Weight.Saturated.rank_bound,
    ``RA18.Weight.Saturated.witnesses,
    ``RA18.Weight.Saturated.not_flat,
    ``RA18.Weight.Saturated.rank_lt,
    ``RA18.Weight.Saturated.kernel_iff,
    ``RA18.Weight.Saturated.coordinates,
    ``RA18.Weight.Saturated.slack_eval,
    ``RA18.Weight.Saturated.replace,
    ``RA18.Weight.Saturated.outside,
    ``RA18.Weight.Saturated.inside,
    ``RA18.Weight.Saturated.impossible,
    ``RA18.Weight.Saturated.young,
    ``RA18.Weight.Saturated.credit_pos,
    ``RA18.Weight.Saturated.head_pos,
    ``RA18.Weight.Saturated.gains,
    ``RA18.Weight.Saturated.choose]),
  (``RA18.Weight.Saturated.three, [``RA18.Weight.Saturated.witnesses,
    ``RA18.Weight.Saturated.line,
    ``RA18.Weight.weighted_one,
    ``RA18.Weight.weighted_two,
    ``RA18.Weight.Saturated.rank_lt]),
  (``RA18.Weight.obstruction_iff_universal, [``RA18.Weight.Minimum.universal_two,
    ``RA18.Weight.Minimum.exterior_two,
    ``RA18.Weight.Universal.Data.failed,
    ``RA18.Weight.Universal.Data.relation,
    ``RA18.Weight.Universal.Data.total,
    ``RA18.Weight.Universal.contract,
    ``RA18.Weight.Universal.projected,
    ``RA18.Weight.Universal.Data.cap,
    ``RA18.Weight.Universal.Data.domination,
    ``RA18.Weight.Universal.Data.cross,
    ``RA18.Weight.Universal.Data.pay_sq,
    ``RA18.Weight.Universal.Data.variance,
    ``RA18.Weight.Universal.exists_data,
    ``RA18.Weight.Joint.certificate]),
  (``RA18.Weight.Minimum.all_contacts, [``RA18.Weight.Minimum.triple_line,
    ``RA18.Weight.Minimum.triple_pair,
    ``RA18.Weight.Universal.single_gain,
    ``RA18.Weight.Universal.witness_pair,
    ``RA18.Weight.Minimum.balanced_two]),
  (``RA18.Weight.Cubic.original_rank_three, [``RA18.Weight.Minimum.universal_two,
    ``RA18.Weight.Minimum.balanced_two,
    ``RA18.Weight.Minimum.exterior_two,
    ``RA18.Weight.Universal.Data.failed,
    ``RA18.Weight.Universal.Data.relation,
    ``RA18.Weight.Universal.Data.total,
    ``RA18.Weight.Universal.contract,
    ``RA18.Weight.Universal.projected,
    ``RA18.Weight.Universal.Data.cap,
    ``RA18.Weight.Universal.Data.domination,
    ``RA18.Weight.Universal.Data.cross,
    ``RA18.Weight.Universal.Data.pay_sq,
    ``RA18.Weight.Universal.Data.variance,
    ``RA18.Weight.Universal.exists_data,
    ``RA18.Weight.Joint.certificate,
    ``RA18.Weight.Cubic.symmetric,
    ``RA18.Weight.Cubic.plane,
    ``RA18.Weight.Cubic.scalar_det,
    ``RA18.Weight.Cubic.negative,
    ``RA18.Weight.Cubic.neg_at,
    ``RA18.Weight.Cubic.strictly_negative,
    ``RA18.Weight.Cubic.no_selection,
    ``RA18.Weight.Cubic.full,
    ``RA18.Weight.Cubic.failure,
    ``RA18.Weight.Cubic.isOpen_good,
    ``RA18.Weight.Cubic.dense,
    ``RA18.Weight.Cubic.check_iff,
    ``RA18.Weight.Cubic.failure_iff_rat,
    ``RA18.Weight.Cubic.copies_pos,
    ``RA18.Weight.Cubic.copies_eq,
    ``RA18.Weight.Cubic.size_lt,
    ``RA18.Weight.Cubic.size_lower,
    ``RA18.Weight.Cubic.from_counts,
    ``RA18.Weight.uniform,
    ``RA18.Weight.uniform_claim,
    ``RA18.inverse_iff]),
  (``RA18.Weight.Cubic.through_three, [``RA18.Weight.Cubic.from_counts,
    ``RA18.Weight.Cubic.failure_iff_rat,
    ``RA18.Weight.Cubic.strictly_negative,
    ``RA18.Weight.rank_or_corank_three]),
  (``RA18.Weight.Minimum.deletion, [``RA18.Weight.Minimum.nonpositive_bound,
    ``RA18.Weight.Universal.required,
    ``RA18.Weight.Universal.split,
    ``RA18.Weight.Universal.signs,
    ``RA18.Weight.Universal.Data.nonpositive_normal,
    ``RA18.Weight.Universal.Data.nonpositive_inj,
    ``RA18.Weight.Universal.Data.chosen,
    ``RA18.Weight.Universal.Data.energy,
    ``RA18.Weight.Universal.Data.orientation,
    ``RA18.Weight.Universal.Data.nonpositive_bound,
    ``RA18.Weight.Universal.Data.beyond]),
  (``RA18.Weight.Minimum.drop_pair, [``RA18.Weight.Universal.pair,
    ``RA18.Weight.Universal.required,
    ``RA18.Weight.Universal.Data.orientation,
    ``RA18.Weight.Joint.certificate]),
  (``RA18.Weight.Minimum.drop_one, [``RA18.Weight.Minimum.nonpositive_bound]),
  (``RA18.Weight.Excess.Local.excess, [``RA18.Weight.Excess.choose_few,
    ``RA18.Weight.Excess.Chart.impossible,
    ``RA18.Weight.Excess.Chart.projection,
    ``RA18.Weight.Excess.Chart.unique,
    ``RA18.Weight.Excess.Chart.same_support,
    ``RA18.Weight.Excess.Chart.equal_card,
    ``RA18.Weight.Excess.Chart.reciprocal,
    ``RA18.Weight.Excess.Chart.identical,
    ``RA18.Weight.Excess.Chart.omission,
    ``RA18.Weight.Excess.simultaneous,
    ``RA18.Weight.Excess.Chart.aligned,
    ``RA18.Weight.Excess.Chart.highest,
    ``RA18.Weight.Excess.Chart.bound,
    ``RA18.Weight.Excess.Chart.nonneg_coeff,
    ``RA18.Weight.Excess.Chart.tilt_bound,
    ``RA18.Weight.Excess.Chart.mass_b,
    ``RA18.Weight.Excess.Chart.orth_rows,
    ``RA18.Weight.Excess.Chart.variation,
    ``RA18.Weight.Excess.Chart.bent_test,
    ``RA18.Weight.Excess.Chart.orth_bend,
    ``RA18.Weight.Excess.Chart.onto,
    ``RA18.Weight.Excess.Chart.injective,
    ``RA18.Weight.Excess.Chart.normalize,
    ``RA18.Weight.Excess.Chart.prices,
    ``RA18.Weight.Excess.Chart.no_descent,
    ``RA18.Weight.Excess.Chart.cover_column,
    ``RA18.Weight.Excess.Few.protected,
    ``RA18.Weight.Excess.Zone.near,
    ``RA18.Weight.Excess.Test.exact_fit,
    ``RA18.Weight.Excess.Local.chart,
    ``RA18.Weight.Excess.make_pair]),
  (``RA18.Weight.Excess.six_competition, [``RA18.Weight.Excess.three_minimum,
    ``RA18.Weight.Excess.endpoint,
    ``RA18.Weight.Excess.at_minimum,
    ``RA18.Weight.Excess.minimum_zone,
    ``RA18.Weight.Excess.competition,
    ``RA18.Weight.Excess.intrinsic,
    ``RA18.Weight.Excess.stable_lower,
    ``RA18.Weight.Excess.prices_positive,
    ``RA18.Weight.Excess.all_zero,
    ``RA18.Weight.Excess.transport,
    ``RA18.Weight.Excess.exact_core,
    ``RA18.Weight.Excess.in_locus,
    ``RA18.Weight.Excess.interior_strict,
    ``RA18.Weight.Excess.strict_lift,
    ``RA18.Weight.Excess.robust_selector,
    ``RA18.Weight.Excess.one_label,
    ``RA18.Weight.Excess.misses_anywhere,
    ``RA18.Weight.Excess.defeat,
    ``RA18.Weight.Excess.escape,
    ``RA18.Weight.Excess.can_lower,
    ``RA18.Weight.Excess.slacken,
    ``RA18.Weight.Excess.Local.excess,
    ``RA18.Weight.Excess.Simplex.minimum,
    ``RA18.Weight.Excess.Simplex.loss_all,
    ``RA18.Weight.Excess.Simplex.direction,
    ``RA18.Weight.Cubic.original_rank_three,
    ``RA18.Weight.minimum_exists,
    ``StructureCompetition.theorem1_simultaneous_minimum,
    ``StructureCompetition.theorem2_errors,
    ``StructureCompetition.W_M_eq_W_R_of_stableCore_eq_robustLocus,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.W_le_of_domination,
    ``StructureCompetition.robustLocus_subset_stableCore]),
  (``RA18.Weight.Excess.rank_two, [``RA18.Weight.Excess.Simplex.minimum,
    ``RA18.Weight.Excess.endpoint,
    ``RA18.Weight.Excess.intrinsic,
    ``RA18.Weight.Excess.transport,
    ``RA18.Weight.weighted_two,
    ``StructureCompetition.theorem1_simultaneous_minimum,
    ``StructureCompetition.theorem2_errors]),
  (``RA18.Weight.Minimum.outgoing, [``RA18.Weight.Minimum.detected,
    ``RA18.Weight.Universal.outward_pair,
    ``RA18.Weight.Universal.Data.exchange,
    ``RA18.Weight.Universal.Data.outward_energy,
    ``RA18.Weight.Universal.Data.outward,
    ``RA18.Weight.Universal.Data.estimate,
    ``RA18.Weight.Joint.certificate]),
  (``RA18.Weight.Minimum.incoming, [``RA18.Weight.Minimum.detected,
    ``RA18.Weight.Universal.inward_pair,
    ``RA18.Weight.Universal.Data.reverse,
    ``RA18.Weight.Universal.Data.inward_energy,
    ``RA18.Weight.Universal.Data.inward,
    ``RA18.Weight.Universal.same_read,
    ``RA18.Weight.Joint.certificate]),
  (``RA18.Weight.Decoder.failure_iff, [``RA18.Weight.minimum_exists,
    ``RA18.Weight.Decoder.bad_fails,
    ``RA18.Weight.Decoder.extremal_bad,
    ``RA18.Weight.Decoder.frame,
    ``RA18.Weight.Decoder.full_menu,
    ``RA18.Weight.Decoder.small_menu,
    ``RA18.Weight.Decoder.sparse_law,
    ``RA18.Weight.Decoder.recovered,
    ``RA18.Weight.Decoder.equality,
    ``RA18.Weight.Decoder.exists_law,
    ``RA18.Weight.Decoder.allows,
    ``RA18.Weight.Joint.certificate]),
  (``RA18.Weight.Decoder.six_fall, [``RA18.Weight.Excess.six_competition,
    ``RA18.Weight.Decoder.fall_menu,
    ``RA18.Weight.Decoder.sparse_normalized,
    ``RA18.Weight.Decoder.sparse_law,
    ``RA18.Weight.Excess.Chart.fall,
    ``RA18.Weight.Excess.Chart.Barrier.impossible,
    ``RA18.Weight.Excess.Chart.Barrier.projected_bound,
    ``RA18.Weight.Excess.Chart.Barrier.same_support,
    ``RA18.Weight.Excess.Chart.Barrier.aligned,
    ``RA18.Weight.Excess.Chart.Barrier.orth_rows,
    ``RA18.Weight.Excess.Chart.Barrier.variation,
    ``RA18.Weight.Excess.Chart.charges,
    ``RA18.Weight.Excess.Chart.allowance,
    ``StructureCompetition.theorem2_errors]),
  (``RA18.Weight.Decoder.threshold, [``RA18.Weight.Excess.escape,
    ``RA18.Weight.Excess.at_minimum,
    ``RA18.Weight.Decoder.frame,
    ``RA18.Weight.Decoder.decoded]),
  (``RA18.Weight.Mixture.original_iff, [``RA18.Weight.Mixture.sharp_of_weighted,
    ``RA18.Weight.Mixture.sharp_iff,
    ``RA18.Weight.Mixture.Short.correlation,
    ``RA18.Weight.Mixture.Correlation.paid,
    ``RA18.Weight.Mixture.separator,
    ``RA18.Weight.Mixture.sharp_of_paid,
    ``RA18.Weight.Mixture.short_of_paid,
    ``RA18.Weight.Mixture.thin,
    ``RA18.Weight.Mixture.distribution,
    ``RA18.Weight.nonneg_price,
    ``RA18.Weight.independent_support,
    ``RA18.Weight.Mixture.spans,
    ``RA18.Weight.Decoder.failure_iff,
    ``RA18.Weight.Mixture.weak_test,
    ``StructureCompetition.MomentComparison.Cone.finite_moments,
    ``StructureCompetition.MomentComparison.Cone.moments_add,
    ``StructureCompetition.MomentComparison.Cone.atom_mem,
    ``StructureCompetition.MomentComparison.Cone.moments_scale,
    ``StructureCompetition.MomentComparison.Conic.sum,
    ``StructureCompetition.MomentComparison.quad_outer,
    ``StructureCompetition.MomentComparison.observe_atom]),
  (``RA18.Weight.Mixture.three_iff, [``RA18.Weight.Cubic.original_rank_three,
    ``RA18.Weight.Decoder.original_three,
    ``RA18.Weight.Mixture.sharp_iff,
    ``RA18.Weight.Mixture.Correlation.paid,
    ``RA18.Weight.Mixture.Short.correlation,
    ``StructureCompetition.MomentComparison.Cone.finite_moments,
    ``StructureCompetition.MomentComparison.Cone.moments_add,
    ``StructureCompetition.MomentComparison.Cone.atom_mem,
    ``StructureCompetition.MomentComparison.Cone.moments_scale,
    ``StructureCompetition.MomentComparison.Conic.sum,
    ``StructureCompetition.MomentComparison.quad_outer,
    ``StructureCompetition.MomentComparison.observe_atom]),
  (``RA18.Weight.Mixture.single, [``RA18.Weight.Mixture.Correlation.paid,
    ``RA18.Weight.Mixture.Short.correlation,
    ``RA18.Weight.Mixture.short_of_paid,
    ``RA18.Weight.Mixture.thin,
    ``RA18.Weight.Mixture.reaches_iff,
    ``StructureCompetition.MomentComparison.Cone.finite_moments,
    ``StructureCompetition.MomentComparison.Cone.moments_add,
    ``StructureCompetition.MomentComparison.Cone.atom_mem,
    ``StructureCompetition.MomentComparison.Cone.moments_scale,
    ``StructureCompetition.MomentComparison.Conic.sum,
    ``StructureCompetition.MomentComparison.quad_outer,
    ``StructureCompetition.MomentComparison.observe_atom]),
  (``RA18.Weight.Mixture.six_value, [``RA18.Weight.Decoder.six_threshold,
    ``RA18.Weight.Excess.six_competition,
    ``RA18.Weight.Mixture.guarantee,
    ``RA18.Weight.Mixture.critical,
    ``RA18.Weight.Mixture.minimax_lower,
    ``RA18.Weight.Mixture.minimax_upper,
    ``RA18.Weight.Mixture.weak_test,
    ``RA18.Weight.Mixture.select_endpoint,
    ``RA18.Weight.Mixture.level,
    ``StructureCompetition.MomentComparison.Cone.finite_moments,
    ``StructureCompetition.MomentComparison.Cone.atom_mem]),
  (``RA18.Weight.Mixture.six_cut, [``RA18.Weight.Mixture.six_value,
    ``RA18.Weight.Mixture.single,
    ``RA18.Weight.Mixture.Cap.blocks,
    ``StructureCompetition.MomentComparison.Cone.finite_moments]),
  (``RA18.Weight.Mixture.six_infinite, [``RA18.Weight.Mixture.hot,
    ``RA18.Weight.Mixture.table_at,
    ``RA18.Weight.Mixture.pos_sq,
    ``RA18.Weight.Mixture.step_at,
    ``RA18.Weight.Mixture.step_bill,
    ``RA18.Weight.Mixture.step_sq,
    ``RA18.Weight.Mixture.step_grows,
    ``RA18.Weight.Mixture.tilt_pos,
    ``RA18.Weight.Mixture.off_le,
    ``RA18.Weight.Mixture.delta_mass,
    ``RA18.Weight.Mixture.step_error,
    ``RA18.Weight.Mixture.stationary,
    ``RA18.Weight.Mixture.room,
    ``RA18.Weight.Mixture.slope_raw,
    ``RA18.Weight.Mixture.slope,
    ``RA18.Weight.Mixture.costs,
    ``RA18.Weight.Mixture.add_load,
    ``RA18.Weight.Mixture.Works.tight,
    ``RA18.Weight.Mixture.Works.detect,
    ``RA18.Weight.Mixture.charged,
    ``RA18.Weight.Mixture.price_other,
    ``RA18.Weight.Mixture.aggreg,
    ``RA18.Weight.Mixture.escape_laws,
    ``RA18.Weight.Mixture.by_weight,
    ``RA18.Weight.Mixture.normalize_work,
    ``RA18.Weight.Mixture.able,
    ``RA18.Weight.Mixture.start,
    ``RA18.Weight.Mixture.curve_continuous,
    ``RA18.Weight.Mixture.simplex_compact,
    ``RA18.Weight.Mixture.winning_compact,
    ``RA18.Weight.Mixture.graph_closed,
    ``RA18.Weight.Mixture.avoid,
    ``RA18.Weight.Mixture.near_disjoint,
    ``RA18.Weight.Mixture.many,
    ``RA18.Weight.Mixture.forced,
    ``RA18.Weight.Mixture.guarantee,
    ``RA18.Weight.Decoder.six_threshold,
    ``RA18.Weight.Excess.six_competition]),
  (``RA18.Weight.Shear.seven, [``RA18.Weight.Shear.keeps,
    ``RA18.Weight.Shear.floor,
    ``RA18.Weight.Shear.Split.nearby,
    ``RA18.Weight.Shear.coordinates,
    ``RA18.Weight.Shear.Coordinates.solves,
    ``RA18.Weight.Shear.Coordinates.covariance,
    ``RA18.Weight.Shear.Coordinates.comparison,
    ``RA18.Weight.Shear.Coordinates.necessary,
    ``RA18.Weight.Shear.partition])]

private def inProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i]!
  return (`RA18).isPrefixOf m || (`StructureCompetition).isPrefixOf m || (`FixedPointTheorems).isPrefixOf m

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
    if !((`RA18).isPrefixOf m || (`StructureCompetition).isPrefixOf m || (`FixedPointTheorems).isPrefixOf m) then continue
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
