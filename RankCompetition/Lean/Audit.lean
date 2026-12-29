import RankCompetition
import NLA.Proofs.TR06.RetainedBoundaryMean
import NLA.TR06.RegularChartAudit
import NLA.TR06.Radial

/-! Verify declarations and traverse proof bodies with private visibility. -/
open Lean

#print axioms RankCompetition.TR05.two_large_dichotomy
#print axioms RankCompetition.TR05.rank_two
#print axioms RankCompetition.TR05.Pair.infinite_of_test
#print axioms RankCompetition.TR05.Pair.integral_top
#print axioms RankCompetition.TR05.one_region
#print axioms RankCompetition.TR05.condition_measurable
#print axioms RankCompetition.NR01.upper
#print axioms RankCompetition.NR01.zero_iff
#print axioms RankCompetition.NR01.Factors.sperner
#print axioms RankCompetition.NR01.Factors.balance
#print axioms RankCompetition.NR01.menuValue_eq
#print axioms RankCompetition.NR01.exact_iff_gap
#print axioms RankCompetition.NR01.small_menu_exact
#print axioms RankCompetition.NR01.polygon_adaptive_zero
#print axioms RankCompetition.NR01.concatenate
#print axioms RankCompetition.NR01.Restriction.column_bound
#print axioms RankCompetition.NR01.Restriction.cover
#print axioms RankCompetition.NR01.Restriction.exact_curve
#print axioms RankCompetition.NR01.Restriction.positive_curve
#print axioms RankCompetition.NR01.Restriction.small_cases
#print axioms RankCompetition.NR01.Odd.bounds_75
#print axioms RankCompetition.NR01.Odd.bounds_77
#print axioms RankCompetition.NR01.Odd.bounds_111
#print axioms RankCompetition.NR01.Odd.odd_lower_twelve
#print axioms RankCompetition.NR01.Odd.odd_lower_thirteen
#print axioms RankCompetition.NR01.Odd.lower_thirteen
#print axioms RankCompetition.NR01.Odd.shadow_42
#print axioms RankCompetition.NR01.Odd.exact_43_48
#print axioms RankCompetition.TR05.pencil
#print axioms RankCompetition.TR05.one_large
#print axioms RankCompetition.TR05.one_large_dichotomy
#print axioms RankCompetition.TR05.grouped
#print axioms RankCompetition.TR05.complementary_bound
#print axioms RankCompetition.TR05.Pair.Block.exists_test
#print axioms RankCompetition.TR05.Group.general_injective
#print axioms RankCompetition.TR05.through_nine
#print axioms RankCompetition.TR05.through_nine_dichotomy
#print axioms RankCompetition.TR05.ambient
#print axioms RankCompetition.TR05.certified
#print axioms RankCompetition.TR05.Radix.complete_sound
#print axioms RankCompetition.TR05.Radix.Ranked.realize
#print axioms RankCompetition.NR01.Flux.pointwise
#print axioms RankCompetition.NR01.Flux.schur_nonneg
#print axioms RankCompetition.NR01.Flux.Packed.on_disk
#print axioms RankCompetition.NR01.Transfer.logarithmic_lower
#print axioms RankCompetition.NR01.Transfer.cell_bound
#print axioms RankCompetition.NR01.Transfer.finite_lower
#print axioms RankCompetition.NR01.Transfer.Profile.integral_bound
#print axioms RankCompetition.NR01.Odd.lower_41
#print axioms RankCompetition.NR01.Odd.exact_41
#print axioms RankCompetition.NR01.Transfer.eventual_bits
#print axioms RankCompetition.NR01.Transfer.exceeds_vertex_rate
#print axioms RankCompetition.NR01.Transfer.eventual_rate
#print axioms RankCompetition.TR05.stationary
#print axioms RankCompetition.TR05.stationary_dichotomy
#print axioms RankCompetition.TR05.Group.Growth.flat
#print axioms RankCompetition.TR05.Group.Growth.ample
#print axioms RankCompetition.TR05.Group.Growth.resolves
#print axioms RankCompetition.NR01.Transfer.Masks.lower_rainbow
#print axioms RankCompetition.NR01.Transfer.Masks.lower_triangle
#print axioms RankCompetition.NR01.Transfer.Masks.capacity_test
#print axioms RankCompetition.NR01.Transfer.Masks.lower_exceptional
#print axioms RankCompetition.NR01.Transfer.lower_at_most_one
#print axioms RankCompetition.NR01.Transfer.necessary_two_sided
#print axioms RankCompetition.TR05.multi_grouped
#print axioms RankCompetition.TR05.binary_except_odd_top
#print axioms RankCompetition.TR05.at_multiple
#print axioms RankCompetition.TR05.Group.Growth.finish
#print axioms RankCompetition.TR05.Confluence.escape
#print axioms RankCompetition.NR01.Transfer.FreeTriangles.further_defects
#print axioms RankCompetition.NR01.Transfer.Masks.lower_five
#print axioms RankCompetition.TR05.Confluence.one_pair
#print axioms RankCompetition.TR05.high_binary
#print axioms RankCompetition.TR05.paired
#print axioms RankCompetition.TR05.high_formats
#print axioms RankCompetition.NR01.Transfer.SimplexBlocks.interior_neighbor
#print axioms RankCompetition.NR01.Transfer.SimplexBlocks.lower_star
#print axioms RankCompetition.NR01.Odd.Slice.FiveSlice.polygon_five
#print axioms RankCompetition.NR01.Transfer.exact_distance
#print axioms RankCompetition.NR01.Transfer.lower_transition
#print axioms RankCompetition.NR01.Transfer.SpanCuts.small_side
#print axioms RankCompetition.NR01.Odd.lower_42
#print axioms RankCompetition.NR01.Odd.exact_42
#print axioms RankCompetition.TR05.binary_all
#print axioms RankCompetition.TR05.binary_range
#print axioms RankCompetition.TR05.Binary.top
#print axioms RankCompetition.NR01.Transfer.SimpleLift.lower_count
#print axioms RankCompetition.NR01.stable_nine_vs_ten
#print axioms RankCompetition.NR01.minimum_menu_ten
#print axioms RankCompetition.NR01.eleven
#print axioms RankCompetition.NR01.two_iff_exact
#print axioms RankCompetition.NR01.robust_switch
#print axioms RankCompetition.NR01.Transfer.SpanCuts.density_lower
#print axioms RankCompetition.NR01.Transfer.SimpleLift.face_obstruction
#print axioms RankCompetition.NR01.Transfer.SimpleLift.face_odd
#print axioms RankCompetition.NR01.Transfer.SpanCuts.balanced_even
#print axioms RankCompetition.NR01.Transfer.SpanCuts.balanced_odd
#print axioms RankCompetition.NR01.Odd.lower_from_111
#print axioms RankCompetition.NR01.Odd.bounds_112
#print axioms RankCompetition.NR01.Odd.lower_112
#print axioms RankCompetition.NR01.Odd.Cubic.full_dimension
#print axioms RankCompetition.TR05.routed
#print axioms RankCompetition.TR05.split_axis
#print axioms RankCompetition.TR05.uniform
#print axioms RankCompetition.TR05.Confluence.Band.Route.sound
#print axioms RankCompetition.NR01.Odd.Cubic.full_projection_lower
#print axioms RankCompetition.NR01.Odd.Cubic.Joint.strict_dimension
#print axioms RankCompetition.NR01.Odd.Cubic.Joint.full_lower
#print axioms RankCompetition.NR01.Odd.Cubic.complementary_lower
#print axioms RankCompetition.NR01.Transfer.Feedback.orthogonal_iff
#print axioms RankCompetition.NR01.Transfer.Feedback.Realizes.count
#print axioms RankCompetition.NR01.Transfer.Feedback.table_chain
#print axioms RankCompetition.NR01.Transfer.Feedback.spectrum_iff
#print axioms RankCompetition.NR01.Transfer.Feedback.table_rule
#print axioms RankCompetition.NR01.Transfer.Feedback.table_height
#print axioms RankCompetition.NR01.Odd.Cubic.hidden_or_nonsimple
#print axioms RankCompetition.NR01.Odd.Cubic.projected_lower
#print axioms RankCompetition.NR01.Odd.Cubic.full_projection_linear
#print axioms RankCompetition.NR01.Odd.Cubic.Joint.joint_impossible
#print axioms RankCompetition.TR05.ternary_all
#print axioms RankCompetition.TR05.five_range
#print axioms RankCompetition.TR05.order_range
#print axioms RankCompetition.TR05.Radix.Residue.lift
#print axioms RankCompetition.TR05.Radix.Residue.ranked
#print axioms RankCompetition.TR05.Radix.Residue.mod_of_mask
#print axioms RankCompetition.TR05.Radix.Mod3_3_3_3_3_3_56.rank
#print axioms RankCompetition.NR01.Odd.lower_from_75
#print axioms RankCompetition.NR01.Odd.bounds_76
#print axioms RankCompetition.NR01.Odd.Cubic.hidden_lower
#print axioms RankCompetition.NR01.Odd.lower_76
#print axioms RankCompetition.NR01.Transfer.big_direction_block
#print axioms RankCompetition.NR01.Transfer.big_component
#print axioms RankCompetition.NR01.Transfer.Reversible.golden
#print axioms RankCompetition.NR01.Transfer.lower_split
#print axioms RankCompetition.NR01.Transfer.lower_blocks
#print axioms RankCompetition.NR01.Transfer.Direct.lower
#print axioms RankCompetition.NR01.Transfer.DirectionBlocks.lower
#print axioms RankCompetition.NR01.Odd.Cubic.hidden_density
#print axioms RankCompetition.NR01.Odd.Cubic.hidden_count
#print axioms RankCompetition.NR01.Odd.Cubic.Restricted.quantitative
#print axioms RankCompetition.NR01.Odd.Cubic.Restricted.central_conflict
#print axioms RankCompetition.TR05.four_all
#print axioms RankCompetition.TR05.from_mixed
#print axioms RankCompetition.TR05.Radix.Doubles.visit_sound
#print axioms RankCompetition.TR05.Radix.Doubles.test
#print axioms RankCompetition.TR05.Radix.Doubles.ready
#print axioms RankCompetition.NR01.Odd.Cubic.visible_linear
#print axioms RankCompetition.NR01.Odd.Cubic.hidden_below_prediction
#print axioms RankCompetition.NR01.Odd.Cubic.Facing.defective_size
#print axioms RankCompetition.NR01.Transfer.necessary_cuts
#print axioms RankCompetition.NR01.Transfer.lower_sweep
#print axioms RankCompetition.NR01.Transfer.Fibers.shifted_two
#print axioms RankCompetition.NR01.Odd.lower_from_110
#print axioms RankCompetition.NR01.Odd.bounds_110
#print axioms RankCompetition.NR01.Odd.Cubic.hidden_pair_count
#print axioms RankCompetition.NR01.Transfer.puncture_cap
#print axioms RankCompetition.NR01.Transfer.necessary_ratios
#print axioms RankCompetition.NR01.Transfer.punctured_two
#print axioms RankCompetition.TR05.exponential_sizes
#print axioms RankCompetition.TR05.mode_interval
#print axioms RankCompetition.TR05.Confluence.Band.Envelope.Pack.next
#print axioms RankCompetition.TR05.all_in_interval
#print axioms RankCompetition.NR01.Transfer.Cuts.minimal_witness
#print axioms RankCompetition.NR01.Transfer.Cuts.seven_split
#print axioms RankCompetition.NR01.Transfer.Cuts.rank_seven
#print axioms RankCompetition.NR01.Odd.lower_from_74
#print axioms RankCompetition.NR01.Odd.bounds_74
#print axioms RankCompetition.NR01.Odd.lower_from_109
#print axioms RankCompetition.NR01.Odd.bounds_109
#print axioms RankCompetition.NR01.Odd.Cubic.margin_bound
#print axioms RankCompetition.NR01.Refined.separation
#print axioms RankCompetition.NR01.Refined.lower
#print axioms RankCompetition.NR01.Refined.explicit_upper
#print axioms RankCompetition.NR01.Refined.power_bound
#print axioms RankCompetition.NR01.Refined.grid_double
#print axioms RankCompetition.NR01.Refined.sharp_scale
#print axioms RankCompetition.NR01.Refined.wide_gap
#print axioms RankCompetition.NR01.Refined.Guard.far
#print axioms RankCompetition.NR01.Refined.Guard.chart_double
#print axioms RankCompetition.NR01.Refined.ratio_one
#print axioms RankCompetition.NR01.Odd.lower_from_108
#print axioms RankCompetition.NR01.Odd.lower_108
#print axioms RankCompetition.NR01.Odd.bounds_108
#print axioms RankCompetition.NR01.Odd.Cubic.impossible_108
#print axioms RankCompetition.NR01.Transfer.Wedge.reproduce
#print axioms RankCompetition.NR01.Transfer.Wedge.pressure
#print axioms RankCompetition.NR01.Transfer.Wedge.two_slots
#print axioms RankCompetition.NR01.Transfer.Wedge.forced_overlap
#print axioms RankCompetition.NR01.Refined.distinct_gap
#print axioms RankCompetition.NR01.Refined.distinct
#print axioms RankCompetition.NR01.Transfer.exact_joint
#print axioms RankCompetition.NR01.Transfer.exact_signed
#print axioms RankCompetition.NR01.Transfer.signed_transition
#print axioms RankCompetition.NR01.Transfer.necessary_joint
#print axioms RankCompetition.NR01.Transfer.OddPower.minor_ne
#print axioms RankCompetition.NR01.Transfer.OddPower.product_transfer
#print axioms RankCompetition.TR05.three_even
#print axioms RankCompetition.TR05.three_planes
#print axioms RankCompetition.NR01.Transfer.OddPower.three_perm
#print axioms RankCompetition.NR01.Transfer.Diagonals.singles_bound
#print axioms RankCompetition.NR01.Transfer.Diagonals.odd_no_rectangle
#print axioms RankCompetition.NR01.Transfer.Arc.tight_cycle
#print axioms RankCompetition.TR05.first_split
#print axioms RankCompetition.TR05.room_split
#print axioms RankCompetition.TR05.narrow_exception
#print axioms RankCompetition.NR01.Transfer.Arc.edge_bound
#print axioms RankCompetition.NR01.Transfer.Arc.singleton_bound
#print axioms RankCompetition.NR01.Transfer.Arc.separated
#print axioms RankCompetition.NR01.Transfer.OddPower.disconnected
#print axioms RankCompetition.NR01.Transfer.Scale.shorter
#print axioms RankCompetition.NR01.Transfer.Scale.Entries.two
#print axioms RankCompetition.NR01.Transfer.Scale.necessary
#print axioms RankCompetition.NR01.Transfer.Scale.split
#print axioms RankCompetition.NR01.Transfer.Scale.Hit.prime
#print axioms RankCompetition.NR01.Transfer.Arc.fresh
#print axioms RankCompetition.TR05.one_unbounded
#print axioms RankCompetition.TR05.fan_axis
#print axioms RankCompetition.TR05.fan_split
#print axioms RankCompetition.TR05.fan_binary
#print axioms RankCompetition.TR05.fan_height
#print axioms RankCompetition.NR01.Odd.exact_29
#print axioms RankCompetition.NR01.Odd.lower_29
#print axioms RankCompetition.NR01.Odd.lower_odd_nine
#print axioms RankCompetition.TR05.one_free
#print axioms RankCompetition.TR05.fan_ratio
#print axioms RankCompetition.TR05.fan_prime
#print axioms RankCompetition.TR05.fan_wide
#print axioms RankCompetition.TR05.fan_weight
#print axioms RankCompetition.TR05.fan_tail
#print axioms RankCompetition.NR01.Odd.exact_30
#print axioms RankCompetition.NR01.Odd.lower_30
#print axioms RankCompetition.NR01.Odd.Thirty.no_width_nine
#print axioms RankCompetition.NR01.Gale.of_four
#print axioms RankCompetition.NR01.Gale.finish_roots
#print axioms RankCompetition.NR01.Gale.valid_cut
#print axioms RankCompetition.NR01.Gale.last_tape
#print axioms RankCompetition.NR01.Gale.real_factors
#print axioms RankCompetition.NR01.Gale.impossible
#print axioms RankCompetition.NR01.Gale.classify
#print axioms RankCompetition.NR01.Gale.balanced
#print axioms RankCompetition.NR01.Gale.Pattern.chain
#print axioms RankCompetition.NR01.Odd.Nine.full_roster
#print axioms RankCompetition.NR01.Odd.Nine.limited
#print axioms RankCompetition.NR01.Odd.Nine.generic_relabel
#print axioms RankCompetition.NR01.Odd.Nine.generic_roster
#print axioms RankCompetition.NR01.Gale.Flag.model
#print axioms RankCompetition.NR01.Gale.Flag.cycle
#print axioms RankCompetition.NR01.Odd.Nine.generic_index
#print axioms RankCompetition.NR01.Odd.Nine.pair_index
#print axioms RankCompetition.NR01.Gale.Flag.Cycle.forbids
#print axioms RankCompetition.NR01.Odd.Nine.signed_cuts
#print axioms RankCompetition.NR01.Odd.Nine.moves_complete
#print axioms RankCompetition.NR01.Odd.Nine.event_bits
#print axioms RankCompetition.NR01.Gale.Sweep.certified
#print axioms RankCompetition.NR01.Gale.Sweep.Raw.finish
#print axioms RankCompetition.NR01.Gale.Flag.Minor.sound
#print axioms RankCompetition.NR01.Gale.Flag.Cycle.backwards_gap
#print axioms RankCompetition.NR01.Gale.Sweep.ten_exact
#print axioms RankCompetition.NR01.Gale.Sweep.routes
#print axioms RankCompetition.NR01.Gale.Flag.Picture.row_index
#print axioms RankCompetition.NR01.Gale.Sweep.interval228
#print axioms RankCompetition.NR01.Gale.Sweep.interval240
#print axioms RankCompetition.NR01.Gale.Sweep.interval252
#print axioms RankCompetition.NR01.Gale.Sweep.interval264
#print axioms RankCompetition.TR05.presentation_iff
#print axioms RankCompetition.TR05.four_persistent
#print axioms RankCompetition.TR05.one_free_persistent
#print axioms RankCompetition.NR01.Shared.batch_equiv
#print axioms RankCompetition.NR01.Shared.original_iff
#print axioms RankCompetition.NR01.Shared.uniform_of_separated
#print axioms RankCompetition.NR01.Shared.eleven_gap
#print axioms RankCompetition.NR01.Shared.adaptive_zero
#print axioms RankCompetition.NR01.Shared.connected_iff
#print axioms RankCompetition.NR01.Shared.uniform_of_exact
#print axioms RankCompetition.NR01.Gale.Sweep.interval156
#print axioms RankCompetition.NR01.Gale.Sweep.interval168
#print axioms RankCompetition.NR01.Gale.Sweep.interval180
#print axioms RankCompetition.NR01.Gale.Sweep.interval192
#print axioms RankCompetition.NR01.Gale.Sweep.interval204
#print axioms RankCompetition.NR01.Gale.Sweep.interval216
#print axioms RankCompetition.NR01.Odd.Ten.Verify.reduce39
#print axioms RankCompetition.NR01.Odd.Ten.Scene.rules39
#print axioms RankCompetition.NR01.Odd.Ten.capped
#print axioms RankCompetition.NR01.Odd.Ten.large
#print axioms RankCompetition.NR01.Odd.Ten.Verify.bitrow_of_mem
#print axioms RankCompetition.NR01.Odd.Ten.Verify.reduce40_angles
#print axioms RankCompetition.NR01.Odd.Ten.Verify.reduce40
#print axioms RankCompetition.NR01.Odd.Ten.Verify.from39
#print axioms RankCompetition.NR01.Odd.Ten.Verify.from40
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks
#print axioms RankCompetition.NR01.Odd.Ten.Peel.canonical
#print axioms RankCompetition.NR01.Odd.Ten.Peel.pair_close
#print axioms RankCompetition.NR01.Odd.Ten.Forty.valid_triple
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Covered.join
#print axioms RankCompetition.NR01.Odd.Ten.Verify.from_bits
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone000
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span000.checked
#print axioms RankCompetition.NR01.Odd.Ten.candidates_of_certified
#print axioms RankCompetition.NR01.Odd.Ten.Verify.remain39
#print axioms RankCompetition.NR01.Odd.Ten.Verify.remain40
#print axioms RankCompetition.NR01.Gale.Sweep.interval000
#print axioms RankCompetition.NR01.Gale.Sweep.interval120
#print axioms RankCompetition.NR01.Gale.Sweep.interval132
#print axioms RankCompetition.NR01.Gale.Sweep.interval144
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone010
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span010.checked
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone020
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span020.checked
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone030
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone040
#print axioms RankCompetition.NR01.Odd.Ten.Forty.wide40
#print axioms RankCompetition.NR01.Odd.Ten.Forty.small40
#print axioms RankCompetition.NR01.Odd.Ten.ThirtyNine.small39
#print axioms RankCompetition.NR01.Odd.Ten.Verify.table_sound
#print axioms RankCompetition.NR01.Odd.Ten.Verify.name_mem
#print axioms RankCompetition.NR01.Odd.Ten.Verify.row_failure
#print axioms RankCompetition.NR01.Gale.Sweep.interval012
#print axioms RankCompetition.NR01.Gale.Sweep.interval108
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span030.checked
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone050
#print axioms RankCompetition.NR01.Odd.Ten.Verify.ticket_sound
#print axioms RankCompetition.NR01.Odd.Ten.Verify.piece_valid
#print axioms RankCompetition.NR01.Odd.Ten.Verify.CompleteBand.valid
#print axioms RankCompetition.NR01.Odd.Ten.Verify.impossible40
#print axioms RankCompetition.NR01.Odd.Ten.Verify.exact40_of_rows
#print axioms RankCompetition.NR01.Odd.Ten.Verify.from_compact
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Row003.closed
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone060
#print axioms RankCompetition.NR01.Gale.Sweep.interval024
#print axioms RankCompetition.NR01.Gale.Sweep.interval084
#print axioms RankCompetition.NR01.Gale.Sweep.interval096
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span040.checked
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone070
#print axioms RankCompetition.NR01.Gale.Small.two_negative
#print axioms RankCompetition.NR01.Odd.Ten.Verify.impossible39
#print axioms RankCompetition.NR01.Odd.Ten.Verify.exact39_of_rows
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan4.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone080
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band000
#print axioms RankCompetition.NR01.Gale.Small.signal_ne
#print axioms RankCompetition.NR01.Gale.Small.coordinate_live
#print axioms RankCompetition.NR01.Gale.Small.bound_of_small
#print axioms RankCompetition.NR01.Gale.Sweep.interval060
#print axioms RankCompetition.NR01.Gale.Sweep.interval072
#print axioms RankCompetition.NR01.Gale.Small.complete7
#print axioms RankCompetition.NR01.Gale.Small.classify
#print axioms RankCompetition.NR01.Gale.Small.of_four
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span050.checked
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone090
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band010
#print axioms RankCompetition.NR01.Gale.Sweep.interval048
#print axioms RankCompetition.NR01.Gale.Sweep.all_rosters
#print axioms RankCompetition.NR01.Gale.Sweep.at_least_ten
#print axioms RankCompetition.NR01.Gale.Sweep.ten
#print axioms RankCompetition.NR01.Gale.Sweep.predicted
#print axioms RankCompetition.NR01.Gale.Sweep.minimum_width_nine
#print axioms RankCompetition.NR01.Gale.Sweep.stable_eight_vs_nine
#print axioms RankCompetition.NR01.Gale.Sweep.ten_gap
#print axioms RankCompetition.NR01.Gale.Sweep.interval036
#print axioms RankCompetition.NR01.Public.rank_at_least_ten
#print axioms RankCompetition.NR01.Public.rank_twenty_five_to_thirty_two
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone100
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone110
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band020
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band030
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan2.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan3.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan5.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan6.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan7.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan8.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan9.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan10.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan11.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan12.complete
#print axioms RankCompetition.NR01.Gale.Small.blocked7
#print axioms RankCompetition.NR01.Gale.Small.at_least_eight
#print axioms RankCompetition.NR01.Gale.Small.through_sixteen
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone120
#print axioms RankCompetition.NR01.Odd.Ten.Verify.gone130
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span060.checked
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span070.checked
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band040
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band050
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band060
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan13.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan14.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan15.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan16.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan17.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan18.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan19.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan20.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.covered40
#print axioms RankCompetition.NR01.Gale.Small.blocked8
#print axioms RankCompetition.NR01.Gale.Small.at_least_nine
#print axioms RankCompetition.NR01.Gale.Small.nine_exact
#print axioms RankCompetition.NR01.Public.through_thirty_two
#print axioms RankCompetition.NR01.Public.rank_initial
#print axioms RankCompetition.NR01.Public.competition_initial
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span080.checked
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band070
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan21.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan22.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan23.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan24.complete
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span090.checked
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span100.checked
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band080
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band090
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band100
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band110
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band120
#print axioms RankCompetition.NR01.Odd.Ten.Verify.band130
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan25.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan26.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan27.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan28.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan29.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan30.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan31.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan32.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan33.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan34.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan35.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan36.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan37.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan38.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan39.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan40.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.covered42
#print axioms RankCompetition.TR05.Jet.recover_limit
#print axioms RankCompetition.TR05.Jet.clustered
#print axioms RankCompetition.TR05.Jet.contact_dimension
#print axioms RankCompetition.TR05.Jet.segre_contact
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span110.checked
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span120.checked
#print axioms RankCompetition.NR01.Odd.Ten.Fast.Span130.checked
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan41.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan42.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan43.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan44.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan45.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan46.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan47.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan48.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan49.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan50.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan51.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan52.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan53.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan54.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan55.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan56.complete
#print axioms RankCompetition.NR01.Odd.Ten.Fast.certified
#print axioms RankCompetition.NR01.Public.forty_exact
#print axioms RankCompetition.NR01.Public.from_forty
#print axioms RankCompetition.NR01.Public.rank_forty_to_forty_eight
#print axioms RankCompetition.NR01.Public.competition_forty
#print axioms RankCompetition.NR01.ContactTrace.opposite_pressure
#print axioms RankCompetition.NR01.ContactTrace.consecutive
#print axioms RankCompetition.TR05.Jet.simultaneous
#print axioms RankCompetition.TR05.Jet.gain
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan57.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan58.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan59.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan60.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan61.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan62.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan63.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan64.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan65.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan66.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan67.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan68.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan69.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan70.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan71.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan72.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan73.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan74.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan75.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan76.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan77.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan78.complete
#print axioms RankCompetition.TR05.Jet.probe_eval
#print axioms RankCompetition.TR05.Jet.two_coefficients
#print axioms RankCompetition.TR05.Jet.linearize
#print axioms RankCompetition.TR05.Jet.capture_ray
#print axioms RankCompetition.TR05.Jet.raise_rank
#print axioms RankCompetition.TR05.Jet.split_step
#print axioms RankCompetition.TR05.Jet.descend
#print axioms RankCompetition.TR05.Jet.final_good
#print axioms RankCompetition.TR05.Jet.of_partition
#print axioms RankCompetition.TR05.Jet.of_one_path
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan79.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan80.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan81.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan82.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan83.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan84.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan85.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan86.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan87.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan88.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan89.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan90.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan91.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan92.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan93.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan94.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan95.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan96.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan97.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan98.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan99.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan100.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan101.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan102.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan103.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan104.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan105.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan106.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan107.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan108.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan109.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan110.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan111.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan112.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan113.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan114.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan115.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan116.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan117.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan118.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan119.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan120.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan121.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan122.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan123.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan124.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan125.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan126.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan127.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan128.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan129.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan130.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan131.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan132.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan133.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan134.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan135.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan136.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan137.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan138.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan0.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan1.complete
#print axioms RankCompetition.NR01.Odd.Ten.Verify.Triples.all_completed
#print axioms RankCompetition.NR01.Public.thirty_nine_exact
#print axioms RankCompetition.NR01.Public.from_thirty_nine
#print axioms RankCompetition.NR01.Public.rank_thirty_nine_to_forty_eight
#print axioms RankCompetition.NR01.Public.competition_thirty_nine
#print axioms RankCompetition.NR01.Skew.System.involutive
#print axioms RankCompetition.NR01.Skew.System.pole
#print axioms RankCompetition.NR01.Skew.resolve
#print axioms RankCompetition.NR01.Skew.of_factors
#print axioms RankCompetition.NR01.Skew.packing
#print axioms RankCompetition.NR01.Skew.recover
#print axioms RankCompetition.NR01.Skew.factors_iff
#print axioms RankCompetition.NR01.Skew.exact_iff
#print axioms RankCompetition.NR01.Skew.original_iff
#print axioms RankCompetition.NR01.Skew.separation
#print axioms RankCompetition.NR01.Skew.stable
#print axioms RankCompetition.TR05.Jet.tangent_columns
#print axioms RankCompetition.TR05.Jet.free_columns
#print axioms RankCompetition.TR05.Jet.with_inverses
#print axioms RankCompetition.TR05.Jet.raw_le
#print axioms RankCompetition.TR05.Jet.lifted
#print axioms RankCompetition.TR05.Jet.of_columns
#print axioms RankCompetition.TR05.Jet.of_combinations
#print axioms RankCompetition.TR05.Jet.base_in
#print axioms RankCompetition.TR05.Jet.bound_frame
#print axioms RankCompetition.TR05.Jet.frame_iff
#print axioms RankCompetition.TR05.Jet.FullFrame.restrict
#print axioms RankCompetition.TR05.Jet.shrink
#print axioms RankCompetition.TR05.Jet.below
#print axioms RankCompetition.TR05.Jet.below_single
#print axioms RankCompetition.NR01.ContactTrace.interval
#print axioms RankCompetition.NR01.ContactTrace.short_block
#print axioms RankCompetition.NR01.ContactTrace.Profile.arc
#print axioms RankCompetition.NR01.ContactTrace.charge_count
#print axioms RankCompetition.NR01.ContactTrace.request_bound
#print axioms RankCompetition.NR01.ContactTrace.request_ten
#print axioms RankCompetition.NR01.ContactTrace.request_four
#print axioms RankCompetition.NR01.ContactTrace.quiet_passes
#print axioms RankCompetition.NR01.ContactTrace.six_rows
#print axioms RankCompetition.NR01.ContactTrace.sparse_alternative
#print axioms RankCompetition.TR05.Jet.flat_line
#print axioms RankCompetition.TR05.Jet.slide_advance
#print axioms RankCompetition.TR05.Jet.free_block
#print axioms RankCompetition.TR05.Jet.extend_list
#print axioms RankCompetition.TR05.Jet.general_row
#print axioms RankCompetition.TR05.Jet.terms_transport
#print axioms RankCompetition.TR05.Jet.image_row
#print axioms RankCompetition.TR05.Jet.by_rows
#print axioms RankCompetition.TR05.Jet.add_mode
#print axioms RankCompetition.TR05.Jet.of_frame
#print axioms RankCompetition.TR05.Jet.of_rows
#print axioms RankCompetition.TR05.Jet.append_step
#print axioms RankCompetition.TR05.Jet.supports_zero
#print axioms RankCompetition.TR05.Jet.preserve_window
#print axioms RankCompetition.TR05.Jet.angle_forced
#print axioms RankCompetition.TR05.Jet.frozen_window
#print axioms RankCompetition.TR05.Jet.next_radial
#print axioms RankCompetition.TR05.Jet.extend_radial
#print axioms RankCompetition.TR05.Jet.pool_one
#print axioms RankCompetition.TR05.Jet.joint_gain
#print axioms RankCompetition.TR05.Jet.generic_pool
#print axioms RankCompetition.TR05.Jet.active_base
#print axioms RankCompetition.TR05.Jet.enriched
#print axioms RankCompetition.TR05.Jet.assigned_values
#print axioms RankCompetition.TR05.Jet.assigned_partials
#print axioms RankCompetition.TR05.Jet.at_home
#print axioms RankCompetition.TR05.Jet.spread_partial
#print axioms RankCompetition.TR05.Jet.partial_row
#print axioms RankCompetition.TR05.Jet.rowCost_sum
#print axioms RankCompetition.TR05.Jet.by_placement
#print axioms RankCompetition.TR05.Jet.places
#print axioms RankCompetition.TR05.Jet.plan_frame
#print axioms RankCompetition.TR05.Jet.ordinary_small
#print axioms RankCompetition.TR05.Jet.transpose_axis
#print axioms RankCompetition.TR05.Jet.count_axis
#print axioms RankCompetition.TR05.Jet.all_axis
#print axioms RankCompetition.TR05.Jet.uniform_axis
#print axioms RankCompetition.TR05.Jet.Plane.Coordinates.recover
#print axioms RankCompetition.TR05.Jet.Plane.Coordinates.trial_full
#print axioms RankCompetition.TR05.Jet.Plane.Schedule.combined
#print axioms RankCompetition.TR05.Jet.Plane.Schedule.generic_block
#print axioms RankCompetition.TR05.Jet.Plane.Three.reduced_inj
#print axioms RankCompetition.TR05.Jet.Plane.Three.fit
#print axioms RankCompetition.TR05.Jet.ordinary_step
#print axioms RankCompetition.TR05.Jet.Plane.ordinary_four
#print axioms RankCompetition.TR05.Jet.at_limit
#print axioms RankCompetition.TR05.Jet.equal_sides
#print axioms RankCompetition.TR05.Jet.MaxAxis.pair_estimate
#print axioms RankCompetition.TR05.Jet.MaxAxis.triple
#print axioms RankCompetition.TR05.Jet.MaxAxis.core
#print axioms RankCompetition.TR05.Jet.MaxAxis.complement
#print axioms RankCompetition.TR05.Jet.MaxAxis.boundary
#print axioms RankCompetition.TR05.Jet.largest
#print axioms RankCompetition.TR05.Jet.largest_range
#print axioms RankCompetition.TR05.Jet.away_from_limit
#print axioms RankCompetition.TR05.Jet.Circuit.rich.count
#print axioms RankCompetition.TR05.Jet.Circuit.rich.stock
#print axioms RankCompetition.TR05.Jet.Circuit.Layout.Seen.source
#print axioms RankCompetition.TR05.Jet.Circuit.Layout.Seen.other
#print axioms RankCompetition.TR05.Jet.Circuit.Layout.fill
#print axioms RankCompetition.TR05.Jet.Circuit.Layout.two_sources
#print axioms RankCompetition.TR05.Jet.Circuit.Layout.simultaneous
#print axioms RankCompetition.TR05.Jet.Circuit.Layout.Sent.visible
#print axioms RankCompetition.TR05.Jet.Circuit.Layout.actual
#print axioms RankCompetition.TR05.Jet.Circuit.schedule_witness
#print axioms RankCompetition.TR05.Jet.Circuit.schedule_fit
#print axioms RankCompetition.TR05.Jet.Circuit.scheduled_equal
#print axioms RankCompetition.TR05.Jet.of_schedule
#print axioms RankCompetition.TR05.Jet.equal_triple
#print axioms RankCompetition.TR05.Jet.all_equal
#print axioms RankCompetition.TR05.Jet.Duo.Large.fill
#print axioms RankCompetition.TR05.Jet.Duo.automatic
#print axioms RankCompetition.TR05.Jet.Duo.range
#print axioms RankCompetition.TR05.Jet.Duo.Data.active_rank
#print axioms RankCompetition.TR05.Jet.Duo.Data.combined
#print axioms RankCompetition.TR05.Jet.Duo.Data.Carried.visible
#print axioms RankCompetition.TR05.Jet.Duo.witness
#print axioms RankCompetition.TR05.Jet.Duo.fit
#print axioms RankCompetition.TR05.Jet.of_allocation
#print axioms RankCompetition.TR05.Jet.comparable
#print axioms RankCompetition.TR05.Jet.comparable_scale
#print axioms RankCompetition.TR05.Jet.Replicate.ExistsAt.more
#print axioms RankCompetition.TR05.Jet.Replicate.ExistsAt.grid
#print axioms RankCompetition.TR05.Jet.Replicate.extend
#print axioms RankCompetition.TR05.Jet.Replicate.big_product
#print axioms RankCompetition.TR05.Jet.Replicate.core
#print axioms RankCompetition.TR05.Jet.of_square_bound
#print axioms RankCompetition.TR05.Jet.of_large_core
#print axioms RankCompetition.TR05.Jet.comparable_all
#print axioms RankCompetition.TR05.Jet.three_largest
#print axioms RankCompetition.TR05.Jet.Duo.Data.active_overlap
#print axioms RankCompetition.TR05.Jet.Duo.Narrow.fill
#print axioms RankCompetition.TR05.Jet.Duo.balanced
#print axioms RankCompetition.TR05.Jet.Replicate.of_pair
#print axioms RankCompetition.TR05.Jet.Replicate.two_long
#print axioms RankCompetition.TR05.Jet.of_narrow_core
#print axioms RankCompetition.TR05.Jet.long_pair
#print axioms RankCompetition.TR05.Jet.Twin.equal_tail
#print axioms RankCompetition.TR05.Jet.Twin.tiny_core
#print axioms RankCompetition.TR05.Jet.Twin.main_core
#print axioms RankCompetition.TR05.Jet.Twin.climb
#print axioms RankCompetition.TR05.Jet.Twin.small_choice
#print axioms RankCompetition.TR05.Jet.Twin.few
#print axioms RankCompetition.TR05.Jet.Twin.wide
#print axioms RankCompetition.TR05.Jet.tied_max
#print axioms RankCompetition.TR05.Jet.Circuit.Layout.beside
#print axioms RankCompetition.TR05.Jet.Twin.Check.sound_relay
#print axioms RankCompetition.TR05.Jet.Twin.Check.sound_plain
#print axioms RankCompetition.TR05.Jet.Twin.Check.sound_test
#print axioms RankCompetition.TR05.Jet.Twin.Check.known
#print axioms RankCompetition.TR05.Jet.Twin.at_top
#print axioms RankCompetition.TR05.Jet.Twin.full_triple
#print axioms RankCompetition.TR05.Jet.Twin.substantial
#print axioms RankCompetition.TR05.Jet.two_equal_largest_triple
#print axioms RankCompetition.TR05.Jet.Twin.grow
#print axioms RankCompetition.TR05.Jet.Twin.Test.walk
#print axioms RankCompetition.TR05.Jet.Twin.Test.run_ok
#print axioms RankCompetition.TR05.Jet.Twin.trim_six
#print axioms RankCompetition.TR05.Jet.Twin.Test.entry
#print axioms RankCompetition.TR05.Jet.Twin.Test.from_run
#print axioms RankCompetition.TR05.Jet.Twin.repeat_wide
#print axioms RankCompetition.TR05.Jet.Twin.middle
#print axioms RankCompetition.TR05.Jet.Twin.tall
#print axioms RankCompetition.TR05.Jet.Twin.from_test
#print axioms RankCompetition.TR05.Jet.equal_maximum
#print axioms RankCompetition.TR05.Jet.Duo.reserve_end
#print axioms RankCompetition.TR05.Jet.Triangle.Sizes.pack
#print axioms RankCompetition.TR05.Jet.Triangle.Sizes.both
#print axioms RankCompetition.TR05.Jet.Triangle.Sizes.route
#print axioms RankCompetition.TR05.Jet.Triangle.Sizes.short
#print axioms RankCompetition.TR05.Jet.Triangle.Sizes.big
#print axioms RankCompetition.TR05.Jet.Triangle.Sizes.card_ok
#print axioms RankCompetition.TR05.Jet.Triangle.checked
#print axioms RankCompetition.TR05.Jet.Triangle.fit
#print axioms RankCompetition.TR05.Jet.Triangle.triple
#print axioms RankCompetition.TR05.Jet.triangle_three
#print axioms RankCompetition.TR05.Jet.triangle_many
#print axioms RankCompetition.TR05.Jet.Binomial.certified
#print axioms RankCompetition.TR05.Jet.Binomial.one_block
#print axioms RankCompetition.TR05.Jet.Binomial.produce
#print axioms RankCompetition.TR05.Jet.Triangle.Lift.mark_ok
#print axioms RankCompetition.TR05.Jet.Triangle.Lift.local_frame
#print axioms RankCompetition.TR05.Jet.Triangle.Lift.base_test
#print axioms RankCompetition.TR05.Jet.Triangle.Lift.exchange
#print axioms RankCompetition.TR05.Jet.Triangle.Lift.tested
#print axioms RankCompetition.TR05.Jet.Triangle.Lift.check_rows
#print axioms RankCompetition.TR05.Jet.Triangle.Lift.scale
#print axioms RankCompetition.TR05.Jet.Triangle.Lift.finite_range
#print axioms RankCompetition.TR05.Jet.Triangle.Lift.varying
#print axioms RankCompetition.TR05.Jet.Triangle.Lift.sorted
#print axioms RankCompetition.TR05.Jet.triangle_axes
#print axioms RankCompetition.TR05.Jet.triangle_all
#print axioms RankCompetition.TR05.Jet.Terminal.canRead
#print axioms RankCompetition.TR05.Jet.Terminal.hidden
#print axioms RankCompetition.TR05.Jet.Terminal.View.pieces
#print axioms RankCompetition.TR05.Jet.Terminal.one_trial
#print axioms RankCompetition.TR05.Jet.Terminal.together
#print axioms RankCompetition.TR05.Jet.Terminal.Carries.pairs
#print axioms RankCompetition.TR05.Jet.Terminal.routed
#print axioms RankCompetition.TR05.Jet.Terminal.Cycle.Streams.rank
#print axioms RankCompetition.TR05.Jet.Terminal.witness
#print axioms RankCompetition.TR05.Jet.Terminal.fit
#print axioms RankCompetition.TR05.Jet.Terminal.three
#print axioms RankCompetition.TR05.Jet.three_short_long
#print axioms RankCompetition.TR05.Jet.short_axis
#print axioms RankCompetition.TR05.Jet.Terminal.Net.hidden
#print axioms RankCompetition.TR05.Jet.Terminal.Net.Marked.full
#print axioms RankCompetition.TR05.Jet.Terminal.Net.Valid.main_trial
#print axioms RankCompetition.TR05.Jet.Terminal.Net.Valid.local_trial
#print axioms RankCompetition.TR05.Jet.Terminal.Net.Streams.rank
#print axioms RankCompetition.TR05.Jet.Terminal.Net.witness
#print axioms RankCompetition.TR05.Jet.Terminal.Net.fit
#print axioms RankCompetition.TR05.Jet.Terminal.Net.strip
#print axioms RankCompetition.TR05.Jet.Terminal.uniform_strip
#print axioms RankCompetition.TR05.Jet.of_network
#print axioms RankCompetition.TR05.Jet.near_limit
#print axioms RankCompetition.TR05.Jet.cyclic_interval
#print axioms RankCompetition.TR05.Jet.divisible_interval
#print axioms RankCompetition.TR05.Jet.Terminal.Net.moved
#print axioms RankCompetition.TR05.Jet.Terminal.Net.flatSeed
#print axioms RankCompetition.TR05.Jet.Terminal.Net.many_passive
#print axioms RankCompetition.TR05.Jet.Terminal.Net.Flexible.complete
#print axioms RankCompetition.TR05.Jet.Terminal.Net.Flexible.local_trial
#print axioms RankCompetition.TR05.Jet.Terminal.Net.Streams.aggregate
#print axioms RankCompetition.TR05.Jet.Terminal.Net.Flexible.witness
#print axioms RankCompetition.TR05.Jet.Terminal.Net.Flexible.fit
#print axioms RankCompetition.TR05.Jet.Terminal.four_exact
#print axioms RankCompetition.TR05.Jet.of_flexible
#print axioms RankCompetition.TR05.Jet.short_four_long
#print axioms RankCompetition.TR05.Jet.short_four
#print axioms RankCompetition.TR05.Jet.Cluster.primary
#print axioms RankCompetition.TR05.Jet.Cluster.secondary
#print axioms RankCompetition.TR05.Jet.Cluster.Plan.Ready.local_test
#print axioms RankCompetition.TR05.Jet.Cluster.Plan.Ready.combined
#print axioms RankCompetition.TR05.Jet.Cluster.witness
#print axioms RankCompetition.TR05.Jet.Cluster.fit
#print axioms RankCompetition.TR05.Jet.Cluster.edge_ready
#print axioms RankCompetition.TR05.Jet.Terminal.five_exact
#print axioms RankCompetition.TR05.Jet.of_clusters
#print axioms RankCompetition.TR05.Jet.short_five_long
#print axioms RankCompetition.TR05.Jet.short_five
#print axioms RankCompetition.TR05.Jet.Cluster.edge_even_three
#print axioms RankCompetition.TR05.Jet.Cluster.edge_odd_three
#print axioms RankCompetition.TR05.Jet.Cluster.edge_wide
#print axioms RankCompetition.TR05.Jet.wide_edge
#print axioms RankCompetition.TR05.Jet.Cluster.Split.Blocks.ready
#print axioms RankCompetition.TR05.Jet.Cluster.Split.cyclic
#print axioms RankCompetition.TR05.Jet.Cluster.Split.realize
#print axioms RankCompetition.TR05.Jet.split_rows
#print axioms RankCompetition.TR05.Jet.split_quadratic
#print axioms RankCompetition.TR05.Jet.first_layer
#print axioms RankCompetition.TR05.Jet.Cluster.Packed.amount
#print axioms RankCompetition.TR05.Jet.Cluster.Packed.Sheet.sound
#print axioms RankCompetition.TR05.Jet.Cluster.Packed.edge_table
#print axioms RankCompetition.TR05.Jet.Cluster.edge_mid_even
#print axioms RankCompetition.TR05.Jet.Cluster.edge_mid_odd_rank
#print axioms RankCompetition.TR05.Jet.Cluster.edge_all
#print axioms RankCompetition.TR05.Jet.projective_frontier
#print axioms RankCompetition.TR05.Jet.triangle_projective_three
#print axioms RankCompetition.TR05.Jet.binary_edge
#print axioms RankCompetition.TR05.Jet.Edge.options
#print axioms RankCompetition.TR05.Jet.Edge.half_frame
#print axioms RankCompetition.TR05.Jet.Edge.drop_fit
#print axioms RankCompetition.TR05.Jet.Edge.paired_single
#print axioms RankCompetition.TR05.Jet.Edge.strict_long
#print axioms RankCompetition.TR05.Jet.strict_balance
#print axioms RankCompetition.TR05.Jet.projective_axes
#print axioms RankCompetition.TR05.Jet.Terminal.odd_half
#print axioms RankCompetition.TR05.Jet.Edge.Balance.upper_half
#print axioms RankCompetition.TR05.Jet.Edge.Balance.grow_half
#print axioms RankCompetition.TR05.Jet.Edge.Balance.full
#print axioms RankCompetition.TR05.Jet.Edge.Balance.small_range
#print axioms RankCompetition.TR05.Jet.Edge.Balance.center
#print axioms RankCompetition.TR05.Jet.at_half
#print axioms RankCompetition.TR05.Jet.balanced_all
#print axioms RankCompetition.TR05.Jet.Terminal.six_exact
#print axioms RankCompetition.TR05.Jet.short_six_long
#print axioms RankCompetition.TR05.Jet.short_six

private def expected0 : List (Name × List Name) := [
  (``RankCompetition.TR05.two_large_dichotomy, [
    ``RankCompetition.TR05.Pair.Layout.test,
    ``RankCompetition.TR05.Pencil.Frame.ordinary_zero,
    ``RankCompetition.TR05.Pair.transversal_tagging,
    ``RankCompetition.TR05.Pair.total_eq,
    ``RankCompetition.TR05.Pair.ae_twist,
    ``RankCompetition.TR05.immersed,
    ``RankCompetition.TR05.collision_integral,
    ``RankCompetition.TR05.strip_divergence,
    ``RankCompetition.TR05.augmented_reverse,
    ``RankCompetition.TR05.scalar_graph_sq,
    ``RankCompetition.TR05.condition_measurable,
    ``RankCompetition.TR05.semi_superlevel,
    ``RankCompetition.TR05.semi_tangent,
    ``StructureCompetition.RealProjection.Semi.exists_vector,
    ``StructureCompetition.RealProjection.finite_table,
    ``NLA.TR06.Area.immersion_lintegral,
    ``NLA.Proofs.TR06.AlgebraicLocus.generic_smooth_regular_good_polynomial,
    ``NLA.Proofs.TR06.target]),
  (``RankCompetition.TR05.one_region, [
    ``StructureCompetition.SemiGeometry.closed_cover,
    ``StructureCompetition.SemiGeometry.robust_component,
    ``StructureCompetition.SemiGeometry.robust_finite]),
  (``RankCompetition.NR01.upper, [
    ``RankCompetition.NR01.fold_cost,
    ``RankCompetition.NR01.reflect_identity]),
  (``RankCompetition.NR01.exact_iff_gap, [
    ``RankCompetition.NR01.normalized,
    ``RankCompetition.NR01.polygon_threshold,
    ``StructureCompetition.menuErr_le_iff,
    ``StructureCompetition.W_le_menuErr]),
  (``RankCompetition.NR01.small_menu_exact, [
    ``RankCompetition.NR01.menuValue_eq,
    ``RankCompetition.NR01.by_sperner,
    ``RankCompetition.NR01.by_groups,
    ``StructureCompetition.W_set_nonempty]),
  (``RankCompetition.NR01.Restriction.exact_curve, [
    ``RankCompetition.NR01.Restriction.Representation.count_U,
    ``RankCompetition.NR01.Restriction.Representation.count_H,
    ``RankCompetition.NR01.Restriction.Representation.balanced,
    ``RankCompetition.NR01.Restriction.Circular.few,
    ``RankCompetition.NR01.Odd.Slice.Generic.counts,
    ``RankCompetition.NR01.Restriction.arc_bound,
    ``RankCompetition.NR01.menuValue_eq,
    ``StructureCompetition.W_le_menuErr,
    ``StructureCompetition.menuErr_le_iff]),
  (``RankCompetition.NR01.Restriction.small_cases, [
    ``RankCompetition.NR01.upper,
    ``RankCompetition.NR01.exact_iff_gap,
    ``RankCompetition.NR01.Restriction.column_bound,
    ``RankCompetition.NR01.Restriction.Family.second,
    ``StructureCompetition.W_set_nonempty]),
  (``RankCompetition.NR01.Odd.bounds_75, [
    ``RankCompetition.NR01.Odd.Frame.mass_eq,
    ``RankCompetition.NR01.Odd.Chord.concurrent,
    ``RankCompetition.NR01.Odd.Slice.Near.sparse,
    ``RankCompetition.NR01.Odd.Pair.opposite_vertex,
    ``RankCompetition.NR01.Odd.primitive_relation_pow,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Odd.bounds_111, [
    ``RankCompetition.NR01.Odd.Pair.odd_impossible,
    ``RankCompetition.NR01.Odd.Frame.mass_eq,
    ``RankCompetition.NR01.Odd.Slice.Rich.sparse,
    ``RankCompetition.NR01.Odd.Chord.concurrent,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.TR05.one_large_dichotomy, [
    ``RankCompetition.TR05.grouped,
    ``RankCompetition.TR05.complementary_bound,
    ``RankCompetition.TR05.Pair.Block.ordinary_point,
    ``RankCompetition.TR05.Pair.Block.residual_inj,
    ``RankCompetition.TR05.Group.Chart.change_line,
    ``RankCompetition.TR05.Pair.Block.exists_test,
    ``RankCompetition.TR05.Group.Chart.good,
    ``RankCompetition.TR05.Group.Chart.main_inj,
    ``RankCompetition.TR05.Group.Chart.side_inj,
    ``RankCompetition.TR05.Group.Chart.Silent.collapse,
    ``RankCompetition.TR05.Group.Chart.rows,
    ``RankCompetition.TR05.Group.Chart.spans,
    ``RankCompetition.TR05.Group.general_injective,
    ``StructureCompetition.RealProjection.coordinate_iff,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``NLA.Proofs.TR06.Model.regularDecomposition_decoder_iff,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.pencil, [
    ``RankCompetition.TR05.one_large,
    ``RankCompetition.TR05.Group.Chart.two_high,
    ``RankCompetition.TR05.Pair.Block.formula,
    ``RankCompetition.TR05.Group.Chart.packet_line,
    ``RankCompetition.TR05.Pair.integral_top,
    ``StructureCompetition.RealProjection.finite_table]),
  (``RankCompetition.TR05.through_nine_dichotomy, [
    ``RankCompetition.TR05.through_nine,
    ``RankCompetition.TR05.many_modes,
    ``RankCompetition.TR05.ambient,
    ``RankCompetition.TR05.certified,
    ``RankCompetition.TR05.Radix.complete_sound,
    ``RankCompetition.TR05.Radix.eval_bits,
    ``RankCompetition.TR05.Radix.sound,
    ``RankCompetition.TR05.Radix.Order3.checked,
    ``RankCompetition.TR05.Radix.Order4.checked,
    ``RankCompetition.TR05.Radix.Order5.checked,
    ``RankCompetition.TR05.Radix.Seed2_2_2_2_2_2_9.rank,
    ``RankCompetition.TR05.Radix.Ranked.realize,
    ``RankCompetition.TR05.Radix.kill_high,
    ``RankCompetition.TR05.Radix.kill_low,
    ``RankCompetition.TR05.Pair.Block.zero_packet,
    ``RankCompetition.TR05.Pair.transversal_tagging,
    ``RankCompetition.TR05.Pair.integral_top,
    ``NLA.TR06.Area.immersion_lintegral,
    ``NLA.Proofs.TR06.target,
    ``StructureCompetition.RealProjection.finite_table]),
  (``RankCompetition.NR01.Flux.pointwise, [
    ``RankCompetition.NR01.Flux.Packed.Lam.result,
    ``RankCompetition.NR01.Flux.Packed.S.result,
    ``RankCompetition.NR01.Flux.Packed.J.result,
    ``RankCompetition.NR01.Flux.Packed.H.result,
    ``RankCompetition.NR01.Flux.Packed.Tree.sound,
    ``RankCompetition.NR01.Flux.Packed.compare,
    ``RankCompetition.TR05.Radix.eval_bits,
    ``RankCompetition.NR01.Flux.form_nonneg,
    ``RankCompetition.NR01.Flux.of_minors]),
  (``RankCompetition.NR01.Transfer.logarithmic_lower, [
    ``RankCompetition.NR01.Transfer.cell_bound,
    ``RankCompetition.NR01.Transfer.effective_transfer,
    ``RankCompetition.NR01.Transfer.finite_transfer,
    ``RankCompetition.NR01.Transfer.Profile.integral_bound,
    ``RankCompetition.NR01.Transfer.Profile.nonnegative_divergence,
    ``RankCompetition.NR01.Transfer.Wave.div_current,
    ``RankCompetition.NR01.Transfer.Wave.div_stress,
    ``RankCompetition.NR01.Transfer.half_plane,
    ``RankCompetition.NR01.Transfer.Profile.bottom_at,
    ``RankCompetition.NR01.Transfer.cost,
    ``RankCompetition.NR01.Transfer.slack_lower,
    ``RankCompetition.NR01.Flux.pointwise,
    ``RankCompetition.NR01.Flux.Packed.compare]),
  (``RankCompetition.NR01.Odd.exact_41, [
    ``RankCompetition.NR01.Odd.lower_41,
    ``RankCompetition.NR01.upper,
    ``RankCompetition.NR01.Odd.five_dimensional_necessary,
    ``RankCompetition.NR01.Odd.Pair.circular_picture,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.impossible,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.clean,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.no_block,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.facet_propagation,
    ``RankCompetition.NR01.Odd.Slice.Packet.consecutive]),
  (``RankCompetition.NR01.Transfer.eventual_bits, [
    ``RankCompetition.NR01.Transfer.eventual_rate,
    ``RankCompetition.NR01.Transfer.bits_lower,
    ``RankCompetition.NR01.Transfer.logarithmic_lower,
    ``RankCompetition.NR01.Transfer.rate_limit,
    ``RankCompetition.NR01.Flux.pointwise]),
  (``RankCompetition.TR05.stationary_dichotomy, [
    ``RankCompetition.TR05.stationary,
    ``RankCompetition.TR05.Pair.Block.stationary_test,
    ``RankCompetition.TR05.Group.Growth.resolves,
    ``RankCompetition.TR05.Group.Growth.exists_free,
    ``RankCompetition.TR05.Group.Growth.ample,
    ``RankCompetition.TR05.Group.Growth.avoid,
    ``RankCompetition.TR05.Group.Growth.flat,
    ``RankCompetition.TR05.Group.Growth.exchange,
    ``RankCompetition.TR05.Group.Growth.inf_const,
    ``RankCompetition.TR05.Group.Growth.independent,
    ``RankCompetition.TR05.Group.Growth.no_common,
    ``RankCompetition.TR05.Group.Growth.twist_mem,
    ``RankCompetition.TR05.Group.Growth.change_mem,
    ``RankCompetition.TR05.Group.Growth.motion_apply,
    ``RankCompetition.TR05.Group.Growth.jet_injective,
    ``RankCompetition.TR05.Pair.integral_top,
    ``NLA.Proofs.TR06.target,
    ``StructureCompetition.RealProjection.coordinate_iff]),
  (``RankCompetition.NR01.Transfer.necessary_two_sided, [
    ``RankCompetition.NR01.Transfer.two_missing_faces,
    ``RankCompetition.NR01.Odd.Pair.of_factors,
    ``RankCompetition.NR01.Transfer.find_missing,
    ``RankCompetition.NR01.Transfer.Masks.obstruction,
    ``RankCompetition.NR01.Transfer.Masks.avoid,
    ``RankCompetition.NR01.Transfer.Masks.lower_graph,
    ``RankCompetition.NR01.Transfer.Masks.lower_exceptional,
    ``RankCompetition.NR01.Transfer.prediction_of_capacity]),
  (``RankCompetition.TR05.binary_except_odd_top, [
    ``RankCompetition.TR05.ambient,
    ``RankCompetition.TR05.binary_layers,
    ``RankCompetition.TR05.multi_grouped,
    ``RankCompetition.TR05.Pair.Block.exists_multi,
    ``RankCompetition.TR05.Group.Growth.residual,
    ``RankCompetition.TR05.Group.Growth.joint_injective,
    ``RankCompetition.TR05.Group.Growth.flat,
    ``RankCompetition.TR05.Group.Growth.select,
    ``RankCompetition.TR05.Group.Growth.finish,
    ``RankCompetition.TR05.Group.Growth.schedule,
    ``RankCompetition.TR05.Pair.integral_top,
    ``RankCompetition.TR05.Pair.angular,
    ``StructureCompetition.RealProjection.coordinate_iff]),
  (``RankCompetition.TR05.at_multiple, [
    ``RankCompetition.TR05.layer_arithmetic,
    ``RankCompetition.TR05.multi_grouped,
    ``RankCompetition.TR05.ambient,
    ``RankCompetition.TR05.Pair.Block.multi_test,
    ``RankCompetition.TR05.Group.Growth.motions]),
  (``RankCompetition.TR05.Confluence.escape, [
    ``RankCompetition.TR05.Confluence.robust_open,
    ``RankCompetition.TR05.Confluence.persistent,
    ``RankCompetition.TR05.Confluence.local_curve,
    ``RankCompetition.TR05.Confluence.split_near,
    ``RankCompetition.TR05.Confluence.frozen,
    ``RankCompetition.TR05.Confluence.orbit_flat,
    ``RankCompetition.TR05.Confluence.column_line,
    ``RankCompetition.TR05.Confluence.residual,
    ``RankCompetition.TR05.Confluence.impossible,
    ``StructureCompetition.RealProjection.coordinate_iff]),
  (``RankCompetition.NR01.Transfer.FreeTriangles.further_defects, [
    ``RankCompetition.NR01.Transfer.FreeTriangles.lower,
    ``RankCompetition.NR01.Transfer.Masks.lower_tiles,
    ``RankCompetition.NR01.Transfer.Masks.eight,
    ``RankCompetition.NR01.Transfer.Masks.no_grid,
    ``RankCompetition.NR01.Transfer.Masks.rectangle,
    ``RankCompetition.NR01.Transfer.FreeTriangles.section_bound]),
  (``RankCompetition.NR01.Transfer.Masks.lower_five, [
    ``RankCompetition.NR01.Transfer.Masks.odd_tile_bound,
    ``RankCompetition.NR01.Transfer.Masks.seven,
    ``RankCompetition.NR01.Transfer.Masks.two_rows,
    ``RankCompetition.NR01.Transfer.Masks.pencil_keys,
    ``RankCompetition.NR01.Transfer.no_square_keys,
    ``RankCompetition.NR01.Transfer.seven_arithmetic]),
  (``RankCompetition.TR05.Confluence.one_pair, [
    ``RankCompetition.TR05.Confluence.peel,
    ``RankCompetition.TR05.Confluence.escape,
    ``RankCompetition.TR05.Confluence.via_limits,
    ``RankCompetition.TR05.Confluence.restore_injective,
    ``RankCompetition.TR05.Confluence.restored,
    ``RankCompetition.TR05.Confluence.cubic_limit,
    ``RankCompetition.TR05.Confluence.polar_limit,
    ``RankCompetition.TR05.Confluence.defect_limit,
    ``RankCompetition.TR05.Confluence.defect_high,
    ``RankCompetition.TR05.Confluence.local_curve,
    ``RankCompetition.TR05.Confluence.persistent]),
  (``RankCompetition.TR05.high_binary, [
    ``RankCompetition.TR05.high_formats,
    ``RankCompetition.TR05.high_binary_count,
    ``RankCompetition.TR05.paired_budget,
    ``RankCompetition.TR05.ambient,
    ``RankCompetition.TR05.paired,
    ``RankCompetition.TR05.Pair.Block.confluent_test,
    ``RankCompetition.TR05.Pair.Block.unrestricted_tangents,
    ``RankCompetition.TR05.Pair.Block.slot_test,
    ``RankCompetition.TR05.Confluence.one_pair,
    ``RankCompetition.TR05.Confluence.forced,
    ``RankCompetition.TR05.Group.Mixed.all_mixed,
    ``RankCompetition.TR05.Group.Mixed.convert_apply,
    ``RankCompetition.TR05.Group.Mixed.many,
    ``RankCompetition.TR05.Group.Growth.many_independent,
    ``RankCompetition.TR05.Group.Growth.linear_phase,
    ``RankCompetition.TR05.Group.Growth.flat,
    ``RankCompetition.TR05.Group.Growth.decline,
    ``RankCompetition.TR05.Pair.integral_top,
    ``RankCompetition.TR05.Pair.angular,
    ``StructureCompetition.RealProjection.coordinate_iff]),
  (``RankCompetition.TR05.paired, [
    ``RankCompetition.TR05.Confluence.ordinary_injective,
    ``RankCompetition.TR05.Group.Mixed.full,
    ``RankCompetition.TR05.Group.Mixed.ranges,
    ``RankCompetition.TR05.Group.Mixed.polar_log,
    ``RankCompetition.TR05.Group.Mixed.seed_injective,
    ``RankCompetition.TR05.Group.Growth.capacity,
    ``RankCompetition.TR05.Pair.Block.ordinary_point,
    ``RankCompetition.TR05.Pair.infinite_of_test]),
  (``RankCompetition.NR01.Transfer.SimplexBlocks.interior_neighbor, [
    ``RankCompetition.NR01.Transfer.SimplexBlocks.lower_star,
    ``RankCompetition.NR01.Transfer.SimplexBlocks.incomplete,
    ``RankCompetition.NR01.Transfer.SimplexBlocks.lower_symbols,
    ``RankCompetition.NR01.Transfer.SimplexBlocks.separates,
    ``RankCompetition.NR01.Transfer.Quadratic.slope_rectangle,
    ``RankCompetition.NR01.Transfer.SimplexBlocks.two_slopes]),
  (``RankCompetition.NR01.Odd.Slice.FiveSlice.polygon_five, [
    ``RankCompetition.NR01.Odd.Slice.Belt.no_six,
    ``RankCompetition.NR01.Odd.Slice.Belt.ear_block,
    ``RankCompetition.NR01.Odd.Slice.Belt.cross_tip,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.polygon_bound,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.isolated]),
  (``RankCompetition.NR01.Transfer.exact_distance, [
    ``RankCompetition.NR01.Transfer.upper_distance,
    ``RankCompetition.NR01.Transfer.line_upper,
    ``RankCompetition.NR01.Transfer.lower_distance,
    ``RankCompetition.NR01.Transfer.distance_rank,
    ``RankCompetition.NR01.Transfer.Coupling.symmetric_bound]),
  (``RankCompetition.NR01.Transfer.lower_transition, [
    ``RankCompetition.NR01.Transfer.lower_distance_general,
    ``RankCompetition.NR01.Transfer.distance_slack,
    ``RankCompetition.NR01.Transfer.Coupling.symmetric_bound]),
  (``RankCompetition.NR01.Transfer.SpanCuts.small_side, [
    ``RankCompetition.NR01.Transfer.SpanCuts.necessary_overlap,
    ``RankCompetition.NR01.Transfer.SpanCuts.overlap_of_small]),
  (``RankCompetition.NR01.Odd.exact_42, [
    ``RankCompetition.NR01.upper,
    ``RankCompetition.NR01.Odd.lower_42,
    ``RankCompetition.NR01.Odd.five_dimensional_necessary,
    ``RankCompetition.NR01.Odd.Pair.wheel,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.wheel_impossible,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.triangle_count,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.pentagon_count,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.fork_at,
    ``RankCompetition.NR01.Odd.Slice.Packet.side_cost,
    ``RankCompetition.NR01.Odd.Slice.Packet.one_prism,
    ``RankCompetition.NR01.Odd.Slice.Packet.six_pentagons,
    ``RankCompetition.NR01.Odd.Slice.FiveSlice.polygon_five]),
  (``RankCompetition.TR05.binary_all, [
    ``RankCompetition.TR05.ambient,
    ``RankCompetition.TR05.binary_range,
    ``RankCompetition.TR05.paired,
    ``RankCompetition.TR05.through_nine_dichotomy,
    ``RankCompetition.TR05.Pair.Block.binary_test,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular,
    ``RankCompetition.TR05.Binary.larger_modes,
    ``RankCompetition.TR05.Binary.enlarge,
    ``RankCompetition.TR05.Binary.top,
    ``RankCompetition.TR05.Binary.certify,
    ``RankCompetition.TR05.Binary.divide_at,
    ``RankCompetition.TR05.Binary.Cuts.fits,
    ``RankCompetition.TR05.Binary.blocked_13,
    ``RankCompetition.TR05.Binary.provide_all,
    ``RankCompetition.TR05.Binary.triangular,
    ``RankCompetition.TR05.Binary.secondary,
    ``RankCompetition.TR05.Binary.fixed_eq,
    ``RankCompetition.TR05.Confluence.via_limits,
    ``RankCompetition.TR05.Group.Growth.general_clear,
    ``StructureCompetition.RealProjection.coordinate_iff]),
  (``RankCompetition.NR01.Transfer.SimpleLift.lower_count, [
    ``RankCompetition.NR01.Transfer.SimpleLift.long_count,
    ``RankCompetition.NR01.Transfer.SimpleLift.long,
    ``RankCompetition.NR01.Transfer.LocalRays.big,
    ``RankCompetition.NR01.Transfer.LocalRays.lower_fourth,
    ``RankCompetition.NR01.Transfer.lower_distance]),
  (``RankCompetition.NR01.stable_nine_vs_ten, [
    ``RankCompetition.NR01.eleven_prediction,
    ``RankCompetition.NR01.eleven,
    ``RankCompetition.NR01.Odd.exact_41,
    ``RankCompetition.NR01.Odd.exact_42,
    ``RankCompetition.NR01.Odd.exact_43_48,
    ``RankCompetition.NR01.robust_switch,
    ``RankCompetition.NR01.unrestricted_error,
    ``RankCompetition.NR01.cover_two_less,
    ``RankCompetition.NR01.buffer_positive,
    ``RankCompetition.NR01.exact_iff_gap,
    ``RankCompetition.NR01.moving_columns,
    ``StructureCompetition.W_perturbation_bound]),
  (``RankCompetition.NR01.minimum_menu_ten, [
    ``RankCompetition.NR01.two_iff_exact,
    ``RankCompetition.NR01.cover_predecessor,
    ``RankCompetition.NR01.eleven_prediction,
    ``RankCompetition.NR01.Restriction.cover]),
  (``RankCompetition.NR01.Transfer.SpanCuts.density_lower, [
    ``RankCompetition.NR01.Transfer.SpanCuts.density,
    ``RankCompetition.NR01.Transfer.SpanCuts.Abundant.minimize,
    ``RankCompetition.NR01.Transfer.SpanCuts.Minimal.half,
    ``RankCompetition.NR01.Transfer.SpanCuts.Minimal.strict,
    ``RankCompetition.NR01.Transfer.SpanCuts.three_visible,
    ``RankCompetition.NR01.Transfer.SpanCuts.rank_coordinates]),
  (``RankCompetition.NR01.Transfer.SimpleLift.face_obstruction, [
    ``RankCompetition.NR01.Transfer.SpanCuts.balanced_even,
    ``RankCompetition.NR01.Transfer.SpanCuts.DenseSubset.shared,
    ``RankCompetition.NR01.Transfer.SpanCuts.living_le,
    ``RankCompetition.NR01.Transfer.SimpleLift.face_alternative,
    ``RankCompetition.NR01.Transfer.LocalRays.active_pair,
    ``RankCompetition.NR01.Transfer.SpanCuts.DenseSubset.negative]),
  (``RankCompetition.NR01.Transfer.SimpleLift.face_odd, [
    ``RankCompetition.NR01.Transfer.SpanCuts.balanced_odd,
    ``RankCompetition.NR01.Transfer.SpanCuts.density,
    ``RankCompetition.NR01.Transfer.SimpleLift.face_alternative]),
  (``RankCompetition.NR01.Odd.lower_from_111, [
    ``RankCompetition.NR01.Odd.lower_111,
    ``RankCompetition.NR01.Odd.lower_112,
    ``RankCompetition.NR01.Odd.lower_thirteen,
    ``RankCompetition.NR01.Odd.Cubic.twelve_impossible,
    ``RankCompetition.NR01.Odd.Cubic.twelve_small_simple,
    ``RankCompetition.NR01.Odd.Cubic.regular_of_full,
    ``RankCompetition.NR01.Odd.Cubic.full_dimension,
    ``RankCompetition.NR01.Odd.Cubic.Joint.dimension_bound,
    ``RankCompetition.NR01.Odd.Cubic.third_chord,
    ``RankCompetition.NR01.Odd.Slice.twelve_seven]),
  (``RankCompetition.NR01.Odd.bounds_112, [
    ``RankCompetition.NR01.Odd.lower_112,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.TR05.uniform, [
    ``RankCompetition.TR05.split_axis,
    ``RankCompetition.TR05.routed,
    ``RankCompetition.TR05.ambient,
    ``RankCompetition.TR05.Pair.Block.unrestricted_tangents,
    ``RankCompetition.TR05.Group.Mixed.many,
    ``RankCompetition.TR05.Confluence.one_pair,
    ``RankCompetition.TR05.Pair.Block.slot_test,
    ``RankCompetition.TR05.Pair.integral_top,
    ``RankCompetition.TR05.Pair.angular,
    ``RankCompetition.TR05.Confluence.Band.Enough.grow,
    ``RankCompetition.TR05.Confluence.Band.four,
    ``RankCompetition.TR05.Confluence.Band.nine,
    ``RankCompetition.TR05.Confluence.Band.Enough.allocate,
    ``RankCompetition.TR05.Confluence.Band.complete,
    ``RankCompetition.TR05.Confluence.Band.Route.sound,
    ``RankCompetition.TR05.Confluence.Band.Fits.good,
    ``RankCompetition.TR05.Confluence.Band.seed,
    ``RankCompetition.TR05.Confluence.Band.balanced,
    ``RankCompetition.TR05.Confluence.Band.Split.divide,
    ``RankCompetition.TR05.Confluence.Band.Split.recover,
    ``RankCompetition.TR05.Confluence.Band.Split.project,
    ``RankCompetition.TR05.Confluence.Band.Split.second,
    ``RankCompetition.TR05.Confluence.Band.general_room,
    ``RankCompetition.TR05.Confluence.Band.enlarge,
    ``RankCompetition.TR05.Confluence.Band.fresh,
    ``RankCompetition.TR05.Confluence.Band.edge,
    ``RankCompetition.TR05.Confluence.Band.step,
    ``RankCompetition.TR05.Confluence.Band.Insert.factor,
    ``StructureCompetition.RealProjection.coordinate_iff]),
  (``RankCompetition.NR01.Odd.Cubic.full_projection_lower, [
    ``RankCompetition.NR01.Odd.Cubic.regular_of_full,
    ``RankCompetition.NR01.Odd.Cubic.complementary_lower,
    ``RankCompetition.NR01.Odd.Cubic.larger_system,
    ``RankCompetition.NR01.Odd.Cubic.Joint.full_lower,
    ``RankCompetition.NR01.Odd.Cubic.Joint.strict_dimension,
    ``RankCompetition.NR01.Odd.Cubic.Joint.window_unique,
    ``RankCompetition.NR01.Odd.Cubic.Joint.crossing_windows,
    ``RankCompetition.NR01.Odd.Cubic.Joint.overlap_two]),
  (``RankCompetition.NR01.Transfer.Feedback.orthogonal_iff, [
    ``RankCompetition.NR01.Transfer.Feedback.spectrum_iff,
    ``RankCompetition.NR01.Transfer.Feedback.Realizes.spectrum,
    ``RankCompetition.NR01.Transfer.Feedback.Realizes.classify,
    ``RankCompetition.NR01.Transfer.Feedback.Vertices.poles,
    ``RankCompetition.NR01.Transfer.Feedback.realization_iff,
    ``RankCompetition.NR01.Transfer.Feedback.Responds.cross,
    ``RankCompetition.NR01.Transfer.Feedback.common_reflection,
    ``RankCompetition.NR01.Transfer.Feedback.table_solutions,
    ``RankCompetition.NR01.Transfer.Feedback.signed_exists]),
  (``RankCompetition.NR01.Transfer.Feedback.Realizes.count, [
    ``RankCompetition.NR01.Transfer.Feedback.outputs_injective,
    ``RankCompetition.NR01.Transfer.Feedback.Spectrum.range]),
  (``RankCompetition.NR01.Transfer.Feedback.table_chain, [
    ``RankCompetition.NR01.Transfer.Feedback.LinearOut.length,
    ``RankCompetition.NR01.Transfer.Feedback.table_spec]),
  (``RankCompetition.NR01.Odd.Cubic.hidden_or_nonsimple, [
    ``RankCompetition.NR01.Odd.Cubic.projected_lower,
    ``RankCompetition.NR01.Odd.Cubic.full_projection_linear,
    ``RankCompetition.NR01.Odd.Cubic.complementary_linear,
    ``RankCompetition.NR01.Odd.Cubic.Joint.joint_linear,
    ``RankCompetition.NR01.Odd.Cubic.Joint.overlap_one,
    ``RankCompetition.NR01.Odd.Cubic.Joint.joint_impossible]),
  (``RankCompetition.TR05.ternary_all, [
    ``RankCompetition.TR05.five_range,
    ``RankCompetition.TR05.order_range,
    ``RankCompetition.TR05.reached,
    ``RankCompetition.TR05.routed,
    ``RankCompetition.TR05.ambient,
    ``RankCompetition.TR05.through_nine_dichotomy,
    ``RankCompetition.TR05.certified,
    ``RankCompetition.TR05.Pair.angular,
    ``RankCompetition.TR05.high_formats,
    ``RankCompetition.TR05.Confluence.Band.Search.large,
    ``RankCompetition.TR05.Confluence.Band.Search.spread,
    ``RankCompetition.TR05.Confluence.Band.Search.alternatives,
    ``RankCompetition.TR05.Confluence.Band.Search.scan_sound,
    ``RankCompetition.TR05.Confluence.Band.one,
    ``RankCompetition.TR05.Confluence.Band.Route.sound,
    ``RankCompetition.TR05.Radix.Mod2_3_3_3_3_16.rank,
    ``RankCompetition.TR05.Radix.Mod3_3_3_3_3_22.rank,
    ``RankCompetition.TR05.Radix.Mod2_2_2_3_3_3_21.rank,
    ``RankCompetition.TR05.Radix.Mod3_3_3_3_3_3_56.rank,
    ``RankCompetition.TR05.Radix.Mod2_2_2_2_2_2_3_21.rank,
    ``RankCompetition.TR05.Radix.Residue.ranked,
    ``RankCompetition.TR05.Radix.Residue.independent,
    ``RankCompetition.TR05.Radix.Residue.sound,
    ``RankCompetition.TR05.Radix.Residue.lift,
    ``RankCompetition.TR05.Radix.Residue.expand,
    ``RankCompetition.TR05.Radix.Residue.mod_of_mask,
    ``RankCompetition.TR05.Radix.Residue.bound,
    ``RankCompetition.TR05.Radix.Residue.mix_sound,
    ``RankCompetition.TR05.Radix.Residue.close,
    ``RankCompetition.TR05.Radix.Residue.glue,
    ``RankCompetition.TR05.Radix.Residue.same]),
  (``RankCompetition.NR01.Odd.lower_from_75, [
    ``RankCompetition.NR01.Odd.lower_75,
    ``RankCompetition.NR01.Odd.lower_76,
    ``RankCompetition.NR01.Odd.lower_77,
    ``RankCompetition.NR01.Odd.lower_twelve,
    ``RankCompetition.NR01.Odd.Cubic.eleven_impossible,
    ``RankCompetition.NR01.Odd.Cubic.near_visible,
    ``RankCompetition.NR01.Odd.Cubic.near_full,
    ``RankCompetition.NR01.Odd.Cubic.hidden_lower,
    ``RankCompetition.NR01.Odd.Cubic.complementary_linear,
    ``RankCompetition.NR01.Odd.Slice.saturation]),
  (``RankCompetition.NR01.Odd.bounds_76, [
    ``RankCompetition.NR01.Odd.lower_76,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Transfer.big_direction_block, [
    ``RankCompetition.NR01.Transfer.DirectionBlocks.lower,
    ``RankCompetition.NR01.Transfer.Keeps.lower,
    ``RankCompetition.NR01.Transfer.Keeps.harmonic,
    ``RankCompetition.NR01.Transfer.lower_split,
    ``RankCompetition.NR01.Transfer.split_width,
    ``RankCompetition.NR01.Transfer.letters_sperner,
    ``RankCompetition.NR01.Transfer.two_bound,
    ``RankCompetition.NR01.Transfer.SmallGroups.split,
    ``RankCompetition.NR01.Transfer.LinearPart.total_changes]),
  (``RankCompetition.NR01.Transfer.big_component, [
    ``RankCompetition.NR01.Transfer.Direct.lower,
    ``RankCompetition.NR01.Transfer.Pieces.lower,
    ``RankCompetition.NR01.Transfer.lower_representation,
    ``RankCompetition.NR01.Transfer.representations_places,
    ``RankCompetition.NR01.Transfer.two_groups_lower]),
  (``RankCompetition.NR01.Odd.Cubic.hidden_density, [
    ``RankCompetition.NR01.Odd.Cubic.hidden_count,
    ``RankCompetition.NR01.Odd.Cubic.restricted_pair,
    ``RankCompetition.NR01.Odd.Cubic.Restricted.quantitative,
    ``RankCompetition.NR01.Odd.Cubic.Restricted.central_conflict]),
  (``RankCompetition.TR05.four_all, [
    ``RankCompetition.TR05.five_range,
    ``RankCompetition.TR05.from_checked,
    ``RankCompetition.TR05.from_mixed,
    ``RankCompetition.TR05.Pair.integral_top,
    ``RankCompetition.TR05.Pair.angular,
    ``RankCompetition.TR05.Confluence.one_pair,
    ``RankCompetition.TR05.Confluence.Band.balanced,
    ``RankCompetition.TR05.certified,
    ``RankCompetition.TR05.Radix.Doubles.resolve,
    ``RankCompetition.TR05.Radix.Doubles.visit_sound,
    ``RankCompetition.TR05.Radix.Doubles.works,
    ``RankCompetition.TR05.Radix.Doubles.ready,
    ``RankCompetition.TR05.Radix.Doubles.clean,
    ``RankCompetition.TR05.Radix.Doubles.test,
    ``RankCompetition.TR05.Radix.Doubles.spells,
    ``RankCompetition.TR05.Radix.Doubles.columns,
    ``RankCompetition.TR05.Radix.Doubles.enumerate_coords,
    ``RankCompetition.TR05.Radix.Doubles.Double334.rank,
    ``RankCompetition.TR05.Radix.Doubles.Double344.rank,
    ``RankCompetition.TR05.Radix.Doubles.Double444.rank,
    ``RankCompetition.TR05.Radix.Doubles.Double4444.rank,
    ``RankCompetition.TR05.Radix.Doubles.Double33334.rank,
    ``RankCompetition.TR05.Radix.Mod3_3_4_4_13.rank,
    ``RankCompetition.TR05.Radix.Mod2_2_4_4_4_21.rank,
    ``RankCompetition.TR05.Radix.Mod3_3_3_4_4_33.rank,
    ``RankCompetition.TR05.Radix.Mod3_4_4_4_4_51.rank,
    ``RankCompetition.TR05.Radix.Mod2_2_2_3_3_4_26.rank,
    ``RankCompetition.TR05.Radix.Mod2_2_2_2_2_2_4_25.rank,
    ``RankCompetition.TR05.Radix.Residue.lift,
    ``RankCompetition.TR05.Radix.Residue.close]),
  (``RankCompetition.NR01.Odd.Cubic.hidden_below_prediction, [
    ``RankCompetition.NR01.Odd.Cubic.hidden_vertex,
    ``RankCompetition.NR01.Odd.Cubic.visible_linear,
    ``RankCompetition.NR01.Odd.Cubic.full_projection_linear,
    ``RankCompetition.NR01.Odd.Cubic.Facing.simple,
    ``RankCompetition.NR01.Odd.Cubic.Facing.defective_size,
    ``RankCompetition.NR01.Odd.Cubic.Facing.corner,
    ``RankCompetition.NR01.Odd.Cubic.TwoEnds.injective,
    ``RankCompetition.NR01.Odd.Slice.UniqueWeight.basis,
    ``RankCompetition.NR01.Odd.Slice.positive_weights]),
  (``RankCompetition.NR01.Transfer.necessary_cuts, [
    ``RankCompetition.NR01.Transfer.lower_sweep,
    ``RankCompetition.NR01.Transfer.sweep_capacity,
    ``RankCompetition.NR01.Transfer.one_line,
    ``RankCompetition.NR01.Transfer.Runs.bound_nonempty,
    ``RankCompetition.NR01.Transfer.Fibers.sweep_bound,
    ``RankCompetition.NR01.Transfer.Fibers.shifted_two,
    ``RankCompetition.NR01.Transfer.Fibers.level_bound,
    ``RankCompetition.NR01.Transfer.Fibers.check_limits,
    ``RankCompetition.NR01.Transfer.Fibers.golden_space,
    ``RankCompetition.NR01.Transfer.Fibers.third_capacity,
    ``RankCompetition.NR01.Transfer.Fibers.generic_bound,
    ``RankCompetition.NR01.Transfer.Fibers.six_small]),
  (``RankCompetition.NR01.Odd.lower_from_110, [
    ``RankCompetition.NR01.Odd.Cubic.twelve_snap,
    ``RankCompetition.NR01.Odd.Cubic.twelve_dimensions,
    ``RankCompetition.NR01.Odd.Cubic.Snap.combined,
    ``RankCompetition.NR01.Odd.Cubic.hidden_pair_count,
    ``RankCompetition.NR01.Odd.Cubic.pair_wide,
    ``RankCompetition.NR01.Odd.Cubic.Restricted.four_clean,
    ``RankCompetition.NR01.Odd.Cubic.Restricted.front_gain,
    ``RankCompetition.NR01.Odd.Cubic.Restricted.rear_gain]),
  (``RankCompetition.NR01.Odd.bounds_110, [
    ``RankCompetition.NR01.Odd.lower_110,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Transfer.puncture_cap, [
    ``RankCompetition.NR01.Transfer.punctured_two,
    ``RankCompetition.NR01.Transfer.Spread.punctured_dim,
    ``RankCompetition.NR01.Transfer.common_spread,
    ``RankCompetition.NR01.Transfer.Fibers.allowance_capacity,
    ``RankCompetition.NR01.Transfer.Fibers.two_tests,
    ``RankCompetition.NR01.Transfer.Fibers.on_line]),
  (``RankCompetition.NR01.Transfer.necessary_ratios, [
    ``RankCompetition.NR01.Transfer.Spread.magnitude,
    ``RankCompetition.NR01.Transfer.Spread.ratio_count,
    ``RankCompetition.NR01.Transfer.Spread.threshold,
    ``RankCompetition.NR01.Transfer.common_spread])]

private def expected1 : List (Name × List Name) := [
  (``RankCompetition.TR05.exponential_sizes, [
    ``RankCompetition.TR05.all_in_interval,
    ``RankCompetition.TR05.split_axis,
    ``RankCompetition.TR05.Pair.integral_top,
    ``RankCompetition.TR05.Pair.angular,
    ``RankCompetition.TR05.Confluence.Band.Envelope.Pack.enough,
    ``RankCompetition.TR05.Confluence.Band.Envelope.Pack.next,
    ``RankCompetition.TR05.Confluence.Band.Envelope.flat,
    ``RankCompetition.TR05.Confluence.Band.Envelope.fill,
    ``RankCompetition.TR05.Confluence.Band.Envelope.slope_bound,
    ``RankCompetition.TR05.Confluence.Band.Envelope.slope_next,
    ``RankCompetition.TR05.Confluence.Band.Envelope.rows_next,
    ``RankCompetition.TR05.Confluence.Band.Envelope.Room.start,
    ``RankCompetition.TR05.Confluence.Band.Envelope.from_base,
    ``RankCompetition.TR05.Confluence.Band.Envelope.from_two,
    ``RankCompetition.TR05.Confluence.Band.Envelope.two,
    ``RankCompetition.TR05.four_all]),
  (``RankCompetition.TR05.mode_interval, [
    ``RankCompetition.TR05.all_in_interval,
    ``RankCompetition.TR05.split_axis,
    ``RankCompetition.TR05.Pair.integral_top,
    ``RankCompetition.TR05.Pair.angular,
    ``RankCompetition.TR05.Confluence.Band.Envelope.Pack.enough,
    ``RankCompetition.TR05.Confluence.Band.Envelope.Pack.next,
    ``RankCompetition.TR05.Confluence.Band.Envelope.flat,
    ``RankCompetition.TR05.Confluence.Band.Envelope.fill,
    ``RankCompetition.TR05.Confluence.Band.Envelope.slope_bound,
    ``RankCompetition.TR05.Confluence.Band.Envelope.slope_next,
    ``RankCompetition.TR05.Confluence.Band.Envelope.rows_next,
    ``RankCompetition.TR05.Confluence.Band.Envelope.Room.start,
    ``RankCompetition.TR05.Confluence.Band.Envelope.from_base,
    ``RankCompetition.TR05.Confluence.Band.Envelope.Base.room,
    ``RankCompetition.TR05.Confluence.Band.Envelope.Base.test,
    ``RankCompetition.TR05.Confluence.Band.four,
    ``RankCompetition.TR05.Confluence.Band.nine]),
  (``RankCompetition.NR01.Transfer.Cuts.minimal_witness, [
    ``RankCompetition.NR01.Transfer.Cuts.restricted,
    ``RankCompetition.NR01.Transfer.Cuts.seven_split,
    ``RankCompetition.NR01.Transfer.Cuts.rank_three,
    ``RankCompetition.NR01.Transfer.Cuts.rank_seven,
    ``RankCompetition.NR01.Transfer.Cuts.meet_most,
    ``RankCompetition.NR01.Transfer.Cuts.absent_sum,
    ``RankCompetition.NR01.Transfer.Cuts.rank_upper,
    ``RankCompetition.NR01.Transfer.Cuts.rank_formula]),
  (``RankCompetition.NR01.Odd.lower_from_74, [
    ``RankCompetition.NR01.Odd.Cubic.margin_bound,
    ``RankCompetition.NR01.Odd.Cubic.eleven_margin,
    ``RankCompetition.NR01.Odd.Cubic.asymmetric,
    ``RankCompetition.NR01.Odd.Cubic.Perimeter.large,
    ``RankCompetition.NR01.Odd.Cubic.split_count]),
  (``RankCompetition.NR01.Odd.bounds_74, [
    ``RankCompetition.NR01.Odd.lower_74,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Odd.lower_from_109, [
    ``RankCompetition.NR01.Odd.Cubic.margin_bound,
    ``RankCompetition.NR01.Odd.Cubic.twelve_margin,
    ``RankCompetition.NR01.Odd.Cubic.asymmetric,
    ``RankCompetition.NR01.Odd.Cubic.Perimeter.large,
    ``RankCompetition.NR01.Odd.Cubic.split_count]),
  (``RankCompetition.NR01.Odd.bounds_109, [
    ``RankCompetition.NR01.Odd.lower_109,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Refined.separation, [
    ``RankCompetition.NR01.Refined.eventual_gap,
    ``RankCompetition.NR01.Refined.gap,
    ``RankCompetition.NR01.Refined.ordinary_lower,
    ``RankCompetition.NR01.Refined.power_bound,
    ``RankCompetition.NR01.Refined.explicit_upper,
    ``RankCompetition.NR01.Refined.block_48,
    ``RankCompetition.NR01.Refined.binary_bound,
    ``RankCompetition.NR01.Refined.bound,
    ``RankCompetition.NR01.Refined.upper_of_double,
    ``RankCompetition.NR01.Refined.Double.covers,
    ``RankCompetition.NR01.Refined.grid_double,
    ``RankCompetition.NR01.Refined.grid_valid,
    ``RankCompetition.NR01.Refined.Gray.stationary,
    ``RankCompetition.NR01.Refined.Gray.recover,
    ``RankCompetition.NR01.Refined.gray,
    ``RankCompetition.NR01.Refined.move,
    ``RankCompetition.NR01.Refined.symbols,
    ``RankCompetition.NR01.Refined.separated,
    ``RankCompetition.NR01.Refined.screen,
    ``RankCompetition.NR01.Transfer.Fibers.golden_space,
    ``RankCompetition.NR01.Odd.Pair.count_le,
    ``RankCompetition.NR01.upper,
    ``RankCompetition.NR01.zero_iff]),
  (``RankCompetition.NR01.Refined.lower, [
    ``RankCompetition.NR01.Refined.attained,
    ``RankCompetition.NR01.Refined.singleton_cover,
    ``RankCompetition.NR01.sepRow]),
  (``RankCompetition.NR01.Refined.wide_gap, [
    ``RankCompetition.NR01.Refined.ordinary_lower,
    ``RankCompetition.NR01.Refined.sharp_scale,
    ``RankCompetition.NR01.Refined.Guard.tail,
    ``RankCompetition.NR01.Refined.Guard.cost,
    ``RankCompetition.NR01.Refined.Guard.alternative,
    ``RankCompetition.NR01.Refined.Guard.recover,
    ``RankCompetition.NR01.Refined.Guard.one_step,
    ``RankCompetition.NR01.Refined.Guard.chart_valid,
    ``RankCompetition.NR01.Refined.Guard.chart_double,
    ``RankCompetition.NR01.Refined.Guard.far,
    ``RankCompetition.NR01.Refined.Guard.number,
    ``RankCompetition.NR01.Refined.Guard.size_control,
    ``RankCompetition.NR01.Refined.Guard.square,
    ``RankCompetition.NR01.Refined.central,
    ``RankCompetition.NR01.Refined.symbols,
    ``RankCompetition.NR01.Refined.separated,
    ``RankCompetition.NR01.Refined.Double.covers]),
  (``RankCompetition.NR01.Refined.ratio_one, [
    ``RankCompetition.NR01.Refined.sharp_scale,
    ``RankCompetition.NR01.Refined.second_order,
    ``RankCompetition.NR01.Refined.ratio_small,
    ``RankCompetition.NR01.Refined.ratio_ceil,
    ``RankCompetition.NR01.Refined.lower,
    ``RankCompetition.NR01.Refined.Guard.cost,
    ``RankCompetition.NR01.Refined.Guard.chart_double]),
  (``RankCompetition.NR01.Odd.lower_from_108, [
    ``RankCompetition.NR01.Odd.lower_from_109,
    ``RankCompetition.NR01.Odd.lower_108]),
  (``RankCompetition.NR01.Odd.lower_108, [
    ``RankCompetition.NR01.Odd.Cubic.impossible_108,
    ``RankCompetition.NR01.Odd.Cubic.combined_cost,
    ``RankCompetition.NR01.Odd.Cubic.Capacity.supply,
    ``RankCompetition.NR01.Odd.Cubic.Perimeter.patch_count]),
  (``RankCompetition.NR01.Odd.bounds_108, [
    ``RankCompetition.NR01.Odd.lower_108,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Transfer.Wedge.forced_overlap, [
    ``RankCompetition.NR01.Transfer.Wedge.sparse_lower,
    ``RankCompetition.NR01.Transfer.Wedge.pressure,
    ``RankCompetition.NR01.Transfer.Wedge.return_count,
    ``RankCompetition.NR01.Transfer.Wedge.beginnings_cover,
    ``RankCompetition.NR01.Transfer.Wedge.gap,
    ``RankCompetition.NR01.Transfer.Wedge.reduce_turn,
    ``RankCompetition.NR01.Transfer.Wedge.test_order]),
  (``RankCompetition.NR01.Transfer.Wedge.two_slots, [
    ``RankCompetition.NR01.Transfer.Wedge.agreement_iff,
    ``RankCompetition.NR01.Transfer.Wedge.reproduce,
    ``RankCompetition.NR01.Transfer.Wedge.incident_products]),
  (``RankCompetition.NR01.Refined.distinct_gap, [
    ``RankCompetition.NR01.Refined.distinct,
    ``RankCompetition.NR01.Refined.wide_gap,
    ``RankCompetition.NR01.Refined.cut_valid,
    ``RankCompetition.NR01.Refined.cut_lt,
    ``RankCompetition.NR01.Refined.active,
    ``RankCompetition.NR01.Refined.shrink]),
  (``RankCompetition.NR01.Transfer.exact_joint, [
    ``RankCompetition.NR01.Transfer.Hollow.lower,
    ``RankCompetition.NR01.Transfer.signed_joint,
    ``RankCompetition.NR01.Transfer.signed_upper]),
  (``RankCompetition.NR01.Transfer.exact_signed, [
    ``RankCompetition.NR01.Transfer.lower_signed_distance,
    ``RankCompetition.NR01.Transfer.signed_upper]),
  (``RankCompetition.NR01.Transfer.signed_transition, [
    ``RankCompetition.NR01.Transfer.Hollow.linear,
    ``RankCompetition.NR01.Transfer.pair_hollow]),
  (``RankCompetition.NR01.Transfer.necessary_joint, [
    ``RankCompetition.NR01.Transfer.Hollow.lower,
    ``RankCompetition.NR01.Transfer.pair_hollow]),
  (``RankCompetition.NR01.Transfer.OddPower.minor_ne, [
    ``RankCompetition.NR01.Transfer.OddPower.product_transfer,
    ``RankCompetition.NR01.Transfer.OddPower.alternatives,
    ``RankCompetition.NR01.Transfer.OddPower.unique_phase]),
  (``RankCompetition.NR01.Transfer.OddPower.product_transfer, [
    ``RankCompetition.NR01.Transfer.OddPower.conjugate,
    ``RankCompetition.NR01.Transfer.OddPower.slack_polynomial]),
  (``RankCompetition.TR05.three_even, [
    ``RankCompetition.TR05.three_planes]),
  (``RankCompetition.TR05.three_planes, [
    ``RankCompetition.TR05.from_mixed,
    ``RankCompetition.TR05.Twin.fitted,
    ``RankCompetition.TR05.Twin.transport,
    ``RankCompetition.TR05.Twin.Plan.generic_block,
    ``RankCompetition.TR05.Twin.Plan.combine,
    ``RankCompetition.TR05.Twin.Frame.general,
    ``RankCompetition.TR05.Twin.Frame.trial,
    ``RankCompetition.TR05.Twin.Frame.pack,
    ``RankCompetition.TR05.Twin.Frame.cross,
    ``RankCompetition.TR05.Twin.wide_entry,
    ``RankCompetition.TR05.Twin.transfer,
    ``RankCompetition.TR05.Group.general_injective,
    ``StructureCompetition.RealProjection.coordinate_iff,
    ``RankCompetition.TR05.Confluence.one_pair,
    ``RankCompetition.TR05.Pair.infinite_of_test]),
  (``RankCompetition.NR01.Transfer.OddPower.three_perm, [
    ``RankCompetition.NR01.Transfer.OddPower.two_perm,
    ``RankCompetition.NR01.Transfer.OddPower.Triple.match_first]),
  (``RankCompetition.NR01.Transfer.Diagonals.singles_bound, [
    ``RankCompetition.NR01.Transfer.Diagonals.tight_bound,
    ``RankCompetition.NR01.Transfer.Diagonals.covered]),
  (``RankCompetition.NR01.Transfer.Diagonals.odd_no_rectangle, [
    ``RankCompetition.NR01.Transfer.OddPower.minor_ne]),
  (``RankCompetition.NR01.Transfer.Arc.tight_cycle, [
    ``RankCompetition.NR01.Transfer.OddPower.product_transfer,
    ``RankCompetition.NR01.Transfer.Arc.closing]),
  (``RankCompetition.TR05.first_split, [
    ``RankCompetition.TR05.from_mixed,
    ``RankCompetition.TR05.Bundles.automatic,
    ``RankCompetition.TR05.Bundles.iterate,
    ``RankCompetition.TR05.Bundles.strip_budget,
    ``RankCompetition.TR05.Bundles.end_three,
    ``RankCompetition.TR05.Bundles.bottom_slots,
    ``RankCompetition.TR05.Bundles.group_fit,
    ``RankCompetition.TR05.Twin.fitted,
    ``RankCompetition.TR05.Confluence.Band.balanced,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``StructureCompetition.RealProjection.coordinate_iff]),
  (``RankCompetition.TR05.room_split, [
    ``RankCompetition.TR05.first_split,
    ``RankCompetition.TR05.Bundles.four_axis,
    ``RankCompetition.TR05.Bundles.initial_three,
    ``RankCompetition.TR05.Bundles.plane_round,
    ``RankCompetition.TR05.Bundles.pay_of_room]),
  (``RankCompetition.TR05.narrow_exception, [
    ``RankCompetition.TR05.first_split,
    ``RankCompetition.TR05.room_split,
    ``RankCompetition.TR05.Bundles.pay_of_gap]),
  (``RankCompetition.NR01.Transfer.Arc.edge_bound, [
    ``RankCompetition.NR01.Transfer.Arc.Core.bound,
    ``RankCompetition.NR01.Transfer.Arc.Band.empty_arc]),
  (``RankCompetition.NR01.Transfer.Arc.singleton_bound, [
    ``RankCompetition.NR01.Transfer.Arc.transitions,
    ``RankCompetition.NR01.Transfer.Arc.edge_bound]),
  (``RankCompetition.NR01.Transfer.Arc.separated, [
    ``RankCompetition.NR01.Transfer.Arc.spanned.raise]),
  (``RankCompetition.NR01.Transfer.OddPower.disconnected, [
    ``RankCompetition.NR01.Transfer.OddPower.Linked.negative,
    ``RankCompetition.NR01.Transfer.OddPower.diametric_neg]),
  (``RankCompetition.NR01.Transfer.Scale.shorter, [
    ``RankCompetition.NR01.Transfer.Scale.disconnected,
    ``RankCompetition.NR01.Transfer.Scale.entry]),
  (``RankCompetition.NR01.Transfer.Scale.Entries.two, [
    ``RankCompetition.NR01.Transfer.Scale.Defined.total]),
  (``RankCompetition.NR01.Transfer.Scale.necessary, [
    ``RankCompetition.NR01.Transfer.Scale.private_row,
    ``RankCompetition.NR01.Transfer.Scale.automorphism,
    ``RankCompetition.NR01.Transfer.Scale.linear_field,
    ``RankCompetition.NR01.Transfer.Incidence.count,
    ``RankCompetition.NR01.Transfer.Scale.Compatible.signable]),
  (``RankCompetition.TR05.one_unbounded, [
    ``RankCompetition.TR05.fan_height,
    ``RankCompetition.TR05.first_split,
    ``RankCompetition.TR05.Fan.Tags.separate,
    ``RankCompetition.TR05.Fan.Packing.batches,
    ``RankCompetition.TR05.Fan.Net.total,
    ``RankCompetition.TR05.Fan.Vertices.Pair.recover,
    ``RankCompetition.TR05.Fan.Decode.possible,
    ``RankCompetition.TR05.Fan.collect,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``StructureCompetition.RealProjection.coordinate_iff]),
  (``RankCompetition.TR05.fan_axis, [
    ``RankCompetition.TR05.Pair.Block.test_fan,
    ``RankCompetition.TR05.Fan.Possible.detect,
    ``RankCompetition.TR05.Fan.spark,
    ``RankCompetition.TR05.Fan.Vertices.tie]),
  (``RankCompetition.NR01.Odd.exact_29, [
    ``RankCompetition.NR01.Odd.Pair.nine_two,
    ``RankCompetition.NR01.Odd.Pair.nine_normal,
    ``RankCompetition.NR01.Odd.Slice.NineSlice.no_block,
    ``RankCompetition.NR01.Odd.Slice.Packet.nineFrame,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.TR05.one_free, [
    ``RankCompetition.TR05.Fan.Robust.separate,
    ``RankCompetition.TR05.Fan.binary_bound,
    ``RankCompetition.TR05.Fan.Packing.batches,
    ``RankCompetition.TR05.Pair.infinite_of_test]),
  (``RankCompetition.TR05.fan_ratio, [
    ``RankCompetition.TR05.Fan.Robust.separate,
    ``RankCompetition.TR05.Fan.Alphabet.rs,
    ``RankCompetition.TR05.Fan.Alphabet.stretch,
    ``StructureCompetition.RealProjection.coordinate_iff]),
  (``RankCompetition.TR05.fan_prime, [
    ``RankCompetition.TR05.Fan.Alphabet.rs,
    ``RankCompetition.TR05.Fan.Alphabet.install]),
  (``RankCompetition.NR01.Odd.exact_30, [
    ``RankCompetition.NR01.Odd.Thirty.no_width_nine,
    ``RankCompetition.NR01.Odd.Thirty.impossible,
    ``RankCompetition.NR01.Odd.Thirty.growing,
    ``RankCompetition.NR01.Odd.Thirty.Block.no_touch,
    ``RankCompetition.NR01.Odd.Thirty.Block.no_tail,
    ``RankCompetition.NR01.Odd.Thirty.no_joint,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Gale.of_four, [
    ``RankCompetition.NR01.Gale.Chart.report,
    ``RankCompetition.NR01.Gale.Chart.spoke,
    ``RankCompetition.NR01.Gale.chart_exists,
    ``RankCompetition.NR01.Gale.Chart.cut_separates,
    ``RankCompetition.NR01.Gale.Descends.mem,
    ``RankCompetition.NR01.Gale.coordinate_live,
    ``RankCompetition.NR01.Gale.signal_ne,
    ``RankCompetition.NR01.Transfer.AffineWave.no_alternate,
    ``RankCompetition.NR01.Transfer.Incidence.room_bound]),
  (``RankCompetition.NR01.Gale.finish_roots, [
    ``RankCompetition.NR01.Gale.exclude,
    ``RankCompetition.NR01.Gale.tree_sound,
    ``RankCompetition.NR01.Gale.Ready.solved,
    ``RankCompetition.NR01.Gale.Follows.trimmed,
    ``RankCompetition.NR01.Gale.Follows.survives,
    ``RankCompetition.NR01.Gale.Follows.next,
    ``RankCompetition.NR01.Gale.grid_eq,
    ``RankCompetition.NR01.Gale.Bits.includes]),
  (``RankCompetition.NR01.Gale.valid_cut, [
    ``RankCompetition.NR01.Gale.check_ok,
    ``RankCompetition.NR01.Gale.belongs_sound]),
  (``RankCompetition.NR01.Gale.last_tape, [
    ``RankCompetition.NR01.Gale.reading_iff,
    ``RankCompetition.NR01.Gale.forbidden_clear]),
  (``RankCompetition.NR01.Gale.real_factors, [
    ``RankCompetition.NR01.Gale.balanced,
    ``RankCompetition.NR01.Gale.of_four,
    ``RankCompetition.NR01.Gale.impossible,
    ``RankCompetition.NR01.Odd.Pair.dimension_sum,
    ``RankCompetition.NR01.Odd.Pair.of_factors]),
  (``RankCompetition.NR01.Gale.impossible, [
    ``RankCompetition.NR01.Gale.classify,
    ``RankCompetition.NR01.Gale.Classify.verified,
    ``RankCompetition.NR01.Gale.Classify.enough_spokes,
    ``RankCompetition.NR01.Gale.excluded,
    ``RankCompetition.NR01.Gale.Pattern.chain,
    ``RankCompetition.NR01.Gale.finish_roots,
    ``RankCompetition.NR01.Gale.Run00.closed,
    ``RankCompetition.NR01.Gale.Run01.closed,
    ``RankCompetition.NR01.Gale.Run02.closed,
    ``RankCompetition.NR01.Gale.Run03.closed,
    ``RankCompetition.NR01.Gale.Run04.closed,
    ``RankCompetition.NR01.Gale.Run05.closed,
    ``RankCompetition.NR01.Gale.Run06.closed,
    ``RankCompetition.NR01.Gale.Run07.closed,
    ``RankCompetition.NR01.Gale.Run08.closed,
    ``RankCompetition.NR01.Gale.Run09.closed,
    ``RankCompetition.NR01.Gale.Run10.closed,
    ``RankCompetition.NR01.Gale.Run11.closed,
    ``RankCompetition.NR01.Gale.Run12.closed,
    ``RankCompetition.NR01.Gale.Run13.closed,
    ``RankCompetition.NR01.Gale.Run14.closed,
    ``RankCompetition.NR01.Gale.Run15.closed,
    ``RankCompetition.NR01.Gale.Run16.closed,
    ``RankCompetition.NR01.Gale.Run17.closed,
    ``RankCompetition.NR01.Gale.Run18.closed,
    ``RankCompetition.NR01.Gale.Run19.closed,
    ``RankCompetition.NR01.Gale.Run20.closed,
    ``RankCompetition.NR01.Gale.Run21.closed,
    ``RankCompetition.NR01.Gale.Run22.closed,
    ``RankCompetition.NR01.Gale.Run23.closed,
    ``RankCompetition.NR01.Gale.Run24.closed,
    ``RankCompetition.NR01.Gale.Run25.closed,
    ``RankCompetition.NR01.Gale.Run26.closed,
    ``RankCompetition.NR01.Gale.Run27.closed,
    ``RankCompetition.NR01.Gale.Run28.closed,
    ``RankCompetition.NR01.Gale.Run29.closed,
    ``RankCompetition.NR01.Gale.Run30.closed,
    ``RankCompetition.NR01.Gale.Run31.closed]),
  (``RankCompetition.NR01.Odd.Nine.full_roster, [
    ``RankCompetition.NR01.Odd.Nine.listed_of_sweep,
    ``RankCompetition.NR01.Odd.Nine.ranked,
    ``RankCompetition.NR01.Odd.Nine.Regular.recover,
    ``RankCompetition.NR01.Odd.Nine.Regular.top_parity,
    ``RankCompetition.NR01.Odd.Nine.Run0.done,
    ``RankCompetition.NR01.Odd.Nine.Run1.done]),
  (``RankCompetition.NR01.Odd.Nine.generic_relabel, [
    ``RankCompetition.NR01.Odd.Nine.generic_roster,
    ``RankCompetition.NR01.Odd.Nine.full_roster,
    ``RankCompetition.NR01.Odd.Nine.short_sweep,
    ``RankCompetition.NR01.Odd.Nine.short_ranked,
    ``RankCompetition.NR01.Odd.Nine.short_projected,
    ``RankCompetition.NR01.Odd.Nine.all_short,
    ``RankCompetition.NR01.Odd.Nine.Short42.done,
    ``RankCompetition.NR01.Odd.Nine.limited]),
  (``RankCompetition.NR01.Gale.Flag.model, [
    ``RankCompetition.NR01.Gale.balanced,
    ``RankCompetition.NR01.Gale.Flag.eventual_marks,
    ``RankCompetition.NR01.Gale.Flag.minimize,
    ``RankCompetition.NR01.Gale.Flag.perturb,
    ``RankCompetition.NR01.Gale.Flag.frequent_limit,
    ``RankCompetition.NR01.Gale.Flag.separated,
    ``RankCompetition.NR01.Gale.Flag.ray_eq]),
  (``RankCompetition.NR01.Gale.Flag.cycle, [
    ``RankCompetition.NR01.Gale.Flag.table,
    ``RankCompetition.NR01.Gale.Flag.Diagram.loops,
    ``RankCompetition.NR01.Gale.Flag.Diagram.Loop.strict]),
  (``RankCompetition.NR01.Odd.Nine.generic_index, [
    ``RankCompetition.NR01.Odd.Nine.generic_relabel,
    ``RankCompetition.NR01.Odd.Nine.exists_row,
    ``RankCompetition.NR01.Odd.Nine.Represents.index]),
  (``RankCompetition.NR01.Odd.Nine.pair_index, [
    ``RankCompetition.NR01.Odd.Nine.generic_index,
    ``RankCompetition.NR01.Odd.Nine.support_move]),
  (``RankCompetition.NR01.Gale.Flag.Cycle.forbids, [
    ``RankCompetition.NR01.Gale.Flag.Cycle.chord_four,
    ``RankCompetition.NR01.Gale.Flag.Cycle.chord_side,
    ``RankCompetition.NR01.Gale.Flag.Stripe.no_alternation,
    ``RankCompetition.NR01.Gale.Flag.Stripe.exhausts,
    ``RankCompetition.NR01.Gale.Flag.plane_rank,
    ``RankCompetition.NR01.Gale.Flag.small_annihilator]),
  (``RankCompetition.NR01.Odd.Nine.signed_cuts, [
    ``RankCompetition.NR01.Odd.Nine.signed_cuts_of_positive,
    ``RankCompetition.NR01.Odd.Nine.signed_cuts_of_occurs,
    ``RankCompetition.NR01.Odd.Nine.Signs.witness,
    ``RankCompetition.NR01.Odd.Nine.Signs.Batch.finish,
    ``RankCompetition.NR01.Odd.Nine.Signs.all_batches])]

private def expected2 : List (Name × List Name) := [
  (``RankCompetition.NR01.Odd.Nine.moves_complete, [
    ``RankCompetition.NR01.Odd.Nine.moves_iff,
    ``RankCompetition.NR01.Odd.Nine.MoveOps.order,
    ``RankCompetition.NR01.Odd.Nine.MoveOps.correct]),
  (``RankCompetition.NR01.Odd.Nine.event_bits, [
    ``RankCompetition.NR01.Odd.Nine.CutOps.pair_event,
    ``RankCompetition.NR01.Odd.Nine.CutOps.columns,
    ``RankCompetition.NR01.Odd.Nine.CutOps.correct]),
  (``RankCompetition.NR01.Gale.Sweep.certified, [
    ``RankCompetition.NR01.Gale.Sweep.verified,
    ``RankCompetition.NR01.Gale.Sweep.sound,
    ``RankCompetition.NR01.Gale.Sweep.descend,
    ``RankCompetition.NR01.Gale.Sweep.miss_pivot,
    ``RankCompetition.NR01.Gale.Sweep.reverse_pair,
    ``RankCompetition.NR01.Gale.Sweep.AtStep.reject,
    ``RankCompetition.NR01.Gale.Sweep.AtStep.closing,
    ``RankCompetition.NR01.Gale.Sweep.AtStep.branch,
    ``RankCompetition.NR01.Gale.Sweep.live_preserved,
    ``RankCompetition.NR01.Gale.Sweep.Tracks.keep,
    ``RankCompetition.NR01.Gale.Sweep.Prefix.finish,
    ``RankCompetition.NR01.Gale.Sweep.none_listed]),
  (``RankCompetition.NR01.Gale.Sweep.Raw.finish, [
    ``RankCompetition.NR01.Gale.Sweep.Raw.chain_mono,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Ready.solved,
    ``RankCompetition.NR01.Gale.Sweep.Raw.matchesState_eq]),
  (``RankCompetition.NR01.Gale.Sweep.ten_exact, [
    ``RankCompetition.NR01.Gale.Sweep.ten_lower,
    ``RankCompetition.NR01.Gale.Sweep.ten_prediction,
    ``RankCompetition.NR01.upper,
    ``RankCompetition.NR01.Gale.Sweep.no_nine,
    ``RankCompetition.NR01.Gale.Sweep.routes]),
  (``RankCompetition.NR01.Gale.Sweep.routes, [
    ``RankCompetition.NR01.Gale.Flag.model,
    ``RankCompetition.NR01.Gale.Flag.cycle,
    ``RankCompetition.NR01.Gale.Sweep.Geometry.Chart.route,
    ``RankCompetition.NR01.Gale.Sweep.Geometry.Chart.path_rotate,
    ``RankCompetition.NR01.Gale.Sweep.Geometry.Chart.path_reverse,
    ``RankCompetition.NR01.Gale.Sweep.Geometry.chart_exists,
    ``RankCompetition.NR01.Gale.Sweep.Geometry.Chart.no_four,
    ``RankCompetition.NR01.Gale.Sweep.Geometry.Chart.step,
    ``RankCompetition.NR01.Gale.Sweep.Geometry.Chart.terminal_word,
    ``RankCompetition.NR01.Odd.Nine.generic_index,
    ``RankCompetition.NR01.Odd.Nine.moves_complete,
    ``RankCompetition.NR01.Odd.Nine.event_bits,
    ``RankCompetition.NR01.Odd.Nine.signed_cuts,
    ``RankCompetition.NR01.Gale.Flag.Cycle.forbids,
    ``RankCompetition.NR01.Gale.Flag.terminal,
    ``RankCompetition.NR01.Gale.Flag.terminal_marks,
    ``RankCompetition.NR01.Gale.Flag.Minor.sound]),
  (``RankCompetition.NR01.Gale.Flag.Picture.row_index, [
    ``RankCompetition.NR01.Gale.Flag.Picture.dual_code,
    ``RankCompetition.NR01.Odd.Nine.generic_index]),
  (``RankCompetition.NR01.Gale.Sweep.interval228, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case228.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case229.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case230.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case231.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case232.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case233.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case234.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case235.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case236.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case237.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case238.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case239.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval240, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case240.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case241.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case242.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case243.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case244.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case245.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case246.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case247.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case248.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case249.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case250.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case251.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval252, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case252.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case253.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case254.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case255.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case256.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case257.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case258.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case259.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case260.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case261.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case262.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case263.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval264, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case264.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case265.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case266.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case267.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case268.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case269.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case270.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case271.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case272.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case273.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case274.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case275.closed]),
  (``RankCompetition.TR05.presentation_iff, [
    ``RankCompetition.TR05.one_region,
    ``RankCompetition.Transport.fixed_component,
    ``RankCompetition.Transport.persists,
    ``RankCompetition.Transport.trapped,
    ``RankCompetition.Transport.cover,
    ``RankCompetition.Transport.passes,
    ``RankCompetition.Transport.pulls_dense,
    ``RankCompetition.Transport.some_portion,
    ``StructureCompetition.robustComponent_maps_into_stableCore,
    ``StructureCompetition.robustLocus_subset_stableCore,
    ``StructureCompetition.SemiGeometry.diagram_comp,
    ``StructureCompetition.SemiGeometry.dense_robust]),
  (``RankCompetition.TR05.four_persistent, [
    ``RankCompetition.TR05.persists_of_infinite,
    ``RankCompetition.TR05.presentation_iff,
    ``RankCompetition.TR05.four_all]),
  (``RankCompetition.TR05.one_free_persistent, [
    ``RankCompetition.TR05.persists_of_infinite,
    ``RankCompetition.TR05.one_free]),
  (``RankCompetition.NR01.Shared.original_iff, [
    ``RankCompetition.NR01.Shared.connected_iff,
    ``RankCompetition.NR01.Shared.one_connected,
    ``RankCompetition.NR01.Shared.convex_good,
    ``RankCompetition.NR01.Shared.isolate,
    ``RankCompetition.NR01.Shared.same_pattern,
    ``RankCompetition.NR01.Shared.selects,
    ``RankCompetition.NR01.Shared.one_side,
    ``RankCompetition.NR01.unrestricted_error,
    ``RankCompetition.NR01.buffer_positive]),
  (``RankCompetition.NR01.Shared.uniform_of_separated, [
    ``RankCompetition.NR01.Shared.uniform_of_exact,
    ``RankCompetition.NR01.Shared.connected_iff,
    ``RankCompetition.NR01.Shared.stable_cost,
    ``RankCompetition.NR01.Shared.one_permutation,
    ``RankCompetition.NR01.Shared.all_models,
    ``RankCompetition.NR01.Shared.same_model,
    ``RankCompetition.NR01.Shared.adaptive_close,
    ``RankCompetition.NR01.Shared.moved,
    ``RankCompetition.NR01.Shared.uses_semi,
    ``RankCompetition.NR01.Shared.reachable,
    ``StructureCompetition.W_perturbation_bound,
    ``StructureCompetition.theorem1_simultaneous_minimum,
    ``StructureCompetition.SemiGeometry.presentation_adaptive,
    ``StructureCompetition.SemiGeometry.presentation_lower,
    ``RankCompetition.NR01.cover_predecessor]),
  (``RankCompetition.NR01.Shared.eleven_gap, [
    ``RankCompetition.NR01.Shared.uniform_two_less,
    ``RankCompetition.NR01.Shared.uniform_of_separated,
    ``RankCompetition.NR01.eleven_prediction,
    ``RankCompetition.NR01.cover_two_less]),
  (``RankCompetition.NR01.Gale.Sweep.interval156, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case156.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case157.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case158.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case159.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case160.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case161.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case162.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case163.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case164.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case165.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case166.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case167.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval168, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case168.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case169.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case170.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case171.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case172.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case173.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case174.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case175.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case176.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case177.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case178.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case179.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval180, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case180.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case181.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case182.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case183.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case184.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case185.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case186.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case187.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case188.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case189.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case190.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case191.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval192, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case192.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case193.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case194.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case195.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case196.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case197.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case198.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case199.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case200.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case201.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case202.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case203.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval204, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case204.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case205.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case206.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case207.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case208.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case209.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case210.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case211.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case212.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case213.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case214.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case215.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval216, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case216.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case217.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case218.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case219.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case220.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case221.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case222.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case223.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case224.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case225.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case226.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case227.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.reduce39, [
    ``RankCompetition.NR01.Odd.Ten.scene,
    ``RankCompetition.NR01.Odd.Ten.capped,
    ``RankCompetition.NR01.Odd.Ten.large,
    ``RankCompetition.NR01.Odd.Ten.Verify.frame,
    ``RankCompetition.NR01.Odd.Ten.Scene.rules39]),
  (``RankCompetition.NR01.Odd.Ten.Scene.rules39, [
    ``RankCompetition.NR01.Odd.Ten.Scene.clean_rule,
    ``RankCompetition.NR01.Odd.Ten.Scene.single_rule,
    ``RankCompetition.NR01.Odd.Ten.Scene.no_odd_tetra,
    ``RankCompetition.NR01.Odd.Ten.Scene.side_partner,
    ``RankCompetition.NR01.Odd.Ten.Scene.small_facet,
    ``RankCompetition.NR01.Odd.Ten.Scene.axis,
    ``RankCompetition.NR01.Odd.Ten.Scene.pivot_unique]),
  (``RankCompetition.NR01.Odd.Ten.capped, [
    ``RankCompetition.NR01.Odd.Ten.cap,
    ``RankCompetition.NR01.Odd.Ten.CapGeometry.Deletion.sharp,
    ``RankCompetition.NR01.Odd.Ten.CapGeometry.Deletion.swept,
    ``RankCompetition.NR01.Odd.Ten.CapGeometry.Deletion.Roster.reconstruction,
    ``RankCompetition.NR01.Odd.Ten.CapGeometry.Input.delete,
    ``RankCompetition.NR01.Odd.Ten.counts]),
  (``RankCompetition.NR01.Odd.Ten.Verify.reduce40_angles, [
    ``RankCompetition.NR01.Odd.Ten.capped,
    ``RankCompetition.NR01.Odd.Ten.scene,
    ``RankCompetition.NR01.Odd.Ten.large,
    ``RankCompetition.NR01.Odd.Ten.Scene.rules40,
    ``RankCompetition.NR01.Odd.Ten.Scene.evidence,
    ``RankCompetition.NR01.Odd.Ten.Scene.partial_cell,
    ``RankCompetition.NR01.Odd.Ten.Scene.layout_triple,
    ``RankCompetition.NR01.Odd.Ten.Scene.closed_chart,
    ``RankCompetition.NR01.Odd.Ten.Scene.open_chart]),
  (``RankCompetition.NR01.Odd.Ten.Verify.reduce40, [
    ``RankCompetition.NR01.Odd.Ten.capped,
    ``RankCompetition.NR01.Odd.Ten.scene,
    ``RankCompetition.NR01.Odd.Ten.large,
    ``RankCompetition.NR01.Odd.Ten.Scene.basic40,
    ``RankCompetition.NR01.Odd.Ten.Scene.contact_four,
    ``RankCompetition.NR01.Odd.Ten.Scene.fortieth_tetra,
    ``RankCompetition.NR01.Odd.Ten.Scene.no_overlap]),
  (``RankCompetition.NR01.Odd.Ten.Verify.from39, [
    ``RankCompetition.NR01.Odd.Ten.Verify.bit_witness,
    ``RankCompetition.NR01.Odd.Ten.Verify.joint_excludes,
    ``RankCompetition.NR01.Odd.Ten.Verify.danger,
    ``RankCompetition.NR01.Odd.Ten.Verify.same_bit,
    ``RankCompetition.NR01.Odd.Ten.Verify.flat_exit,
    ``RankCompetition.NR01.Odd.Ten.Verify.see_iff,
    ``RankCompetition.NR01.Odd.Ten.Verify.unsafe_pair,
    ``RankCompetition.NR01.Odd.Ten.Verify.bitrow_of_mem]),
  (``RankCompetition.NR01.Odd.Ten.Verify.from40, [
    ``RankCompetition.NR01.Odd.Ten.Verify.bit_witness,
    ``RankCompetition.NR01.Odd.Ten.Verify.conflict_excludes,
    ``RankCompetition.NR01.Odd.Ten.Verify.meeting,
    ``RankCompetition.NR01.Odd.Ten.Verify.see_iff]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks, [
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone000, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check000_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check000_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check001_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check001_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check002_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check002_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check003_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check003_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check004_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check004_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check005_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check005_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check006_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check006_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check007_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check007_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check008_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check008_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check009_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check009_40]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span000.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support000.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support001.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support002.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support003.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support004.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support005.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support006.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support007.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support008.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support009.checked]),
  (``RankCompetition.NR01.Odd.Ten.candidates_of_certified, [
    ``RankCompetition.NR01.Odd.Ten.Fast.certified_cap,
    ``RankCompetition.NR01.Odd.Ten.Fast.Verified.reach,
    ``RankCompetition.NR01.Odd.Ten.Fast.Verified.peeling,
    ``RankCompetition.NR01.Odd.Ten.Peel.canonical,
    ``RankCompetition.NR01.Odd.Ten.Fast.send_mem,
    ``RankCompetition.NR01.Odd.Ten.Fast.compress_iff,
    ``RankCompetition.NR01.Odd.Ten.Fast.move_carries]),
  (``RankCompetition.NR01.Odd.Ten.Verify.remain39, [
    ``RankCompetition.NR01.Odd.Ten.candidates_of_certified,
    ``RankCompetition.NR01.Odd.Ten.Scene.rules39,
    ``RankCompetition.NR01.Odd.Ten.large,
    ``RankCompetition.NR01.Odd.Ten.Verify.frame]),
  (``RankCompetition.NR01.Odd.Ten.Verify.remain40, [
    ``RankCompetition.NR01.Odd.Ten.candidates_of_certified,
    ``RankCompetition.NR01.Odd.Ten.Scene.rules40,
    ``RankCompetition.NR01.Odd.Ten.large,
    ``RankCompetition.NR01.Odd.Ten.Verify.frame]),
  (``RankCompetition.NR01.Gale.Sweep.interval000, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case000.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case001.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case002.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case003.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case004.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case005.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case006.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case007.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case008.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case009.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case010.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case011.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval120, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case120.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case121.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case122.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case123.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case124.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case125.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case126.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case127.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case128.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case129.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case130.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case131.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval132, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case132.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case133.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case134.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case135.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case136.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case137.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case138.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case139.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case140.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case141.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case142.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case143.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval144, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case144.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case145.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case146.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case147.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case148.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case149.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case150.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case151.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case152.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case153.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case154.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case155.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone010, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check010_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check010_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check011_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check011_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check012_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check012_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check013_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check013_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check014_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check014_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check015_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check015_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check016_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check016_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check017_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check017_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check018_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check018_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check019_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check019_40]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span010.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support010.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support011.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support012.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support013.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support014.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support015.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support016.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support017.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support018.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support019.checked]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone020, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check020_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check020_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check021_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check021_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check022_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check022_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check023_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check023_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check024_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check024_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check025_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check025_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check026_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check026_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check027_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check027_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check028_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check028_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check029_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check029_40]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span020.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support020.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support021.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support022.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support023.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support024.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support025.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support026.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support027.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support028.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support029.checked]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone030, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check030_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check030_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check031_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check031_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check032_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check032_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check033_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check033_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check034_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check034_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check035_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check035_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check036_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check036_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check037_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check037_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check038_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check038_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check039_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check039_40]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone040, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check040_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check040_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check041_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check041_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check042_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check042_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check043_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check043_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check044_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check044_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check045_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check045_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check046_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check046_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check047_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check047_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check048_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check048_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check049_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check049_40]),
  (``RankCompetition.NR01.Odd.Ten.Forty.wide40, [
    ``RankCompetition.NR01.Odd.Ten.Forty.Wide.no_key,
    ``RankCompetition.NR01.Odd.Ten.Forty.Wide.replayed,
    ``RankCompetition.NR01.Odd.Ten.Forty.small40]),
  (``RankCompetition.NR01.Odd.Ten.Forty.small40, [
    ``RankCompetition.NR01.Odd.Ten.Forty.Check.no_key,
    ``RankCompetition.NR01.Odd.Ten.Forty.Check.replayed,
    ``RankCompetition.NR01.Odd.Ten.Forty.Check.cell_names]),
  (``RankCompetition.NR01.Odd.Ten.ThirtyNine.small39, [
    ``RankCompetition.NR01.Odd.Ten.ThirtyNine.no_single_key,
    ``RankCompetition.NR01.Odd.Ten.ThirtyNine.replayed,
    ``RankCompetition.NR01.Odd.Ten.Forty.Check.cell_names]),
  (``RankCompetition.NR01.Odd.Ten.Verify.table_sound, [
    ``RankCompetition.NR01.Odd.Ten.Verify.event_mem,
    ``RankCompetition.NR01.Odd.Ten.Verify.blocked,
    ``RankCompetition.NR01.Odd.Ten.Verify.block_quad,
    ``RankCompetition.NR01.Odd.Ten.Verify.block_clash,
    ``RankCompetition.NR01.Odd.Ten.Verify.rect_hit,
    ``RankCompetition.NR01.Odd.Ten.Verify.weight_hit,
    ``RankCompetition.NR01.Odd.Ten.Verify.weight_exact,
    ``RankCompetition.NR01.Odd.Ten.Verify.mark_at,
    ``RankCompetition.NR01.Odd.Ten.Verify.tetra_rule]),
  (``RankCompetition.NR01.Odd.Ten.Verify.name_mem, [
    ``RankCompetition.NR01.Odd.Ten.Verify.original_name,
    ``RankCompetition.NR01.Odd.Ten.Verify.add_name,
    ``RankCompetition.NR01.Odd.Ten.Verify.from_row]),
  (``RankCompetition.NR01.Odd.Ten.Verify.row_failure, [
    ``RankCompetition.NR01.Odd.Ten.Verify.row_excluded,
    ``RankCompetition.NR01.Odd.Ten.Verify.needed_hit,
    ``RankCompetition.NR01.Odd.Ten.Verify.base_at,
    ``RankCompetition.NR01.Odd.Ten.Verify.rect_hit]),
  (``RankCompetition.NR01.Gale.Sweep.interval012, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case012.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case013.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case014.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case015.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case016.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case017.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case018.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case019.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case020.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case021.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case022.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case023.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval108, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case108.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case109.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case110.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case111.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case112.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case113.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case114.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case115.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case116.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case117.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case118.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case119.closed]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span030.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support030.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support031.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support032.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support033.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support034.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support035.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support036.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support037.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support038.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support039.checked]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone050, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check050_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check050_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check051_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check051_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check052_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check052_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check053_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check053_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check054_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check054_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check055_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check055_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check056_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check056_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check057_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check057_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check058_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check058_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check059_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check059_40]),
  (``RankCompetition.NR01.Odd.Ten.Verify.ticket_sound, [
    ``RankCompetition.NR01.Odd.Ten.Forty.wide40]),
  (``RankCompetition.NR01.Odd.Ten.Verify.piece_valid, [
    ``RankCompetition.NR01.Odd.Ten.Verify.name_index,
    ``RankCompetition.NR01.Odd.Ten.Verify.sample_for_member,
    ``RankCompetition.NR01.Odd.Ten.Verify.failed_pair,
    ``RankCompetition.NR01.Odd.Ten.Verify.row_failure,
    ``RankCompetition.NR01.Odd.Ten.Verify.table_sound,
    ``RankCompetition.NR01.Odd.Ten.Verify.ticket_sound,
    ``RankCompetition.NR01.Odd.Ten.Verify.exact_entries,
    ``RankCompetition.NR01.Odd.Ten.Verify.see_iff]),
  (``RankCompetition.NR01.Odd.Ten.Verify.CompleteBand.valid, [
    ``RankCompetition.NR01.Odd.Ten.Verify.piece_valid]),
  (``RankCompetition.NR01.Odd.Ten.Verify.impossible40, [
    ``RankCompetition.NR01.Odd.Ten.Verify.remain40,
    ``RankCompetition.NR01.Odd.Ten.Verify.CompleteBand.valid])]

private def expected3 : List (Name × List Name) := [
  (``RankCompetition.NR01.Odd.Ten.Verify.exact40_of_rows, [
    ``RankCompetition.NR01.Odd.Ten.Verify.impossible40,
    ``RankCompetition.NR01.upper,
    ``RankCompetition.NR01.Factors.pad]),
  (``RankCompetition.NR01.Odd.Ten.Verify.from_compact, [
    ``RankCompetition.NR01.Odd.Ten.Verify.reduceRow_eq]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Row003.closed, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Row003.Branch0.okGroups,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row003.Branch0.okTickets,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row003.Branch0.allRows]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone060, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check060_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check060_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check061_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check061_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check062_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check062_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check063_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check063_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check064_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check064_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check065_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check065_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check066_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check066_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check067_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check067_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check068_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check068_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check069_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check069_40]),
  (``RankCompetition.NR01.Gale.Sweep.interval024, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case024.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case025.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case026.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case027.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case028.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case029.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case030.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case031.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case032.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case033.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case034.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case035.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval084, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case084.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case085.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case086.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case087.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case088.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case089.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case090.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case091.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case092.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case093.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case094.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case095.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval096, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case096.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case097.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case098.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case099.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case100.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case101.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case102.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case103.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case104.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case105.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case106.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case107.closed]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span040.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support040.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support041.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support042.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support043.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support044.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support045.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support046.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support047.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support048.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support049.checked]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone070, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check070_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check070_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check071_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check071_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check072_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check072_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check073_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check073_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check074_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check074_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check075_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check075_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check076_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check076_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check077_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check077_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check078_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check078_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check079_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check079_40]),
  (``RankCompetition.NR01.Gale.Small.two_negative, [
    ``RankCompetition.NR01.Gale.Small.three_uses]),
  (``RankCompetition.NR01.Odd.Ten.Verify.impossible39, [
    ``RankCompetition.NR01.Odd.Ten.Verify.remain39,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.complete_excludes,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.charged,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.in_reserve,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.grid_excludes,
    ``RankCompetition.NR01.Odd.Ten.ThirtyNine.small39]),
  (``RankCompetition.NR01.Odd.Ten.Verify.exact39_of_rows, [
    ``RankCompetition.NR01.Odd.Ten.Verify.impossible39,
    ``RankCompetition.NR01.upper,
    ``RankCompetition.NR01.Factors.pad]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan4.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan4.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone080, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check080_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check080_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check081_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check081_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check082_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check082_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check083_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check083_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check084_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check084_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check085_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check085_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check086_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check086_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check087_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check087_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check088_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check088_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check089_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check089_40]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band000, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row000.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row001.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row002.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row003.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row004.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row005.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row006.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row007.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row008.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row009.closed]),
  (``RankCompetition.NR01.Gale.Small.signal_ne, [
    ``RankCompetition.NR01.Gale.Small.two_negative]),
  (``RankCompetition.NR01.Gale.Small.coordinate_live, [
    ``RankCompetition.NR01.Gale.Small.three_uses]),
  (``RankCompetition.NR01.Gale.Small.bound_of_small, [
    ``RankCompetition.NR01.Gale.Small.shorter,
    ``RankCompetition.NR01.Odd.Pair.dimension_sum,
    ``RankCompetition.NR01.Factors.pad]),
  (``RankCompetition.NR01.Gale.Sweep.interval060, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case060.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case061.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case062.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case063.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case064.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case065.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case066.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case067.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case068.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case069.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case070.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case071.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval072, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case072.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case073.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case074.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case075.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case076.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case077.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case078.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case079.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case080.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case081.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case082.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case083.closed]),
  (``RankCompetition.NR01.Gale.Small.complete7, [
    ``RankCompetition.NR01.Gale.Small.chart7,
    ``RankCompetition.NR01.Gale.Small.sweep_at]),
  (``RankCompetition.NR01.Gale.Small.classify, [
    ``RankCompetition.NR01.Gale.Small.enough,
    ``RankCompetition.NR01.Gale.Small.covered]),
  (``RankCompetition.NR01.Gale.Small.of_four, [
    ``RankCompetition.NR01.Gale.Small.coordinate_live,
    ``RankCompetition.NR01.Gale.Small.signal_ne,
    ``RankCompetition.NR01.Gale.Small.chart_exists]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span050.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support050.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support051.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support052.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support053.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support054.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support055.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support056.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support057.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support058.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support059.checked]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone090, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check090_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check090_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check091_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check091_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check092_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check092_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check093_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check093_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check094_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check094_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check095_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check095_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check096_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check096_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check097_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check097_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check098_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check098_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check099_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check099_40]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band010, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row010.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row011.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row012.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row013.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row014.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row015.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row016.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row017.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row018.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row019.closed]),
  (``RankCompetition.NR01.Gale.Sweep.interval048, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case048.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case049.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case050.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case051.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case052.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case053.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case054.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case055.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case056.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case057.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case058.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case059.closed]),
  (``RankCompetition.NR01.Gale.Sweep.all_rosters, [
    ``RankCompetition.NR01.Gale.Sweep.Excluded.join,
    ``RankCompetition.NR01.Gale.Sweep.interval000,
    ``RankCompetition.NR01.Gale.Sweep.interval012,
    ``RankCompetition.NR01.Gale.Sweep.interval024,
    ``RankCompetition.NR01.Gale.Sweep.interval036,
    ``RankCompetition.NR01.Gale.Sweep.interval048,
    ``RankCompetition.NR01.Gale.Sweep.interval060,
    ``RankCompetition.NR01.Gale.Sweep.interval072,
    ``RankCompetition.NR01.Gale.Sweep.interval084,
    ``RankCompetition.NR01.Gale.Sweep.interval096,
    ``RankCompetition.NR01.Gale.Sweep.interval108,
    ``RankCompetition.NR01.Gale.Sweep.interval120,
    ``RankCompetition.NR01.Gale.Sweep.interval132,
    ``RankCompetition.NR01.Gale.Sweep.interval144,
    ``RankCompetition.NR01.Gale.Sweep.interval156,
    ``RankCompetition.NR01.Gale.Sweep.interval168,
    ``RankCompetition.NR01.Gale.Sweep.interval180,
    ``RankCompetition.NR01.Gale.Sweep.interval192,
    ``RankCompetition.NR01.Gale.Sweep.interval204,
    ``RankCompetition.NR01.Gale.Sweep.interval216,
    ``RankCompetition.NR01.Gale.Sweep.interval228,
    ``RankCompetition.NR01.Gale.Sweep.interval240,
    ``RankCompetition.NR01.Gale.Sweep.interval252,
    ``RankCompetition.NR01.Gale.Sweep.interval264]),
  (``RankCompetition.NR01.Gale.Sweep.at_least_ten, [
    ``RankCompetition.NR01.Gale.Sweep.all_rosters,
    ``RankCompetition.NR01.Gale.Sweep.no_nine,
    ``RankCompetition.NR01.Gale.Sweep.ten_lower,
    ``RankCompetition.NR01.Gale.Sweep.routes,
    ``RankCompetition.NR01.Factors.pad]),
  (``RankCompetition.NR01.Gale.Sweep.ten, [
    ``RankCompetition.NR01.Gale.Sweep.all_rosters,
    ``RankCompetition.NR01.Gale.Sweep.ten_exact,
    ``RankCompetition.NR01.Gale.Sweep.no_nine,
    ``RankCompetition.NR01.Gale.Sweep.routes,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Gale.Sweep.predicted, [
    ``RankCompetition.NR01.Gale.Sweep.ten,
    ``RankCompetition.NR01.Gale.Sweep.ten_prediction]),
  (``RankCompetition.NR01.Gale.Sweep.minimum_width_nine, [
    ``RankCompetition.NR01.Gale.Sweep.predicted,
    ``RankCompetition.NR01.two_iff_exact]),
  (``RankCompetition.NR01.Gale.Sweep.stable_eight_vs_nine, [
    ``RankCompetition.NR01.Gale.Sweep.predicted,
    ``RankCompetition.NR01.robust_switch]),
  (``RankCompetition.NR01.Gale.Sweep.ten_gap, [
    ``RankCompetition.NR01.Gale.Sweep.predicted,
    ``RankCompetition.NR01.Shared.uniform_two_less,
    ``RankCompetition.NR01.Shared.uniform_of_separated,
    ``RankCompetition.NR01.Shared.connected_iff,
    ``RankCompetition.NR01.Shared.all_models,
    ``StructureCompetition.theorem1_simultaneous_minimum,
    ``StructureCompetition.W_perturbation_bound]),
  (``RankCompetition.NR01.Gale.Sweep.interval036, [
    ``RankCompetition.NR01.Gale.Sweep.single,
    ``RankCompetition.NR01.Gale.Sweep.certified,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case036.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case037.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case038.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case039.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case040.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case041.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case042.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case043.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case044.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case045.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case046.closed,
    ``RankCompetition.NR01.Gale.Sweep.Raw.Case047.closed]),
  (``RankCompetition.NR01.Public.rank_at_least_ten, [
    ``RankCompetition.NR01.Gale.Sweep.at_least_ten,
    ``RankCompetition.NR01.slack_eq]),
  (``RankCompetition.NR01.Public.rank_twenty_five_to_thirty_two, [
    ``RankCompetition.NR01.Public.rank_at_least_ten,
    ``RankCompetition.NR01.Gale.Sweep.ten,
    ``RankCompetition.NR01.Gale.Sweep.routes,
    ``RankCompetition.NR01.upper,
    ``RankCompetition.NR01.slack_eq]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone100, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check100_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check100_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check101_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check101_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check102_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check102_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check103_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check103_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check104_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check104_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check105_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check105_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check106_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check106_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check107_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check107_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check108_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check108_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check109_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check109_40]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone110, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check110_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check110_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check111_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check111_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check112_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check112_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check113_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check113_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check114_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check114_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check115_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check115_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check116_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check116_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check117_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check117_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check118_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check118_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check119_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check119_40]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band020, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row020.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row021.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row022.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row023.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row024.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row025.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row026.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row027.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row028.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row029.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band030, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row030.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row031.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row032.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row033.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row034.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row035.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row036.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row037.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row038.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row039.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan2.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan2.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan3.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan3.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan5.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan5.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan6.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan6.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan7.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan7.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan8.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan8.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan9.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan9.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan10.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan10.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan11.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan11.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan12.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan12.prepared]),
  (``RankCompetition.NR01.Gale.Small.blocked7, [
    ``RankCompetition.NR01.Gale.Small.blocked,
    ``RankCompetition.NR01.Gale.Small.terminal]),
  (``RankCompetition.NR01.Gale.Small.at_least_eight, [
    ``RankCompetition.NR01.Gale.Small.of_four,
    ``RankCompetition.NR01.Gale.Small.bound_of_small,
    ``RankCompetition.NR01.Gale.Small.exclude_seven,
    ``RankCompetition.NR01.Gale.Small.blocked7,
    ``RankCompetition.NR01.Gale.Small.classify,
    ``RankCompetition.NR01.Gale.Small.complete7]),
  (``RankCompetition.NR01.Gale.Small.through_sixteen, [
    ``RankCompetition.NR01.Gale.Small.eight_exact,
    ``RankCompetition.NR01.Gale.Small.at_least_eight,
    ``RankCompetition.NR01.Restriction.small_cases,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone120, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check120_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check120_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check121_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check121_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check122_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check122_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check123_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check123_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check124_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check124_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check125_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check125_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check126_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check126_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check127_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check127_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check128_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check128_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check129_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check129_40]),
  (``RankCompetition.NR01.Odd.Ten.Verify.gone130, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Gone.of_checks,
    ``RankCompetition.NR01.Odd.Ten.Verify.from39,
    ``RankCompetition.NR01.Odd.Ten.Verify.from40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check130_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check130_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check131_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check131_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check132_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check132_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check133_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check133_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check134_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check134_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check135_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check135_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check136_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check136_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check137_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check137_40,
    ``RankCompetition.NR01.Odd.Ten.Verify.check138_39,
    ``RankCompetition.NR01.Odd.Ten.Verify.check138_40]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span060.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support060.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support061.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support062.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support063.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support064.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support065.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support066.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support067.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support068.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support069.checked]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span070.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support070.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support071.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support072.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support073.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support074.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support075.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support076.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support077.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support078.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support079.checked]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band040, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row040.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row041.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row042.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row043.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row044.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row045.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row046.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row047.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row048.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row049.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band050, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row050.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row051.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row052.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row053.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row054.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row055.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row056.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row057.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row058.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row059.closed])]

private def expected4 : List (Name × List Name) := [
  (``RankCompetition.NR01.Odd.Ten.Verify.band060, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row060.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row061.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row062.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row063.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row064.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row065.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row066.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row067.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row068.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row069.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan13.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan13.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan14.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan14.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan15.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan15.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan16.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan16.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan17.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan17.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan18.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan18.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan19.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan19.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan20.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan20.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.covered40, [
    ``RankCompetition.NR01.Odd.Ten.Verify.gone000,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone010,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone020,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone030,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone040,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone050,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone060,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone070,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone080,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone090,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone100,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone110,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone120,
    ``RankCompetition.NR01.Odd.Ten.Verify.gone130]),
  (``RankCompetition.NR01.Gale.Small.blocked8, [
    ``RankCompetition.NR01.Gale.Small.EightTest.C00.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C01.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C02.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C03.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C04.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C05.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C06.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C07.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C08.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C09.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C10.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C11.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C12.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C13.excluded,
    ``RankCompetition.NR01.Gale.Small.EightTest.C14.excluded]),
  (``RankCompetition.NR01.Gale.Small.at_least_nine, [
    ``RankCompetition.NR01.Gale.Small.of_four,
    ``RankCompetition.NR01.Gale.Small.bound_of_small,
    ``RankCompetition.NR01.Gale.Small.exclude_eight,
    ``RankCompetition.NR01.Gale.Small.complete8,
    ``RankCompetition.NR01.Gale.Small.blocked8,
    ``RankCompetition.NR01.Gale.Small.classify]),
  (``RankCompetition.NR01.Gale.Small.nine_exact, [
    ``RankCompetition.NR01.Gale.Small.at_least_nine,
    ``RankCompetition.NR01.Gale.Small.nine_prediction,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Public.through_thirty_two, [
    ``RankCompetition.NR01.Gale.Small.through_sixteen,
    ``RankCompetition.NR01.Gale.Small.nine_exact,
    ``RankCompetition.NR01.Gale.Sweep.predicted]),
  (``RankCompetition.NR01.Public.rank_initial, [
    ``RankCompetition.NR01.Public.exact_iff_cosine,
    ``RankCompetition.NR01.Public.through_thirty_two]),
  (``RankCompetition.NR01.Public.competition_initial, [
    ``RankCompetition.NR01.Public.through_thirty_two,
    ``RankCompetition.NR01.Shared.connected_iff,
    ``RankCompetition.NR01.Shared.uniform_of_separated,
    ``StructureCompetition.theorem1_simultaneous_minimum,
    ``StructureCompetition.W_perturbation_bound]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span080.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support080.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support081.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support082.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support083.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support084.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support085.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support086.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support087.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support088.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support089.checked]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band070, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row070.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row071.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row072.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row073.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row074.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row075.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row076.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row077.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row078.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row079.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan21.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan21.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan22.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan22.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan23.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan23.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan24.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan24.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span090.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support090.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support091.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support092.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support093.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support094.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support095.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support096.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support097.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support098.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support099.checked]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span100.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support100.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support101.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support102.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support103.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support104.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support105.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support106.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support107.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support108.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support109.checked]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band080, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row080.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row081.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row082.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row083.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row084.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row085.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row086.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row087.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row088.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row089.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band090, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row090.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row091.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row092.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row093.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row094.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row095.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row096.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row097.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row098.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row099.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band100, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row100.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row101.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row102.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row103.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row104.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row105.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row106.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row107.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row108.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row109.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band110, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row110.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row111.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row112.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row113.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row114.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row115.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row116.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row117.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row118.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row119.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band120, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row120.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row121.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row122.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row123.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row124.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row125.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row126.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row127.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row128.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row129.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.band130, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.single,
    ``RankCompetition.NR01.Odd.Ten.Verify.Rows42.merge,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row130.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row131.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row132.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row133.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row134.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row135.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row136.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row137.closed,
    ``RankCompetition.NR01.Odd.Ten.Verify.Row138.closed]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan25.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan25.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan26.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan26.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan27.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan27.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan28.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan28.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan29.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan29.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan30.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan30.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan31.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan31.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan32.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan32.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan33.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan33.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan34.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan34.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan35.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan35.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan36.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan36.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan37.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan37.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan38.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan38.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan39.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan39.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan40.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan40.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.covered42, [
    ``RankCompetition.NR01.Odd.Ten.Verify.band000,
    ``RankCompetition.NR01.Odd.Ten.Verify.band010,
    ``RankCompetition.NR01.Odd.Ten.Verify.band020,
    ``RankCompetition.NR01.Odd.Ten.Verify.band030,
    ``RankCompetition.NR01.Odd.Ten.Verify.band040,
    ``RankCompetition.NR01.Odd.Ten.Verify.band050,
    ``RankCompetition.NR01.Odd.Ten.Verify.band060,
    ``RankCompetition.NR01.Odd.Ten.Verify.band070,
    ``RankCompetition.NR01.Odd.Ten.Verify.band080,
    ``RankCompetition.NR01.Odd.Ten.Verify.band090,
    ``RankCompetition.NR01.Odd.Ten.Verify.band100,
    ``RankCompetition.NR01.Odd.Ten.Verify.band110,
    ``RankCompetition.NR01.Odd.Ten.Verify.band120,
    ``RankCompetition.NR01.Odd.Ten.Verify.band130]),
  (``RankCompetition.TR05.Jet.recover_limit, [
    ``RankCompetition.TR05.Jet.stable,
    ``RankCompetition.TR05.Jet.recover_sample,
    ``RankCompetition.TR05.Jet.cancel,
    ``RankCompetition.TR05.Jet.along,
    ``RankCompetition.TR05.Jet.weight_power]),
  (``RankCompetition.TR05.Jet.clustered, [
    ``RankCompetition.TR05.Jet.recover_limit,
    ``RankCompetition.TR05.Jet.robust_minor,
    ``RankCompetition.TR05.Confluence.persistent,
    ``RankCompetition.TR05.Group.general_injective]),
  (``RankCompetition.TR05.Jet.contact_dimension, [
    ``RankCompetition.TR05.Jet.clustered,
    ``RankCompetition.TR05.Jet.contact_bound]),
  (``RankCompetition.TR05.Jet.segre_contact, [
    ``RankCompetition.TR05.Jet.contact_dimension,
    ``RankCompetition.TR05.Jet.reindex,
    ``RankCompetition.TR05.Pair.Block.unrestricted_tangents,
    ``RankCompetition.TR05.Confluence.tangent_poly]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span110.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support110.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support111.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support112.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support113.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support114.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support115.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support116.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support117.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support118.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support119.checked]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span120.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support120.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support121.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support122.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support123.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support124.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support125.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support126.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support127.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support128.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support129.checked]),
  (``RankCompetition.NR01.Odd.Ten.Fast.Span130.checked, [
    ``RankCompetition.NR01.Odd.Ten.Fast.Support130.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support131.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support132.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support133.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support134.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support135.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support136.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support137.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Support138.checked]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan41.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan41.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan42.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan42.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan43.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan43.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan44.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan44.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan45.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan45.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan46.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan46.prepared])]

private def expected5 : List (Name × List Name) := [
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan47.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan47.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan48.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan48.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan49.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan49.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan50.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan50.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan51.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan51.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan52.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan52.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan53.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan53.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan54.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan54.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan55.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan55.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan56.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan56.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Fast.certified, [
    ``RankCompetition.NR01.Odd.Ten.Fast.all_rows,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span000.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span010.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span020.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span030.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span040.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span050.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span060.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span070.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span080.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span090.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span100.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span110.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span120.checked,
    ``RankCompetition.NR01.Odd.Ten.Fast.Span130.checked]),
  (``RankCompetition.NR01.Public.forty_exact, [
    ``RankCompetition.NR01.Odd.Ten.Verify.exact40_of_rows,
    ``RankCompetition.NR01.Odd.Ten.Fast.certified,
    ``RankCompetition.NR01.Odd.Ten.Verify.covered40,
    ``RankCompetition.NR01.Odd.Ten.Verify.covered42,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Public.from_forty, [
    ``RankCompetition.NR01.Public.forty_exact,
    ``RankCompetition.NR01.eleven_prediction]),
  (``RankCompetition.NR01.Public.rank_forty_to_forty_eight, [
    ``RankCompetition.NR01.Public.from_forty,
    ``RankCompetition.NR01.Public.exact_iff_cosine]),
  (``RankCompetition.NR01.Public.competition_forty, [
    ``RankCompetition.NR01.Public.from_forty,
    ``RankCompetition.NR01.Shared.connected_iff,
    ``RankCompetition.NR01.Shared.uniform_of_separated,
    ``StructureCompetition.theorem1_simultaneous_minimum,
    ``StructureCompetition.W_perturbation_bound]),
  (``RankCompetition.NR01.ContactTrace.opposite_pressure, [
    ``RankCompetition.NR01.ContactTrace.pressure_sum,
    ``RankCompetition.NR01.ContactTrace.same_layer,
    ``RankCompetition.NR01.ContactTrace.tight]),
  (``RankCompetition.NR01.ContactTrace.consecutive, [
    ``RankCompetition.NR01.ContactTrace.floor_ratio,
    ``RankCompetition.NR01.ContactTrace.ceiling_ratio]),
  (``RankCompetition.TR05.Jet.simultaneous, [
    ``RankCompetition.TR05.Jet.correction,
    ``RankCompetition.TR05.Jet.corrected_image,
    ``RankCompetition.TR05.Jet.stationary]),
  (``RankCompetition.TR05.Jet.gain, [
    ``RankCompetition.TR05.Jet.simultaneous,
    ``RankCompetition.TR05.Jet.contact_dimension,
    ``RankCompetition.TR05.Jet.clustered,
    ``RankCompetition.TR05.Jet.recover_limit]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan57.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan57.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan58.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan58.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan59.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan59.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan60.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan60.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan61.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan61.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan62.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan62.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan63.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan63.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan64.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan64.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan65.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan65.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan66.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan66.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan67.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan67.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan68.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan68.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan69.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan69.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan70.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan70.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan71.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan71.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan72.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan72.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan73.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan73.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan74.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan74.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan75.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan75.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan76.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan76.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan77.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan77.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan78.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan78.prepared]),
  (``RankCompetition.TR05.Jet.probe_eval, [
    ``RankCompetition.TR05.Jet.probe_lead,
    ``RankCompetition.TR05.Jet.killed,
    ``RankCompetition.TR05.Jet.shifted_zero,
    ``RankCompetition.TR05.Jet.residue_power,
    ``RankCompetition.TR05.Jet.moment_rec]),
  (``RankCompetition.TR05.Jet.two_coefficients, [
    ``RankCompetition.TR05.Jet.scale_extract,
    ``RankCompetition.TR05.Jet.moment_weight,
    ``RankCompetition.TR05.Jet.separate,
    ``RankCompetition.TR05.Jet.supported,
    ``RankCompetition.TR05.Jet.represent,
    ``RankCompetition.TR05.Jet.killed]),
  (``RankCompetition.TR05.Jet.linearize, [
    ``RankCompetition.TR05.Jet.fixed_poly,
    ``RankCompetition.TR05.Jet.line_value,
    ``RankCompetition.TR05.Jet.Family.line,
    ``RankCompetition.TR05.Jet.item_family]),
  (``RankCompetition.TR05.Jet.capture_ray, [
    ``RankCompetition.TR05.Jet.capture,
    ``RankCompetition.TR05.Jet.at_mark,
    ``RankCompetition.TR05.Jet.probe_eval,
    ``RankCompetition.TR05.Jet.selected]),
  (``RankCompetition.TR05.Jet.raise_rank, [
    ``RankCompetition.TR05.Jet.gain,
    ``RankCompetition.TR05.Jet.optimal,
    ``RankCompetition.TR05.Jet.capture_ray,
    ``RankCompetition.TR05.Jet.deform_center,
    ``RankCompetition.TR05.Jet.nonzero_time,
    ``RankCompetition.TR05.Jet.ratio_inj,
    ``RankCompetition.TR05.Jet.zero_deform]),
  (``RankCompetition.TR05.Jet.split_step, [
    ``RankCompetition.TR05.Jet.factor_ray,
    ``RankCompetition.TR05.Jet.two_coefficients,
    ``RankCompetition.TR05.Jet.moved_item,
    ``RankCompetition.TR05.Jet.move_smooth,
    ``RankCompetition.TR05.Jet.chain_range]),
  (``RankCompetition.TR05.Jet.descend, [
    ``RankCompetition.TR05.Jet.split_step,
    ``RankCompetition.TR05.Jet.raise_rank]),
  (``RankCompetition.TR05.Jet.final_good, [
    ``RankCompetition.TR05.Jet.contains,
    ``RankCompetition.TR05.Jet.landed,
    ``RankCompetition.TR05.Jet.second_path,
    ``RankCompetition.TR05.Jet.first_path,
    ``RankCompetition.TR05.Jet.two_value,
    ``RankCompetition.TR05.Jet.one_value]),
  (``RankCompetition.TR05.Jet.of_partition, [
    ``RankCompetition.TR05.Jet.descend,
    ``RankCompetition.TR05.Jet.final_good,
    ``RankCompetition.TR05.Jet.chart_regular,
    ``RankCompetition.TR05.Pair.Block.unrestricted_tangents,
    ``RankCompetition.TR05.Pair.Block.slot_test,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.of_one_path, [
    ``RankCompetition.TR05.Jet.of_partition]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan79.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan79.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan80.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan80.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan81.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan81.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan82.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan82.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan83.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan83.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan84.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan84.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan85.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan85.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan86.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan86.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan87.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan87.prepared])]

private def expected6 : List (Name × List Name) := [
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan88.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan88.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan89.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan89.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan90.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan90.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan91.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan91.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan92.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan92.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan93.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan93.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan94.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan94.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan95.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan95.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan96.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan96.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan97.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan97.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan98.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan98.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan99.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan99.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan100.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan100.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan101.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan101.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan102.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan102.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan103.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan103.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan104.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan104.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan105.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan105.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan106.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan106.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan107.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan107.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan108.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan108.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan109.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan109.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan110.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan110.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan111.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan111.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan112.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan112.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan113.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan113.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan114.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan114.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan115.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan115.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan116.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan116.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan117.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan117.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan118.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan118.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan119.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan119.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan120.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan120.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan121.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan121.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan122.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan122.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan123.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan123.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan124.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan124.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan125.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan125.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan126.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan126.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan127.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan127.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan128.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan128.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan129.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan129.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan130.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan130.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan131.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan131.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan132.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan132.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan133.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan133.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan134.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan134.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan135.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan135.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan136.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan136.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan137.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan137.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan138.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan138.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan0.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan0.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan1.complete, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan1.prepared]),
  (``RankCompetition.NR01.Odd.Ten.Verify.Triples.all_completed, [
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan0.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan1.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan2.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan3.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan4.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan5.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan6.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan7.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan8.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan9.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan10.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan11.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan12.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan13.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan14.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan15.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan16.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan17.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan18.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan19.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan20.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan21.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan22.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan23.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan24.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan25.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan26.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan27.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan28.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan29.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan30.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan31.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan32.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan33.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan34.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan35.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan36.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan37.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan38.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan39.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan40.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan41.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan42.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan43.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan44.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan45.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan46.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan47.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan48.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan49.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan50.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan51.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan52.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan53.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan54.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan55.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan56.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan57.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan58.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan59.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan60.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan61.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan62.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan63.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan64.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan65.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan66.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan67.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan68.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan69.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan70.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan71.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan72.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan73.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan74.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan75.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan76.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan77.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan78.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan79.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan80.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan81.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan82.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan83.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan84.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan85.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan86.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan87.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan88.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan89.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan90.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan91.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan92.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan93.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan94.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan95.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan96.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan97.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan98.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan99.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan100.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan101.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan102.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan103.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan104.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan105.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan106.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan107.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan108.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan109.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan110.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan111.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan112.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan113.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan114.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan115.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan116.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan117.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan118.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan119.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan120.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan121.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan122.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan123.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan124.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan125.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan126.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan127.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan128.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan129.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan130.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan131.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan132.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan133.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan134.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan135.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan136.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan137.complete,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.Plan138.complete]),
  (``RankCompetition.NR01.Public.thirty_nine_exact, [
    ``RankCompetition.NR01.Odd.Ten.Verify.exact39_of_rows,
    ``RankCompetition.NR01.Odd.Ten.Fast.certified,
    ``RankCompetition.NR01.Odd.Ten.Verify.covered40,
    ``RankCompetition.NR01.Odd.Ten.Verify.Triples.all_completed,
    ``RankCompetition.NR01.Odd.Ten.Verify.impossible39,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Public.from_thirty_nine, [
    ``RankCompetition.NR01.Public.thirty_nine_exact,
    ``RankCompetition.NR01.Public.from_forty]),
  (``RankCompetition.NR01.Public.rank_thirty_nine_to_forty_eight, [
    ``RankCompetition.NR01.Public.from_thirty_nine,
    ``RankCompetition.NR01.Public.exact_iff_cosine]),
  (``RankCompetition.NR01.Public.competition_thirty_nine, [
    ``RankCompetition.NR01.Public.from_thirty_nine,
    ``RankCompetition.NR01.Shared.connected_iff,
    ``RankCompetition.NR01.Shared.uniform_of_separated,
    ``StructureCompetition.theorem1_simultaneous_minimum,
    ``StructureCompetition.W_perturbation_bound]),
  (``RankCompetition.NR01.Skew.System.involutive, [
    ``RankCompetition.NR01.Skew.System.exact_norm,
    ``RankCompetition.NR01.Skew.System.skew,
    ``RankCompetition.NR01.Skew.System.contraction]),
  (``RankCompetition.NR01.Skew.System.pole, [
    ``RankCompetition.NR01.Skew.System.exact_norm,
    ``RankCompetition.NR01.Skew.System.contraction])]

private def expected7 : List (Name × List Name) := [
  (``RankCompetition.NR01.Skew.resolve, [
    ``RankCompetition.NR01.Skew.pencil_inj]),
  (``RankCompetition.NR01.Skew.of_factors, [
    ``RankCompetition.NR01.Skew.balanced,
    ``RankCompetition.NR01.Skew.resolve,
    ``RankCompetition.NR01.Skew.Balanced.transfer,
    ``RankCompetition.NR01.Skew.Balanced.orth,
    ``RankCompetition.NR01.Skew.Balanced.separate]),
  (``RankCompetition.NR01.Skew.packing, [
    ``RankCompetition.NR01.Skew.interval,
    ``RankCompetition.NR01.Skew.arrange,
    ``RankCompetition.NR01.Skew.gap,
    ``RankCompetition.NR01.Skew.System.bound]),
  (``RankCompetition.NR01.Skew.recover, [
    ``RankCompetition.NR01.Skew.regular,
    ``RankCompetition.NR01.Skew.interval,
    ``RankCompetition.NR01.Skew.System.of_outputs,
    ``RankCompetition.NR01.Skew.form_phase]),
  (``RankCompetition.NR01.Skew.factors_iff, [
    ``RankCompetition.NR01.Skew.recover,
    ``RankCompetition.NR01.Skew.of_factors]),
  (``RankCompetition.NR01.Skew.exact_iff, [
    ``RankCompetition.NR01.Skew.factors_iff,
    ``RankCompetition.NR01.upper]),
  (``RankCompetition.NR01.Skew.original_iff, [
    ``RankCompetition.NR01.Skew.exact_iff]),
  (``RankCompetition.NR01.Skew.separation, [
    ``RankCompetition.NR01.Skew.exact_iff,
    ``RankCompetition.NR01.Shared.connected_iff]),
  (``RankCompetition.NR01.Skew.stable, [
    ``RankCompetition.NR01.Skew.separation,
    ``RankCompetition.NR01.Shared.uniform_of_separated,
    ``StructureCompetition.theorem1_simultaneous_minimum,
    ``StructureCompetition.W_perturbation_bound]),
  (``RankCompetition.TR05.Jet.tangent_columns, [
    ``RankCompetition.TR05.Jet.linearize,
    ``RankCompetition.TR05.Jet.selected,
    ``RankCompetition.TR05.Jet.single_raw]),
  (``RankCompetition.TR05.Jet.free_columns, [
    ``RankCompetition.TR05.Jet.tangent_columns,
    ``RankCompetition.TR05.Jet.encode]),
  (``RankCompetition.TR05.Jet.with_inverses, [
    ``RankCompetition.TR05.Jet.free_columns,
    ``RankCompetition.TR05.Jet.unit_constants,
    ``RankCompetition.TR05.Jet.red_inv,
    ``RankCompetition.TR05.Jet.optimal]),
  (``RankCompetition.TR05.Jet.raw_le, [
    ``RankCompetition.TR05.Jet.stripe_in,
    ``RankCompetition.TR05.Jet.gauge_grid,
    ``RankCompetition.TR05.Jet.scaled]),
  (``RankCompetition.TR05.Jet.lifted, [
    ``RankCompetition.TR05.Jet.raw_le,
    ``RankCompetition.TR05.Jet.free_columns,
    ``RankCompetition.TR05.Jet.with_inverses]),
  (``RankCompetition.TR05.Jet.of_columns, [
    ``RankCompetition.TR05.Jet.of_partition,
    ``RankCompetition.TR05.Jet.lifted,
    ``RankCompetition.TR05.Jet.descend]),
  (``RankCompetition.TR05.Jet.of_combinations, [
    ``RankCompetition.TR05.Jet.of_columns]),
  (``RankCompetition.TR05.Jet.base_in, [
    ``RankCompetition.TR05.Jet.coeff_mix,
    ``RankCompetition.TR05.Jet.angle_in]),
  (``RankCompetition.TR05.Jet.bound_frame, [
    ``RankCompetition.TR05.Jet.base_in,
    ``RankCompetition.TR05.Jet.fixed_base,
    ``RankCompetition.TR05.Jet.fixed_angle]),
  (``RankCompetition.TR05.Jet.frame_iff, [
    ``RankCompetition.TR05.Jet.bound_frame,
    ``RankCompetition.TR05.Jet.embed_frame,
    ``RankCompetition.TR05.Jet.free_columns,
    ``RankCompetition.TR05.Jet.tangent_columns]),
  (``RankCompetition.TR05.Jet.FullFrame.restrict, [
    ``RankCompetition.TR05.Jet.includeSlots_inj]),
  (``RankCompetition.TR05.Jet.shrink, [
    ``RankCompetition.TR05.Jet.frame_iff,
    ``RankCompetition.TR05.Jet.FullFrame.restrict,
    ``RankCompetition.TR05.Jet.keep,
    ``RankCompetition.TR05.Jet.reserve]),
  (``RankCompetition.TR05.Jet.below, [
    ``RankCompetition.TR05.Jet.lifted,
    ``RankCompetition.TR05.Jet.shrink,
    ``RankCompetition.TR05.Jet.of_partition]),
  (``RankCompetition.TR05.Jet.below_single, [
    ``RankCompetition.TR05.Jet.below]),
  (``RankCompetition.NR01.ContactTrace.interval, [
    ``RankCompetition.NR01.ContactTrace.direction,
    ``RankCompetition.NR01.ContactTrace.travel,
    ``RankCompetition.NR01.ContactTrace.bounded,
    ``RankCompetition.NR01.ContactTrace.barrier,
    ``RankCompetition.NR01.ContactTrace.push]),
  (``RankCompetition.NR01.ContactTrace.short_block, [
    ``RankCompetition.NR01.ContactTrace.growth,
    ``RankCompetition.NR01.ContactTrace.recur,
    ``RankCompetition.NR01.ContactTrace.weight_nonneg]),
  (``RankCompetition.NR01.ContactTrace.Profile.arc, [
    ``RankCompetition.NR01.ContactTrace.Profile.near,
    ``RankCompetition.NR01.ContactTrace.Profile.four,
    ``RankCompetition.NR01.ContactTrace.Profile.no_four,
    ``RankCompetition.NR01.ContactTrace.Profile.chain]),
  (``RankCompetition.NR01.ContactTrace.charge_count, [
    ``RankCompetition.NR01.ContactTrace.Profile.arc,
    ``RankCompetition.NR01.ContactTrace.charge.across,
    ``RankCompetition.NR01.ContactTrace.charge.next,
    ``RankCompetition.NR01.ContactTrace.charge.below]),
  (``RankCompetition.NR01.ContactTrace.request_bound, [
    ``RankCompetition.NR01.ContactTrace.charged,
    ``RankCompetition.NR01.ContactTrace.forced_zero,
    ``RankCompetition.NR01.ContactTrace.charge.hidden,
    ``RankCompetition.NR01.ContactTrace.small_zero,
    ``RankCompetition.NR01.ContactTrace.total_charges,
    ``RankCompetition.NR01.ContactTrace.charge_count]),
  (``RankCompetition.NR01.ContactTrace.request_ten, [
    ``RankCompetition.NR01.ContactTrace.request_bound,
    ``RankCompetition.NR01.ContactTrace.all_singletons,
    ``RankCompetition.NR01.ContactTrace.singular_cost]),
  (``RankCompetition.NR01.ContactTrace.request_four, [
    ``RankCompetition.NR01.ContactTrace.request_bound,
    ``RankCompetition.NR01.ContactTrace.all_singletons]),
  (``RankCompetition.NR01.ContactTrace.quiet_passes, [
    ``RankCompetition.NR01.ContactTrace.smaller,
    ``RankCompetition.NR01.ContactTrace.persistent,
    ``RankCompetition.NR01.ContactTrace.pressure_forward,
    ``RankCompetition.NR01.ContactTrace.grid_forward,
    ``RankCompetition.NR01.ContactTrace.tight_iff]),
  (``RankCompetition.NR01.ContactTrace.six_rows, [
    ``RankCompetition.NR01.ContactTrace.necessary_rows,
    ``RankCompetition.NR01.ContactTrace.necessary,
    ``RankCompetition.NR01.ContactTrace.quiet_passes,
    ``RankCompetition.NR01.ContactTrace.request_ten]),
  (``RankCompetition.NR01.ContactTrace.sparse_alternative, [
    ``RankCompetition.NR01.ContactTrace.vertex_support,
    ``RankCompetition.NR01.ContactTrace.row_live,
    ``RankCompetition.NR01.ContactTrace.sparse_rows,
    ``RankCompetition.NR01.ContactTrace.dim_floor,
    ``RankCompetition.NR01.ContactTrace.form_of_bound,
    ``RankCompetition.NR01.ContactTrace.quiet_passes,
    ``RankCompetition.NR01.ContactTrace.request_ten,
    ``RankCompetition.NR01.ContactTrace.request_four]),
  (``RankCompetition.TR05.Jet.flat_line, [
    ``RankCompetition.TR05.Confluence.split_near,
    ``RankCompetition.TR05.Confluence.projection_stationary]),
  (``RankCompetition.TR05.Jet.slide_advance, [
    ``RankCompetition.TR05.Jet.append_step,
    ``RankCompetition.TR05.Jet.full_there,
    ``RankCompetition.TR05.Jet.full_init,
    ``RankCompetition.TR05.Jet.supports_zero,
    ``RankCompetition.TR05.Jet.flat_line,
    ``RankCompetition.TR05.Jet.slide_poly,
    ``RankCompetition.TR05.Jet.slide_flat,
    ``RankCompetition.TR05.Jet.rolling_deriv,
    ``RankCompetition.TR05.Jet.slide_mem]),
  (``RankCompetition.TR05.Jet.free_block, [
    ``RankCompetition.TR05.Jet.bend,
    ``RankCompetition.TR05.Jet.turn,
    ``RankCompetition.TR05.Jet.slide_advance,
    ``RankCompetition.TR05.Group.Chart.spans]),
  (``RankCompetition.TR05.Jet.extend_list, [
    ``RankCompetition.TR05.Jet.free_block,
    ``RankCompetition.TR05.Jet.circle_in]),
  (``RankCompetition.TR05.Jet.general_row, [
    ``RankCompetition.TR05.Jet.one_row,
    ``RankCompetition.TR05.Jet.extend_list,
    ``RankCompetition.TR05.Jet.row_poly,
    ``RankCompetition.TR05.Jet.row_cut,
    ``RankCompetition.TR05.Jet.row_range,
    ``RankCompetition.TR05.Group.Growth.lower]),
  (``RankCompetition.TR05.Jet.terms_transport, [
    ``RankCompetition.TR05.Jet.ev_transport,
    ``RankCompetition.TR05.Jet.expand_unit]),
  (``RankCompetition.TR05.Jet.image_row, [
    ``RankCompetition.TR05.Jet.color_neighbor,
    ``RankCompetition.TR05.Jet.color_value,
    ``RankCompetition.TR05.Jet.color_angular,
    ``RankCompetition.TR05.Jet.diff_in,
    ``RankCompetition.TR05.Jet.base_in,
    ``RankCompetition.TR05.Jet.turn_rate,
    ``RankCompetition.TR05.Jet.ev_paint,
    ``RankCompetition.TR05.Jet.color_read]),
  (``RankCompetition.TR05.Jet.by_rows, [
    ``RankCompetition.TR05.Jet.general_row,
    ``RankCompetition.TR05.Jet.image_row,
    ``RankCompetition.TR05.Jet.separate_rows,
    ``RankCompetition.TR05.Jet.total_demand,
    ``RankCompetition.TR05.Jet.weights]),
  (``RankCompetition.TR05.Jet.add_mode, [
    ``RankCompetition.TR05.Jet.by_rows,
    ``RankCompetition.TR05.Confluence.Band.Insert.frame]),
  (``RankCompetition.TR05.Jet.of_frame, [
    ``RankCompetition.TR05.Jet.shrink,
    ``RankCompetition.TR05.Jet.frame_iff,
    ``RankCompetition.TR05.Jet.of_partition]),
  (``RankCompetition.TR05.Jet.of_rows, [
    ``RankCompetition.TR05.Jet.of_frame,
    ``RankCompetition.TR05.Jet.add_mode,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.append_step, [
    ``RankCompetition.TR05.Group.Apart.add]),
  (``RankCompetition.TR05.Jet.supports_zero, [
    ``RankCompetition.TR05.Group.adjoin_congr,
    ``RankCompetition.TR05.Jet.slide_mem]),
  (``RankCompetition.TR05.Jet.preserve_window, [
    ``RankCompetition.TR05.Jet.perturbCoord_coeff,
    ``RankCompetition.TR05.Jet.perturbCoord_angle,
    ``RankCompetition.TR05.Jet.same_angle]),
  (``RankCompetition.TR05.Jet.angle_forced, [
    ``RankCompetition.TR05.Jet.preserve_window,
    ``RankCompetition.TR05.Jet.window_member,
    ``RankCompetition.TR05.Jet.perturbCoord_coeff]),
  (``RankCompetition.TR05.Jet.frozen_window, [
    ``RankCompetition.TR05.Jet.flat_line,
    ``RankCompetition.TR05.Jet.flat_motion,
    ``RankCompetition.TR05.Jet.motion_poly,
    ``RankCompetition.TR05.Jet.translateFrame_range,
    ``RankCompetition.TR05.Jet.angle_forced,
    ``RankCompetition.TR05.Jet.window_member]),
  (``RankCompetition.TR05.Jet.next_radial, [
    ``RankCompetition.TR05.Jet.frozen_window,
    ``RankCompetition.TR05.Jet.escape,
    ``RankCompetition.TR05.Group.Chart.spans]),
  (``RankCompetition.TR05.Jet.extend_radial, [
    ``RankCompetition.TR05.Jet.next_radial]),
  (``RankCompetition.TR05.Jet.pool_one, [
    ``RankCompetition.TR05.Jet.pool_replace,
    ``RankCompetition.TR05.Jet.gain_one,
    ``RankCompetition.TR05.Jet.next_radial]),
  (``RankCompetition.TR05.Jet.joint_gain, [
    ``RankCompetition.TR05.Jet.pool_one]),
  (``RankCompetition.TR05.Jet.generic_pool, [
    ``RankCompetition.TR05.Jet.listMap_range,
    ``RankCompetition.TR05.Jet.listMap_poly,
    ``RankCompetition.TR05.Jet.readColumn_cut,
    ``RankCompetition.TR05.Group.Growth.lower]),
  (``RankCompetition.TR05.Jet.active_base, [
    ``RankCompetition.TR05.Jet.at_center,
    ``RankCompetition.TR05.Jet.pool_in]),
  (``RankCompetition.TR05.Jet.enriched, [
    ``RankCompetition.TR05.Jet.active_base,
    ``RankCompetition.TR05.Jet.joint_gain,
    ``RankCompetition.TR05.Jet.generic_pool]),
  (``RankCompetition.TR05.Jet.assigned_values, [
    ``RankCompetition.TR05.Jet.expansion_eq,
    ``RankCompetition.TR05.Jet.path_tone,
    ``RankCompetition.TR05.Jet.path_tail,
    ``RankCompetition.TR05.Jet.terms_transport]),
  (``RankCompetition.TR05.Jet.assigned_partials, [
    ``RankCompetition.TR05.Jet.expansion_eq,
    ``RankCompetition.TR05.Jet.path_tone,
    ``RankCompetition.TR05.Jet.path_tail,
    ``RankCompetition.TR05.Jet.ev_diff,
    ``RankCompetition.TR05.Jet.difference]),
  (``RankCompetition.TR05.Jet.at_home, [
    ``RankCompetition.TR05.Jet.assigned_values,
    ``RankCompetition.TR05.Jet.assigned_change,
    ``RankCompetition.TR05.Jet.differences_in,
    ``RankCompetition.TR05.Jet.base_through]),
  (``RankCompetition.TR05.Jet.spread_partial, [
    ``RankCompetition.TR05.Jet.initial_partial,
    ``RankCompetition.TR05.Jet.extreme,
    ``RankCompetition.TR05.Jet.isolate_direction,
    ``RankCompetition.TR05.Jet.reversed_at,
    ``RankCompetition.TR05.Jet.reversed_zero,
    ``RankCompetition.TR05.Jet.assigned_partials])]

private def expected8 : List (Name × List Name) := [
  (``RankCompetition.TR05.Jet.partial_row, [
    ``RankCompetition.TR05.Jet.at_home,
    ``RankCompetition.TR05.Jet.each_value,
    ``RankCompetition.TR05.Jet.spread_partial,
    ``RankCompetition.TR05.Jet.constant_in]),
  (``RankCompetition.TR05.Jet.rowCost_sum, [
    ``RankCompetition.TR05.Jet.participant_sum,
    ``RankCompetition.TR05.Jet.weights]),
  (``RankCompetition.TR05.Jet.by_placement, [
    ``RankCompetition.TR05.Jet.choose_parameter,
    ``RankCompetition.TR05.Jet.partial_row,
    ``RankCompetition.TR05.Jet.separate_rows,
    ``RankCompetition.TR05.Jet.enriched,
    ``RankCompetition.TR05.Jet.rowCost_sum,
    ``RankCompetition.TR05.Jet.at_least_two]),
  (``RankCompetition.TR05.Jet.places, [
    ``RankCompetition.TR05.Jet.assign,
    ``RankCompetition.TR05.Jet.fixed_participants,
    ``RankCompetition.TR05.Jet.home_count,
    ``RankCompetition.TR05.Jet.participant_sum,
    ``RankCompetition.TR05.Jet.widths_sum]),
  (``RankCompetition.TR05.Jet.plan_frame, [
    ``RankCompetition.TR05.Jet.add_by_placement,
    ``RankCompetition.TR05.Jet.by_placement,
    ``RankCompetition.TR05.Jet.places,
    ``RankCompetition.TR05.Jet.Ordinary.down,
    ``RankCompetition.TR05.Jet.split_count]),
  (``RankCompetition.TR05.Jet.ordinary_small, [
    ``RankCompetition.TR05.Group.Growth.ample,
    ``RankCompetition.TR05.Group.Growth.motion_apply,
    ``RankCompetition.TR05.Group.Growth.motion_kernel]),
  (``RankCompetition.TR05.Jet.transpose_axis, [
    ``RankCompetition.TR05.Jet.plan_frame,
    ``RankCompetition.TR05.Jet.count_short,
    ``RankCompetition.TR05.Jet.of_frame,
    ``RankCompetition.TR05.Jet.count_at,
    ``RankCompetition.TR05.ambient]),
  (``RankCompetition.TR05.Jet.count_axis, [
    ``RankCompetition.TR05.Jet.transpose_axis,
    ``RankCompetition.TR05.Jet.ordinary_small]),
  (``RankCompetition.TR05.Jet.all_axis, [
    ``RankCompetition.TR05.Jet.count_axis,
    ``RankCompetition.TR05.Jet.RoomForRows.base,
    ``RankCompetition.TR05.Jet.RoomForRows.row]),
  (``RankCompetition.TR05.Jet.uniform_axis, [
    ``RankCompetition.TR05.Jet.equal_4,
    ``RankCompetition.TR05.Jet.equal_5,
    ``RankCompetition.TR05.Jet.equal_6,
    ``RankCompetition.TR05.Jet.equal_7,
    ``RankCompetition.TR05.Jet.equal_8,
    ``RankCompetition.TR05.Jet.RoomForRows.next,
    ``RankCompetition.TR05.Jet.all_axis,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Plane.Coordinates.recover, [
    ``RankCompetition.TR05.Jet.Plane.Coordinates.slopes,
    ``RankCompetition.TR05.Jet.Plane.Coordinates.core,
    ``RankCompetition.TR05.Jet.Plane.Coordinates.strip_x,
    ``RankCompetition.TR05.Jet.Plane.Coordinates.strip_y]),
  (``RankCompetition.TR05.Jet.Plane.Coordinates.trial_full, [
    ``RankCompetition.TR05.Jet.Plane.Coordinates.recover,
    ``RankCompetition.TR05.Jet.Plane.Coordinates.block_zero,
    ``RankCompetition.TR05.Jet.Plane.Coordinates.read_offer]),
  (``RankCompetition.TR05.Jet.Plane.Schedule.combined, [
    ``RankCompetition.TR05.Jet.Plane.Schedule.restrict,
    ``RankCompetition.TR05.Jet.Plane.Schedule.radial_test,
    ``RankCompetition.TR05.Jet.Plane.Schedule.agree]),
  (``RankCompetition.TR05.Jet.Plane.Schedule.generic_block, [
    ``RankCompetition.TR05.Jet.Plane.Schedule.combined,
    ``RankCompetition.TR05.Jet.Plane.Coordinates.general,
    ``RankCompetition.TR05.Jet.Plane.Coordinates.trial_full]),
  (``RankCompetition.TR05.Jet.Plane.Three.reduced_inj, [
    ``RankCompetition.TR05.Jet.Plane.Three.corrected_cell,
    ``RankCompetition.TR05.Jet.Plane.Three.corrected_kernel,
    ``RankCompetition.TR05.Jet.Plane.Three.projected_zero]),
  (``RankCompetition.TR05.Jet.Plane.Three.fit, [
    ``RankCompetition.TR05.Jet.Plane.Three.full,
    ``RankCompetition.TR05.Jet.Plane.Schedule.generic_block,
    ``RankCompetition.TR05.Jet.Plane.Three.reduced_inj,
    ``RankCompetition.TR05.Jet.Plane.available,
    ``RankCompetition.TR05.Jet.Plane.choose_coordinates,
    ``RankCompetition.TR05.Twin.plan]),
  (``RankCompetition.TR05.Jet.ordinary_step, [
    ``RankCompetition.TR05.Jet.ones_iff,
    ``RankCompetition.TR05.Jet.ones_range,
    ``RankCompetition.TR05.Jet.add_mode,
    ``RankCompetition.TR05.Confluence.Band.schedule]),
  (``RankCompetition.TR05.Jet.Plane.ordinary_four, [
    ``RankCompetition.TR05.Jet.Plane.ordinary_three,
    ``RankCompetition.TR05.Jet.Plane.Three.fit,
    ``RankCompetition.TR05.Jet.Plane.choose_three,
    ``RankCompetition.TR05.Jet.ordinary_step]),
  (``RankCompetition.TR05.Jet.at_limit, [
    ``RankCompetition.TR05.Jet.transpose_axis,
    ``RankCompetition.TR05.Jet.Ordinary.down,
    ``RankCompetition.TR05.ambient]),
  (``RankCompetition.TR05.Jet.equal_sides, [
    ``RankCompetition.TR05.four_all,
    ``RankCompetition.TR05.Jet.uniform_axis,
    ``RankCompetition.TR05.Jet.at_limit,
    ``RankCompetition.TR05.Jet.Plane.ordinary_three,
    ``RankCompetition.TR05.Jet.Plane.ordinary_four,
    ``RankCompetition.TR05.Jet.Plane.small_four,
    ``RankCompetition.TR05.Jet.Plane.small_five,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.MaxAxis.pair_estimate, [
    ``RankCompetition.TR05.Jet.MaxAxis.lower_edge,
    ``RankCompetition.TR05.Jet.MaxAxis.rounded_cost,
    ``RankCompetition.TR05.Jet.MaxAxis.corners,
    ``RankCompetition.TR05.Jet.MaxAxis.segment]),
  (``RankCompetition.TR05.Jet.MaxAxis.triple, [
    ``RankCompetition.TR05.Jet.MaxAxis.binary,
    ``RankCompetition.TR05.Jet.MaxAxis.ternary,
    ``RankCompetition.TR05.Jet.MaxAxis.short_table,
    ``RankCompetition.TR05.Jet.MaxAxis.short,
    ``RankCompetition.TR05.Jet.MaxAxis.pair_estimate,
    ``RankCompetition.TR05.Jet.MaxAxis.even_ready]),
  (``RankCompetition.TR05.Jet.MaxAxis.core, [
    ``RankCompetition.TR05.Jet.MaxAxis.triple,
    ``RankCompetition.TR05.Jet.MaxAxis.order,
    ``RankCompetition.TR05.Jet.MaxAxis.three_dims,
    ``RankCompetition.TR05.Jet.MaxAxis.three_ordinary,
    ``RankCompetition.TR05.Jet.MaxAxis.from_ready,
    ``RankCompetition.TR05.Jet.MaxAxis.box,
    ``RankCompetition.TR05.Jet.Plane.Three.fit]),
  (``RankCompetition.TR05.Jet.MaxAxis.complement, [
    ``RankCompetition.TR05.Jet.MaxAxis.core,
    ``RankCompetition.TR05.Jet.MaxAxis.Buffer.lift,
    ``RankCompetition.TR05.Jet.MaxAxis.Buffer.split,
    ``RankCompetition.TR05.Jet.ordinary_step]),
  (``RankCompetition.TR05.Jet.MaxAxis.boundary, [
    ``RankCompetition.TR05.Jet.MaxAxis.last_margin,
    ``RankCompetition.TR05.Jet.MaxAxis.at_capacity,
    ``RankCompetition.TR05.Jet.MaxAxis.vacancy,
    ``RankCompetition.TR05.Jet.add_by_placement,
    ``RankCompetition.TR05.Jet.MaxAxis.complement_bound]),
  (``RankCompetition.TR05.Jet.largest, [
    ``RankCompetition.TR05.Jet.MaxAxis.boundary,
    ``RankCompetition.TR05.Jet.MaxAxis.complement,
    ``RankCompetition.TR05.Jet.MaxAxis.core,
    ``RankCompetition.TR05.Jet.transpose_axis,
    ``RankCompetition.TR05.Jet.of_frame,
    ``RankCompetition.TR05.four_all,
    ``RankCompetition.TR05.one_large_dichotomy]),
  (``RankCompetition.TR05.Jet.largest_range, [
    ``RankCompetition.TR05.Jet.largest,
    ``RankCompetition.TR05.Jet.MaxAxis.row_mul]),
  (``RankCompetition.TR05.Jet.away_from_limit, [
    ``RankCompetition.TR05.Jet.largest_range,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Circuit.rich.count, [
    ``RankCompetition.TR05.Jet.Circuit.rich.cover,
    ``RankCompetition.TR05.Jet.Circuit.rich.run,
    ``RankCompetition.TR05.Jet.Circuit.rich.zero,
    ``RankCompetition.TR05.Jet.Circuit.rect_rank]),
  (``RankCompetition.TR05.Jet.Circuit.rich.stock, [
    ``RankCompetition.TR05.Jet.Circuit.rich.on_step,
    ``RankCompetition.TR05.Jet.Circuit.rich.count,
    ``RankCompetition.TR05.Jet.Circuit.of_grid]),
  (``RankCompetition.TR05.Jet.Circuit.Layout.Seen.source, [
    ``RankCompetition.TR05.Jet.Circuit.rich.stock,
    ``RankCompetition.TR05.Jet.Circuit.diag_stock,
    ``RankCompetition.TR05.Jet.Circuit.one_stock]),
  (``RankCompetition.TR05.Jet.Circuit.Layout.Seen.other, [
    ``RankCompetition.TR05.Jet.Circuit.rich.stock,
    ``RankCompetition.TR05.Jet.Circuit.diag_stock,
    ``RankCompetition.TR05.Jet.Circuit.arms]),
  (``RankCompetition.TR05.Jet.Circuit.Layout.fill, [
    ``RankCompetition.TR05.Jet.Circuit.Layout.seen_drop,
    ``RankCompetition.TR05.Jet.Circuit.free_choice,
    ``RankCompetition.TR05.Jet.Circuit.free_grid,
    ``RankCompetition.TR05.Jet.Circuit.bend_grid,
    ``RankCompetition.TR05.Jet.slide_advance]),
  (``RankCompetition.TR05.Jet.Circuit.Layout.two_sources, [
    ``RankCompetition.TR05.Jet.Circuit.Layout.start_pair,
    ``RankCompetition.TR05.Jet.Circuit.Layout.far,
    ``RankCompetition.TR05.Jet.Circuit.Layout.Seen.other,
    ``RankCompetition.TR05.Jet.Circuit.Layout.finish_others,
    ``RankCompetition.TR05.Jet.Circuit.Layout.fill,
    ``RankCompetition.TR05.Jet.Circuit.Layout.Seen.here,
    ``RankCompetition.TR05.Jet.Circuit.Layout.Seen.source]),
  (``RankCompetition.TR05.Jet.Circuit.Layout.simultaneous, [
    ``RankCompetition.TR05.Jet.Circuit.common,
    ``RankCompetition.TR05.Jet.Circuit.firm_along,
    ``RankCompetition.TR05.Jet.Circuit.Layout.all_firm,
    ``RankCompetition.TR05.Jet.Circuit.Layout.local_stock,
    ``RankCompetition.TR05.Jet.Circuit.Layout.one_source,
    ``RankCompetition.TR05.Jet.Circuit.Layout.two_sources]),
  (``RankCompetition.TR05.Jet.Circuit.Layout.Sent.visible, [
    ``RankCompetition.TR05.Jet.Circuit.Layout.Sent.displace,
    ``RankCompetition.TR05.Jet.Circuit.change_two,
    ``RankCompetition.TR05.Jet.Circuit.change_one,
    ``RankCompetition.TR05.Jet.Circuit.steady,
    ``RankCompetition.TR05.Jet.Circuit.Layout.routed_left,
    ``RankCompetition.TR05.Jet.Circuit.Layout.routed_right]),
  (``RankCompetition.TR05.Jet.Circuit.Layout.actual, [
    ``RankCompetition.TR05.Jet.Circuit.supply,
    ``RankCompetition.TR05.Jet.Circuit.all_three,
    ``RankCompetition.TR05.Jet.Circuit.grab,
    ``RankCompetition.TR05.Jet.col_mem]),
  (``RankCompetition.TR05.Jet.Circuit.schedule_witness, [
    ``RankCompetition.TR05.Jet.Circuit.Layout.actual,
    ``RankCompetition.TR05.Jet.Circuit.Layout.simultaneous,
    ``RankCompetition.TR05.Jet.Circuit.Layout.total,
    ``RankCompetition.TR05.Jet.Circuit.Layout.Sent.sum_le,
    ``RankCompetition.TR05.Jet.Circuit.Layout.Sent.visible,
    ``RankCompetition.TR05.Jet.choose_parameter,
    ``RankCompetition.TR05.Jet.separate_rows]),
  (``RankCompetition.TR05.Jet.Circuit.schedule_fit, [
    ``RankCompetition.TR05.Jet.Circuit.schedule_witness,
    ``RankCompetition.TR05.Jet.lifted]),
  (``RankCompetition.TR05.Jet.Circuit.scheduled_equal, [
    ``RankCompetition.TR05.Jet.Circuit.EqualRows.zero,
    ``RankCompetition.TR05.Jet.Circuit.EqualRows.one,
    ``RankCompetition.TR05.Jet.Circuit.EqualRows.two,
    ``RankCompetition.TR05.Jet.Circuit.EqualRows.zero_high,
    ``RankCompetition.TR05.Jet.Circuit.EqualRows.one_high,
    ``RankCompetition.TR05.Jet.Circuit.EqualRows.two_caps]),
  (``RankCompetition.TR05.Jet.of_schedule, [
    ``RankCompetition.TR05.Jet.Circuit.schedule_witness,
    ``RankCompetition.TR05.Jet.Circuit.Layout.Valid.width_add,
    ``RankCompetition.TR05.Jet.Circuit.Layout.label_count,
    ``RankCompetition.TR05.Jet.below]),
  (``RankCompetition.TR05.Jet.equal_triple, [
    ``RankCompetition.TR05.Jet.of_schedule,
    ``RankCompetition.TR05.Jet.Circuit.scheduled_equal,
    ``RankCompetition.TR05.Radix.Mod6_6_6_13.rank,
    ``RankCompetition.TR05.four_all]),
  (``RankCompetition.TR05.Jet.all_equal, [
    ``RankCompetition.TR05.Jet.equal_triple,
    ``RankCompetition.TR05.Jet.equal_sides,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Duo.Large.fill, [
    ``RankCompetition.TR05.Jet.Duo.account,
    ``RankCompetition.TR05.Jet.Duo.pay,
    ``RankCompetition.TR05.Jet.Duo.load_sum,
    ``RankCompetition.TR05.Jet.Duo.period,
    ``RankCompetition.TR05.Jet.Duo.allowance,
    ``RankCompetition.TR05.Jet.Duo.first_cost]),
  (``RankCompetition.TR05.Jet.Duo.automatic, [
    ``RankCompetition.TR05.Jet.Duo.tripled]),
  (``RankCompetition.TR05.Jet.Duo.range, [
    ``RankCompetition.TR05.Jet.Duo.scale]),
  (``RankCompetition.TR05.Jet.Duo.Data.active_rank, [
    ``RankCompetition.TR05.Jet.Duo.Data.View.received,
    ``RankCompetition.TR05.Jet.Duo.Data.View.small,
    ``RankCompetition.TR05.Jet.Circuit.rich.stock]),
  (``RankCompetition.TR05.Jet.Duo.Data.combined, [
    ``RankCompetition.TR05.Jet.Duo.Data.active_rank,
    ``RankCompetition.TR05.Jet.Duo.Data.local_bound,
    ``RankCompetition.TR05.Jet.Duo.Data.global_load,
    ``RankCompetition.TR05.Jet.Duo.Data.holds,
    ``RankCompetition.TR05.Jet.Circuit.common]),
  (``RankCompetition.TR05.Jet.Duo.Data.Carried.visible, [
    ``RankCompetition.TR05.Jet.Duo.Data.between,
    ``RankCompetition.TR05.Jet.Duo.Data.within,
    ``RankCompetition.TR05.Jet.Duo.Data.constant,
    ``RankCompetition.TR05.Jet.Duo.Data.sent_x,
    ``RankCompetition.TR05.Jet.Duo.Data.sent_y]),
  (``RankCompetition.TR05.Jet.Duo.witness, [
    ``RankCompetition.TR05.Jet.Duo.Data.combined,
    ``RankCompetition.TR05.Jet.Duo.Data.Carried.visible,
    ``RankCompetition.TR05.Jet.Circuit.supply,
    ``RankCompetition.TR05.Jet.choose_parameter,
    ``RankCompetition.TR05.Jet.separate_rows]),
  (``RankCompetition.TR05.Jet.Duo.fit, [
    ``RankCompetition.TR05.Jet.Duo.witness,
    ``RankCompetition.TR05.Jet.lifted]),
  (``RankCompetition.TR05.Jet.of_allocation, [
    ``RankCompetition.TR05.Jet.Duo.witness,
    ``RankCompetition.TR05.Jet.Duo.Data.Valid.sum_len,
    ``RankCompetition.TR05.Jet.Duo.Data.Valid.few,
    ``RankCompetition.TR05.Jet.below]),
  (``RankCompetition.TR05.Jet.comparable, [
    ``RankCompetition.TR05.Jet.of_allocation,
    ``RankCompetition.TR05.Jet.Duo.automatic,
    ``RankCompetition.TR05.Jet.Duo.Large.fill,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.comparable_scale, [
    ``RankCompetition.TR05.Jet.comparable,
    ``RankCompetition.TR05.Jet.Duo.range]),
  (``RankCompetition.TR05.Jet.Replicate.ExistsAt.more, [
    ``RankCompetition.TR05.Jet.Replicate.copy_sum,
    ``RankCompetition.TR05.Jet.Replicate.copy_at,
    ``RankCompetition.TR05.Jet.add_mode]),
  (``RankCompetition.TR05.Jet.Replicate.ExistsAt.grid, [
    ``RankCompetition.TR05.Jet.Replicate.ExistsAt.more]),
  (``RankCompetition.TR05.Jet.Replicate.extend, [
    ``RankCompetition.TR05.Jet.Replicate.ExistsAt.down,
    ``RankCompetition.TR05.Jet.Replicate.ExistsAt.grid,
    ``RankCompetition.TR05.Jet.Replicate.repeat_count]),
  (``RankCompetition.TR05.Jet.Replicate.big_product, [
    ``RankCompetition.TR05.Jet.Replicate.extra,
    ``RankCompetition.TR05.Jet.Replicate.grow,
    ``RankCompetition.TR05.Jet.Replicate.at_least]),
  (``RankCompetition.TR05.Jet.Replicate.core, [
    ``RankCompetition.TR05.Jet.Replicate.forced,
    ``RankCompetition.TR05.Jet.Duo.automatic,
    ``RankCompetition.TR05.Jet.Duo.Large.fill,
    ``RankCompetition.TR05.Jet.Duo.fit]),
  (``RankCompetition.TR05.Jet.of_square_bound, [
    ``RankCompetition.TR05.Jet.largest_range])]

private def expected9 : List (Name × List Name) := [
  (``RankCompetition.TR05.Jet.of_large_core, [
    ``RankCompetition.TR05.Jet.Replicate.big_product,
    ``RankCompetition.TR05.Jet.Replicate.extend,
    ``RankCompetition.TR05.Jet.Replicate.room,
    ``RankCompetition.TR05.Jet.of_square_bound,
    ``RankCompetition.TR05.Jet.of_frame]),
  (``RankCompetition.TR05.Jet.comparable_all, [
    ``RankCompetition.TR05.Jet.of_large_core,
    ``RankCompetition.TR05.Jet.Replicate.core,
    ``RankCompetition.TR05.four_all,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.three_largest, [
    ``RankCompetition.TR05.Jet.comparable_all,
    ``RankCompetition.TR05.Jet.Duo.range]),
  (``RankCompetition.TR05.Jet.Duo.Data.active_overlap, [
    ``RankCompetition.TR05.Jet.Duo.reserve_end,
    ``RankCompetition.TR05.Jet.Duo.Data.View.shell_rank,
    ``RankCompetition.TR05.Jet.Duo.Data.View.small,
    ``RankCompetition.TR05.Jet.Duo.Data.unused_end,
    ``RankCompetition.TR05.Jet.Duo.Data.avoid]),
  (``RankCompetition.TR05.Jet.Duo.Narrow.fill, [
    ``RankCompetition.TR05.Jet.Duo.shifted,
    ``RankCompetition.TR05.Jet.Duo.account,
    ``RankCompetition.TR05.Jet.Duo.pay,
    ``RankCompetition.TR05.Jet.Duo.load_sum]),
  (``RankCompetition.TR05.Jet.Duo.balanced, [
    ``RankCompetition.TR05.Jet.Duo.balanced_floor]),
  (``RankCompetition.TR05.Jet.Replicate.of_pair, [
    ``RankCompetition.TR05.Jet.Duo.fit,
    ``RankCompetition.TR05.Jet.Duo.Data.active_overlap]),
  (``RankCompetition.TR05.Jet.Replicate.two_long, [
    ``RankCompetition.TR05.Jet.Replicate.of_pair,
    ``RankCompetition.TR05.Jet.Replicate.pair_volume,
    ``RankCompetition.TR05.Jet.Duo.balanced,
    ``RankCompetition.TR05.Jet.Duo.Narrow.fill]),
  (``RankCompetition.TR05.Jet.of_narrow_core, [
    ``RankCompetition.TR05.Jet.Replicate.big_product,
    ``RankCompetition.TR05.Jet.Replicate.extend,
    ``RankCompetition.TR05.Jet.of_square_bound,
    ``RankCompetition.TR05.Jet.of_frame]),
  (``RankCompetition.TR05.Jet.long_pair, [
    ``RankCompetition.TR05.Jet.of_narrow_core,
    ``RankCompetition.TR05.Jet.Replicate.two_long,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Twin.equal_tail, [
    ``RankCompetition.TR05.Jet.Twin.quarters,
    ``RankCompetition.TR05.Jet.Twin.caps,
    ``RankCompetition.TR05.Jet.Twin.route,
    ``RankCompetition.TR05.Jet.Twin.spare_one,
    ``RankCompetition.TR05.Jet.Twin.spare_three]),
  (``RankCompetition.TR05.Jet.Twin.tiny_core, [
    ``RankCompetition.TR05.Jet.Twin.equal_tail,
    ``RankCompetition.TR05.Jet.Circuit.schedule_fit]),
  (``RankCompetition.TR05.Jet.Twin.main_core, [
    ``RankCompetition.TR05.Jet.Twin.all_pairs,
    ``RankCompetition.TR05.Jet.Twin.equal_wide,
    ``RankCompetition.TR05.Jet.Replicate.of_pair]),
  (``RankCompetition.TR05.Jet.Twin.climb, [
    ``RankCompetition.TR05.Jet.Twin.ceiling,
    ``RankCompetition.TR05.Jet.Twin.base_cost,
    ``RankCompetition.TR05.Jet.Twin.next_le,
    ``RankCompetition.TR05.Jet.Replicate.ExistsAt.more,
    ``RankCompetition.TR05.Jet.Replicate.ExistsAt.down]),
  (``RankCompetition.TR05.Jet.Twin.small_choice, [
    ``RankCompetition.TR05.Jet.Twin.single,
    ``RankCompetition.TR05.Jet.Twin.fourth,
    ``RankCompetition.TR05.Jet.Twin.nearest,
    ``RankCompetition.TR05.Jet.Twin.rise,
    ``RankCompetition.TR05.Jet.Twin.tiny,
    ``RankCompetition.TR05.Jet.Twin.many,
    ``RankCompetition.TR05.Jet.Twin.quadratic,
    ``RankCompetition.TR05.Jet.Twin.climb]),
  (``RankCompetition.TR05.Jet.Twin.few, [
    ``RankCompetition.TR05.Jet.Twin.small_choice,
    ``RankCompetition.TR05.Jet.Twin.tiny_core,
    ``RankCompetition.TR05.Jet.largest,
    ``RankCompetition.TR05.Jet.of_square_bound,
    ``RankCompetition.TR05.Jet.of_frame]),
  (``RankCompetition.TR05.Jet.Twin.wide, [
    ``RankCompetition.TR05.Jet.Twin.main_core,
    ``RankCompetition.TR05.Jet.of_narrow_core,
    ``RankCompetition.TR05.Jet.of_large_core]),
  (``RankCompetition.TR05.Jet.tied_max, [
    ``RankCompetition.TR05.Jet.Twin.few,
    ``RankCompetition.TR05.Jet.Twin.wide,
    ``RankCompetition.TR05.Jet.Twin.choose_axes,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Circuit.Layout.beside, [
    ``RankCompetition.TR05.Jet.Circuit.Layout.Seen.rim,
    ``RankCompetition.TR05.Jet.Circuit.rim_rank,
    ``RankCompetition.TR05.Jet.Circuit.Layout.gate,
    ``RankCompetition.TR05.Jet.Circuit.Layout.free,
    ``RankCompetition.TR05.Jet.Duo.reserve_diag]),
  (``RankCompetition.TR05.Jet.Twin.Check.sound_relay, [
    ``RankCompetition.TR05.Jet.Twin.Check.all,
    ``RankCompetition.TR05.Jet.Twin.Check.mass,
    ``RankCompetition.TR05.Jet.Circuit.EqualRows.rotate_ne]),
  (``RankCompetition.TR05.Jet.Twin.Check.sound_plain, [
    ``RankCompetition.TR05.Jet.Circuit.EqualRows.count,
    ``RankCompetition.TR05.Jet.Circuit.EqualRows.rotate_cases,
    ``RankCompetition.TR05.Jet.Circuit.EqualRows.route_size]),
  (``RankCompetition.TR05.Jet.Twin.Check.sound_test, [
    ``RankCompetition.TR05.Jet.Twin.Check.sound_plain,
    ``RankCompetition.TR05.Jet.Twin.Check.sound_relay,
    ``RankCompetition.TR05.Jet.Twin.Check.sound_slim,
    ``RankCompetition.TR05.Jet.Twin.Check.sound_listed,
    ``RankCompetition.TR05.Jet.Twin.Check.solve6_10]),
  (``RankCompetition.TR05.Jet.Twin.Check.known, [
    ``RankCompetition.TR05.Jet.Twin.Check.covered,
    ``RankCompetition.TR05.Jet.Twin.Check.pages_ok,
    ``RankCompetition.TR05.Jet.Twin.Check.simple,
    ``RankCompetition.TR05.Jet.Twin.Check.scan_ok,
    ``RankCompetition.TR05.Jet.Twin.Check.sound_test,
    ``RankCompetition.TR05.Jet.Twin.all_pairs,
    ``RankCompetition.TR05.Jet.Twin.equal_tail]),
  (``RankCompetition.TR05.Jet.Twin.at_top, [
    ``RankCompetition.TR05.Jet.Twin.Check.known,
    ``RankCompetition.TR05.Jet.Twin.use_schedule,
    ``RankCompetition.TR05.Jet.Twin.use_either,
    ``RankCompetition.TR05.Jet.Duo.fit,
    ``RankCompetition.TR05.Jet.Circuit.Layout.beside,
    ``RankCompetition.TR05.Jet.Circuit.scheduled_equal]),
  (``RankCompetition.TR05.Jet.Twin.full_triple, [
    ``RankCompetition.TR05.Jet.Twin.at_top,
    ``RankCompetition.TR05.Jet.equal_triple,
    ``RankCompetition.TR05.Jet.of_frame]),
  (``RankCompetition.TR05.Jet.Twin.substantial, [
    ``RankCompetition.TR05.Jet.Twin.at_top,
    ``RankCompetition.TR05.Jet.of_large_core]),
  (``RankCompetition.TR05.Jet.two_equal_largest_triple, [
    ``RankCompetition.TR05.Jet.Twin.full_triple,
    ``RankCompetition.TR05.Jet.Twin.choose_axes,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Twin.grow, [
    ``RankCompetition.TR05.Jet.Twin.assemble,
    ``RankCompetition.TR05.Jet.Twin.union_one,
    ``RankCompetition.TR05.Jet.Twin.union_frame,
    ``RankCompetition.TR05.Jet.add_mode,
    ``RankCompetition.TR05.Jet.Replicate.ExistsAt.down]),
  (``RankCompetition.TR05.Jet.Twin.Test.walk, [
    ``RankCompetition.TR05.Jet.Twin.Test.all_after,
    ``RankCompetition.TR05.Jet.Twin.Test.grow_past,
    ``RankCompetition.TR05.Jet.Replicate.grow,
    ``RankCompetition.TR05.Jet.Twin.Check.all]),
  (``RankCompetition.TR05.Jet.Twin.Test.run_ok, [
    ``RankCompetition.TR05.Jet.Twin.grow,
    ``RankCompetition.TR05.Jet.Twin.Test.Axes.count]),
  (``RankCompetition.TR05.Jet.Twin.trim_six, [
    ``RankCompetition.TR05.Jet.Twin.ok_six,
    ``RankCompetition.TR05.Jet.Circuit.schedule_fit,
    ``RankCompetition.TR05.Jet.FullFrame.restrict]),
  (``RankCompetition.TR05.Jet.Twin.Test.entry, [
    ``RankCompetition.TR05.Jet.Twin.trim_six,
    ``RankCompetition.TR05.Jet.Twin.at_top,
    ``RankCompetition.TR05.Jet.Twin.Check.rows_plain,
    ``RankCompetition.TR05.Jet.Twin.empty_marks]),
  (``RankCompetition.TR05.Jet.Twin.Test.from_run, [
    ``RankCompetition.TR05.Jet.Twin.Test.run_ok,
    ``RankCompetition.TR05.Jet.Twin.Test.entry]),
  (``RankCompetition.TR05.Jet.Twin.repeat_wide, [
    ``RankCompetition.TR05.Jet.Twin.wide_margin,
    ``RankCompetition.TR05.Jet.Twin.slack,
    ``RankCompetition.TR05.Jet.Twin.climb]),
  (``RankCompetition.TR05.Jet.Twin.middle, [
    ``RankCompetition.TR05.Jet.Twin.repeat_wide,
    ``RankCompetition.TR05.Jet.Twin.giant,
    ``RankCompetition.TR05.Jet.Twin.pair_estimate,
    ``RankCompetition.TR05.Jet.Twin.tiny,
    ``RankCompetition.TR05.Jet.Twin.single]),
  (``RankCompetition.TR05.Jet.Twin.tall, [
    ``RankCompetition.TR05.Jet.Twin.middle,
    ``RankCompetition.TR05.Jet.Twin.four_basis,
    ``RankCompetition.TR05.Jet.Twin.transpose_cost,
    ``RankCompetition.TR05.Jet.of_square_bound]),
  (``RankCompetition.TR05.Jet.Twin.from_test, [
    ``RankCompetition.TR05.Jet.Twin.small_mixed,
    ``RankCompetition.TR05.Radix.Mod2_6_6_6_25.rank,
    ``RankCompetition.TR05.Jet.Twin.Test.from_run,
    ``RankCompetition.TR05.Jet.Twin.transpose_cost]),
  (``RankCompetition.TR05.Jet.equal_maximum, [
    ``RankCompetition.TR05.Jet.Twin.from_test,
    ``RankCompetition.TR05.Jet.Twin.Test.walk,
    ``RankCompetition.TR05.Jet.Twin.Test.checked,
    ``RankCompetition.TR05.Jet.Twin.Test.part5,
    ``RankCompetition.TR05.Jet.Twin.Test.part60,
    ``RankCompetition.TR05.Jet.Twin.tall,
    ``RankCompetition.TR05.Jet.Twin.substantial,
    ``RankCompetition.TR05.Jet.two_equal_largest_triple,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Duo.reserve_end, [
    ``RankCompetition.TR05.Jet.Duo.read_end]),
  (``RankCompetition.TR05.Jet.Triangle.Sizes.pack, [
    ``RankCompetition.TR05.Jet.Duo.first_cost,
    ``RankCompetition.TR05.Jet.Duo.load_sum,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.pair]),
  (``RankCompetition.TR05.Jet.Triangle.Sizes.both, [
    ``RankCompetition.TR05.Jet.Triangle.Sizes.pack,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.digits,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.pay]),
  (``RankCompetition.TR05.Jet.Triangle.Sizes.route, [
    ``RankCompetition.TR05.Jet.Triangle.Sizes.both,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.steady]),
  (``RankCompetition.TR05.Jet.Triangle.Sizes.short, [
    ``RankCompetition.TR05.Jet.Triangle.small_0,
    ``RankCompetition.TR05.Jet.Triangle.small_1,
    ``RankCompetition.TR05.Jet.Triangle.small_2,
    ``RankCompetition.TR05.Jet.Triangle.small_3,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.bounds,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.remainder]),
  (``RankCompetition.TR05.Jet.Triangle.Sizes.big, [
    ``RankCompetition.TR05.Jet.Triangle.Sizes.short,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.route,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.large_y,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.narrow,
    ``RankCompetition.TR05.Jet.Duo.Narrow.fill]),
  (``RankCompetition.TR05.Jet.Triangle.Sizes.card_ok, [
    ``RankCompetition.TR05.Jet.Triangle.Sizes.smooth_ok,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.fixed,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.run,
    ``RankCompetition.TR05.Jet.Triangle.rare_ok]),
  (``RankCompetition.TR05.Jet.Triangle.checked, [
    ``RankCompetition.TR05.Jet.Triangle.swept,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.limits,
    ``RankCompetition.TR05.Jet.Triangle.range2,
    ``RankCompetition.TR05.Jet.Triangle.range23,
    ``RankCompetition.TR05.Jet.Triangle.range230,
    ``RankCompetition.TR05.Jet.Triangle.check,
    ``RankCompetition.TR05.Jet.Triangle.strip,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.card_ok]),
  (``RankCompetition.TR05.Jet.Triangle.fit, [
    ``RankCompetition.TR05.Jet.Twin.use_either,
    ``RankCompetition.TR05.Jet.Replicate.of_pair,
    ``RankCompetition.TR05.Jet.Duo.Data.active_overlap]),
  (``RankCompetition.TR05.Jet.Triangle.triple, [
    ``RankCompetition.TR05.Jet.Triangle.fit,
    ``RankCompetition.TR05.Jet.Triangle.from_table,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.big,
    ``RankCompetition.TR05.Jet.Triangle.Sizes.medium,
    ``RankCompetition.TR05.Jet.Triangle.single_exception,
    ``RankCompetition.TR05.Radix.Mod8_8_9_25.rank,
    ``RankCompetition.TR05.Jet.of_frame]),
  (``RankCompetition.TR05.Jet.triangle_three, [
    ``RankCompetition.TR05.Jet.Triangle.triple,
    ``RankCompetition.TR05.Jet.Triangle.checked,
    ``RankCompetition.TR05.Jet.two_equal_largest_triple,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.triangle_many, [
    ``RankCompetition.TR05.Jet.Triangle.many,
    ``RankCompetition.TR05.Jet.Triangle.checked,
    ``RankCompetition.TR05.Jet.of_large_core,
    ``RankCompetition.TR05.Jet.equal_maximum,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Binomial.certified, [
    ``RankCompetition.TR05.Jet.Binomial.row_correct,
    ``RankCompetition.TR05.Jet.Binomial.read_at,
    ``RankCompetition.TR05.Radix.Residue.sound]),
  (``RankCompetition.TR05.Jet.Binomial.one_block, [
    ``RankCompetition.TR05.Jet.Binomial.angular_sum,
    ``RankCompetition.TR05.Jet.Binomial.angle_read]),
  (``RankCompetition.TR05.Jet.Binomial.produce, [
    ``RankCompetition.TR05.Jet.Binomial.one_block,
    ``RankCompetition.TR05.Jet.Binomial.biject,
    ``RankCompetition.TR05.Radix.cell]),
  (``RankCompetition.TR05.Jet.Triangle.Lift.mark_ok, [
    ``RankCompetition.TR05.Jet.Binomial.Mark4_4_6_7.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark5_5_8_11.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark4_6_7_10.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark5_6_8_12.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark6_6_8_15.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark4_7_9_12.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark6_7_12_18.result,
    ``RankCompetition.TR05.Jet.Binomial.certified]),
  (``RankCompetition.TR05.Jet.Triangle.Lift.local_frame, [
    ``RankCompetition.TR05.Jet.Triangle.Lift.mark_ok,
    ``RankCompetition.TR05.Jet.Binomial.triple,
    ``RankCompetition.TR05.Jet.Twin.use_schedule]),
  (``RankCompetition.TR05.Jet.Triangle.Lift.base_test, [
    ``RankCompetition.TR05.Jet.Triangle.Lift.enter,
    ``RankCompetition.TR05.Jet.Triangle.Lift.local_frame,
    ``RankCompetition.TR05.Jet.Triangle.at_top]),
  (``RankCompetition.TR05.Jet.Triangle.Lift.exchange, [
    ``RankCompetition.TR05.Jet.Twin.grow,
    ``RankCompetition.TR05.Jet.Triangle.Lift.local_frame]),
  (``RankCompetition.TR05.Jet.Triangle.Lift.tested, [
    ``RankCompetition.TR05.Jet.Triangle.Lift.panel3,
    ``RankCompetition.TR05.Jet.Triangle.Lift.panel84,
    ``RankCompetition.TR05.Jet.Triangle.Lift.segment]),
  (``RankCompetition.TR05.Jet.Triangle.Lift.check_rows, [
    ``RankCompetition.TR05.Jet.Triangle.Lift.swap_ok,
    ``RankCompetition.TR05.Jet.Triangle.Lift.run_ok,
    ``RankCompetition.TR05.Jet.Triangle.Lift.base_test]),
  (``RankCompetition.TR05.Jet.Triangle.Lift.scale, [
    ``RankCompetition.TR05.Jet.Triangle.Lift.repeat_all,
    ``RankCompetition.TR05.Jet.Triangle.Lift.easy_margin,
    ``RankCompetition.TR05.Jet.Triangle.Lift.long_margin,
    ``RankCompetition.TR05.Jet.Triangle.Lift.fourth,
    ``RankCompetition.TR05.Jet.Triangle.Lift.over,
    ``RankCompetition.TR05.Jet.Twin.climb])]

private def expected10 : List (Name × List Name) := [
  (``RankCompetition.TR05.Jet.Triangle.Lift.finite_range, [
    ``RankCompetition.TR05.Jet.Triangle.Lift.walk,
    ``RankCompetition.TR05.Jet.Triangle.Lift.check_rows,
    ``RankCompetition.TR05.Jet.Triangle.checked,
    ``RankCompetition.TR05.Jet.Twin.transpose_cost]),
  (``RankCompetition.TR05.Jet.Triangle.Lift.varying, [
    ``RankCompetition.TR05.Jet.Triangle.Lift.scale,
    ``RankCompetition.TR05.Jet.Triangle.Lift.enter,
    ``RankCompetition.TR05.Jet.of_square_bound]),
  (``RankCompetition.TR05.Jet.Triangle.Lift.sorted, [
    ``RankCompetition.TR05.Jet.Triangle.Lift.finite_range,
    ``RankCompetition.TR05.Jet.Triangle.Lift.varying,
    ``RankCompetition.TR05.Jet.Triangle.triple,
    ``RankCompetition.TR05.Jet.Triangle.Lift.tested,
    ``RankCompetition.TR05.Jet.of_large_core]),
  (``RankCompetition.TR05.Jet.triangle_axes, [
    ``RankCompetition.TR05.Jet.equal_maximum,
    ``RankCompetition.TR05.Jet.Triangle.Lift.sorted,
    ``RankCompetition.TR05.Jet.Twin.choose_axes]),
  (``RankCompetition.TR05.Jet.triangle_all, [
    ``RankCompetition.TR05.Jet.triangle_axes,
    ``RankCompetition.TR05.Jet.Triangle.Lift.swap_ok,
    ``RankCompetition.TR05.Jet.Triangle.Lift.mark_ok,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Terminal.canRead, [
    ``RankCompetition.TR05.Jet.Terminal.hasFrame,
    ``RankCompetition.TR05.Jet.Terminal.Scalar.trial_independent,
    ``RankCompetition.TR05.Jet.Terminal.HasFrame.canRead]),
  (``RankCompetition.TR05.Jet.Terminal.hidden, [
    ``RankCompetition.TR05.Jet.Terminal.measure,
    ``RankCompetition.TR05.Jet.Terminal.canRead,
    ``RankCompetition.TR05.Jet.Terminal.Hidden.vacancies]),
  (``RankCompetition.TR05.Jet.Terminal.View.pieces, [
    ``RankCompetition.TR05.Jet.Terminal.View.residual,
    ``RankCompetition.TR05.Jet.Terminal.View.pay]),
  (``RankCompetition.TR05.Jet.Terminal.one_trial, [
    ``RankCompetition.TR05.Jet.Terminal.hidden,
    ``RankCompetition.TR05.Jet.Terminal.shelf,
    ``RankCompetition.TR05.Jet.Terminal.gain,
    ``RankCompetition.TR05.Jet.Terminal.plain,
    ``RankCompetition.TR05.Jet.Terminal.View.full,
    ``RankCompetition.TR05.Jet.Terminal.View.pieces]),
  (``RankCompetition.TR05.Jet.Terminal.together, [
    ``RankCompetition.TR05.Jet.Terminal.Cycle.firm_view,
    ``RankCompetition.TR05.Jet.Terminal.Cycle.firm_front,
    ``RankCompetition.TR05.Jet.Circuit.firm_along]),
  (``RankCompetition.TR05.Jet.Terminal.Carries.pairs, [
    ``RankCompetition.TR05.Jet.Terminal.Carries.left,
    ``RankCompetition.TR05.Jet.Terminal.Carries.right,
    ``RankCompetition.TR05.Jet.Terminal.route_coeff]),
  (``RankCompetition.TR05.Jet.Terminal.routed, [
    ``RankCompetition.TR05.Jet.Terminal.Carries.along,
    ``RankCompetition.TR05.Jet.Terminal.PairMoves.cell,
    ``RankCompetition.TR05.Jet.Terminal.Carries.pairs]),
  (``RankCompetition.TR05.Jet.Terminal.Cycle.Streams.rank, [
    ``RankCompetition.TR05.Jet.Terminal.Cycle.Valid.total,
    ``RankCompetition.TR05.Jet.Terminal.firstPass,
    ``RankCompetition.TR05.Jet.Terminal.lastPass,
    ``RankCompetition.TR05.Jet.Terminal.routed,
    ``RankCompetition.TR05.Jet.Terminal.balance,
    ``RankCompetition.TR05.Jet.Terminal.trailing,
    ``RankCompetition.TR05.Jet.separate_rows]),
  (``RankCompetition.TR05.Jet.Terminal.witness, [
    ``RankCompetition.TR05.Jet.Terminal.Cycle.Streams.rank,
    ``RankCompetition.TR05.Jet.Terminal.together,
    ``RankCompetition.TR05.Jet.Terminal.one_trial,
    ``RankCompetition.TR05.Jet.Terminal.Cycle.Valid.assign,
    ``RankCompetition.TR05.Jet.Circuit.supply,
    ``RankCompetition.TR05.Jet.choose_parameter]),
  (``RankCompetition.TR05.Jet.Terminal.fit, [
    ``RankCompetition.TR05.Jet.Terminal.witness,
    ``RankCompetition.TR05.Jet.lifted]),
  (``RankCompetition.TR05.Jet.Terminal.three, [
    ``RankCompetition.TR05.Jet.Terminal.Three.budget,
    ``RankCompetition.TR05.Jet.Terminal.Three.valid]),
  (``RankCompetition.TR05.Jet.three_short_long, [
    ``RankCompetition.TR05.Jet.Terminal.three,
    ``RankCompetition.TR05.Jet.Terminal.witness,
    ``RankCompetition.TR05.Jet.below,
    ``RankCompetition.TR05.one_large_dichotomy]),
  (``RankCompetition.TR05.Jet.short_axis, [
    ``RankCompetition.TR05.Jet.three_short_long,
    ``RankCompetition.TR05.Jet.triangle_three,
    ``RankCompetition.TR05.Jet.Terminal.hidden,
    ``RankCompetition.TR05.Jet.Terminal.together,
    ``RankCompetition.TR05.Jet.Terminal.Cycle.Streams.rank,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Terminal.Net.hidden, [
    ``RankCompetition.TR05.Jet.Terminal.measure,
    ``RankCompetition.TR05.Jet.Terminal.canRead]),
  (``RankCompetition.TR05.Jet.Terminal.Net.Marked.full, [
    ``RankCompetition.TR05.Jet.Terminal.Net.Marked.all,
    ``RankCompetition.TR05.Jet.Terminal.Net.Marked.one,
    ``RankCompetition.TR05.Jet.Terminal.Net.Paid.uniform]),
  (``RankCompetition.TR05.Jet.Terminal.Net.Valid.main_trial, [
    ``RankCompetition.TR05.Jet.Terminal.Net.hidden,
    ``RankCompetition.TR05.Jet.Terminal.Net.allocate,
    ``RankCompetition.TR05.Jet.Terminal.Net.Marked.full,
    ``RankCompetition.TR05.Jet.Terminal.Net.View.add_pieces,
    ``RankCompetition.TR05.Jet.Terminal.Net.Valid.shelf]),
  (``RankCompetition.TR05.Jet.Terminal.Net.Valid.local_trial, [
    ``RankCompetition.TR05.Jet.Terminal.Net.Valid.main_trial,
    ``RankCompetition.TR05.Jet.Terminal.Net.fill]),
  (``RankCompetition.TR05.Jet.Terminal.Net.Streams.rank, [
    ``RankCompetition.TR05.Jet.Terminal.Net.Valid.sum_bill,
    ``RankCompetition.TR05.Jet.Terminal.Net.Streams.deliver,
    ``RankCompetition.TR05.Jet.Terminal.Net.Streams.receive,
    ``RankCompetition.TR05.Jet.Terminal.Net.Streams.second,
    ``RankCompetition.TR05.Jet.Terminal.Net.leading,
    ``RankCompetition.TR05.Jet.Terminal.Net.trailing]),
  (``RankCompetition.TR05.Jet.Terminal.Net.witness, [
    ``RankCompetition.TR05.Jet.Terminal.Net.Streams.rank,
    ``RankCompetition.TR05.Jet.Terminal.Net.Valid.local_trial,
    ``RankCompetition.TR05.Jet.Terminal.Net.together,
    ``RankCompetition.TR05.Jet.Terminal.Net.firm_view,
    ``RankCompetition.TR05.Jet.choose_parameter,
    ``RankCompetition.TR05.Jet.Circuit.supply]),
  (``RankCompetition.TR05.Jet.Terminal.Net.fit, [
    ``RankCompetition.TR05.Jet.Terminal.Net.witness,
    ``RankCompetition.TR05.Jet.lifted]),
  (``RankCompetition.TR05.Jet.Terminal.Net.strip, [
    ``RankCompetition.TR05.Jet.Terminal.final_strip]),
  (``RankCompetition.TR05.Jet.Terminal.uniform_strip, [
    ``RankCompetition.TR05.Jet.Terminal.periodic_strip]),
  (``RankCompetition.TR05.Jet.of_network, [
    ``RankCompetition.TR05.Jet.Terminal.Net.witness,
    ``RankCompetition.TR05.Jet.below]),
  (``RankCompetition.TR05.Jet.near_limit, [
    ``RankCompetition.TR05.Jet.of_network,
    ``RankCompetition.TR05.Jet.Terminal.Net.strip,
    ``RankCompetition.TR05.Jet.Terminal.Net.View.pieces,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.cyclic_interval, [
    ``RankCompetition.TR05.Jet.of_network,
    ``RankCompetition.TR05.Jet.Terminal.periodic_strip,
    ``RankCompetition.TR05.Jet.Terminal.Net.together]),
  (``RankCompetition.TR05.Jet.divisible_interval, [
    ``RankCompetition.TR05.Jet.of_network,
    ``RankCompetition.TR05.Jet.Terminal.uniform_strip,
    ``RankCompetition.TR05.Jet.Terminal.Net.Valid.local_trial,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Terminal.Net.moved, [
    ``RankCompetition.TR05.Jet.Terminal.Net.tallRead,
    ``RankCompetition.TR05.Jet.Terminal.canRead,
    ``RankCompetition.TR05.Jet.Terminal.measure]),
  (``RankCompetition.TR05.Jet.Terminal.Net.flatSeed, [
    ``RankCompetition.TR05.Jet.Terminal.plain,
    ``RankCompetition.TR05.Jet.Terminal.Hidden.mark_basis]),
  (``RankCompetition.TR05.Jet.Terminal.Net.many_passive, [
    ``RankCompetition.TR05.Jet.Terminal.Net.choose_passive,
    ``RankCompetition.TR05.Jet.Circuit.free_grid]),
  (``RankCompetition.TR05.Jet.Terminal.Net.Flexible.complete, [
    ``RankCompetition.TR05.Jet.Terminal.Net.many_passive,
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.select,
    ``RankCompetition.TR05.Jet.Terminal.Net.LayoutAt.full,
    ``RankCompetition.TR05.Jet.Terminal.Net.extra_le]),
  (``RankCompetition.TR05.Jet.Terminal.Net.Flexible.local_trial, [
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.complete,
    ``RankCompetition.TR05.Jet.Terminal.Net.flatSeed,
    ``RankCompetition.TR05.Jet.Terminal.Net.moved,
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.shelf,
    ``RankCompetition.TR05.Jet.Terminal.Net.corner_gain,
    ``RankCompetition.TR05.Jet.Terminal.Net.LayoutAt.read]),
  (``RankCompetition.TR05.Jet.Terminal.Net.Streams.aggregate, [
    ``RankCompetition.TR05.Jet.Terminal.Net.fee,
    ``RankCompetition.TR05.Jet.Terminal.Net.Streams.compare,
    ``RankCompetition.TR05.Jet.Terminal.Net.accept_first,
    ``RankCompetition.TR05.Jet.Terminal.Net.accept_last,
    ``RankCompetition.TR05.Jet.separate_rows]),
  (``RankCompetition.TR05.Jet.Terminal.Net.Flexible.witness, [
    ``RankCompetition.TR05.Jet.Terminal.Net.Streams.aggregate,
    ``RankCompetition.TR05.Jet.Terminal.Net.simultaneously,
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.local_trial,
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.sum_charge,
    ``RankCompetition.TR05.Jet.choose_parameter,
    ``RankCompetition.TR05.Jet.Circuit.supply]),
  (``RankCompetition.TR05.Jet.Terminal.Net.Flexible.fit, [
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.witness,
    ``RankCompetition.TR05.Jet.lifted]),
  (``RankCompetition.TR05.Jet.Terminal.four_exact, [
    ``RankCompetition.TR05.Jet.Terminal.Four.network,
    ``RankCompetition.TR05.Jet.Terminal.Four.floor_bounds,
    ``RankCompetition.TR05.Jet.Terminal.Net.Valid.flexible,
    ``RankCompetition.TR05.Jet.Terminal.Four.one,
    ``RankCompetition.TR05.Jet.Terminal.Four.two]),
  (``RankCompetition.TR05.Jet.of_flexible, [
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.witness,
    ``RankCompetition.TR05.Jet.below]),
  (``RankCompetition.TR05.Jet.short_four_long, [
    ``RankCompetition.TR05.Jet.Terminal.four_exact,
    ``RankCompetition.TR05.Jet.of_flexible,
    ``RankCompetition.TR05.Jet.Binomial.Mark4_4_8_9.result,
    ``RankCompetition.TR05.Jet.Binomial.triple,
    ``RankCompetition.TR05.Jet.of_frame]),
  (``RankCompetition.TR05.Jet.short_four, [
    ``RankCompetition.TR05.Jet.short_four_long,
    ``RankCompetition.TR05.Jet.short_axis,
    ``RankCompetition.TR05.Jet.triangle_three,
    ``RankCompetition.TR05.Jet.Terminal.Net.many_passive,
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.witness,
    ``RankCompetition.TR05.Jet.Terminal.Net.fee,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Cluster.primary, [
    ``RankCompetition.TR05.Jet.Cluster.Primary.together,
    ``RankCompetition.TR05.Jet.Cluster.Primary.trial_independent,
    ``RankCompetition.TR05.Jet.Circuit.common]),
  (``RankCompetition.TR05.Jet.Cluster.secondary, [
    ``RankCompetition.TR05.Jet.Circuit.rich.stock]),
  (``RankCompetition.TR05.Jet.Cluster.Plan.Ready.local_test, [
    ``RankCompetition.TR05.Jet.Cluster.Plan.Ready.left_axes,
    ``RankCompetition.TR05.Jet.Cluster.Plan.Ready.arrivals,
    ``RankCompetition.TR05.Jet.Cluster.Plan.Ready.internals,
    ``RankCompetition.TR05.Jet.Cluster.Plan.fill,
    ``RankCompetition.TR05.Jet.Cluster.primary,
    ``RankCompetition.TR05.Jet.Cluster.secondary]),
  (``RankCompetition.TR05.Jet.Cluster.Plan.Ready.combined, [
    ``RankCompetition.TR05.Jet.Cluster.Plan.Ready.local_test,
    ``RankCompetition.TR05.Jet.Cluster.Plan.Ready.total_weight,
    ``RankCompetition.TR05.Jet.Cluster.Plan.firm_view,
    ``RankCompetition.TR05.Jet.Circuit.common]),
  (``RankCompetition.TR05.Jet.Cluster.witness, [
    ``RankCompetition.TR05.Jet.Cluster.Plan.Ready.combined,
    ``RankCompetition.TR05.Jet.Cluster.Plan.Carried.visible,
    ``RankCompetition.TR05.Jet.Cluster.Plan.within,
    ``RankCompetition.TR05.Jet.Cluster.Plan.between,
    ``RankCompetition.TR05.Jet.Circuit.supply,
    ``RankCompetition.TR05.Jet.choose_parameter]),
  (``RankCompetition.TR05.Jet.Cluster.fit, [
    ``RankCompetition.TR05.Jet.Cluster.witness,
    ``RankCompetition.TR05.Jet.lifted]),
  (``RankCompetition.TR05.Jet.Cluster.edge_ready, [
    ``RankCompetition.TR05.Jet.Cluster.even_edge,
    ``RankCompetition.TR05.Jet.Cluster.odd_edge,
    ``RankCompetition.TR05.Jet.Cluster.Even.build]),
  (``RankCompetition.TR05.Jet.Terminal.five_exact, [
    ``RankCompetition.TR05.Jet.Terminal.Five.network,
    ``RankCompetition.TR05.Jet.Terminal.Net.Valid.flexible]),
  (``RankCompetition.TR05.Jet.of_clusters, [
    ``RankCompetition.TR05.Jet.Cluster.witness,
    ``RankCompetition.TR05.Jet.below]),
  (``RankCompetition.TR05.Jet.short_five_long, [
    ``RankCompetition.TR05.Jet.of_clusters,
    ``RankCompetition.TR05.Jet.Cluster.edge_ready,
    ``RankCompetition.TR05.Jet.Terminal.five_exact,
    ``RankCompetition.TR05.Jet.of_flexible,
    ``RankCompetition.TR05.Jet.Binomial.Mark5_5_15_16.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark5_7_11_18.result,
    ``RankCompetition.TR05.Jet.Binomial.triple,
    ``RankCompetition.TR05.Radix.Residue.sound]),
  (``RankCompetition.TR05.Jet.short_five, [
    ``RankCompetition.TR05.Jet.short_five_long,
    ``RankCompetition.TR05.Jet.short_four,
    ``RankCompetition.TR05.Jet.triangle_three,
    ``RankCompetition.TR05.Jet.Cluster.witness,
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.witness,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Cluster.edge_even_three, [
    ``RankCompetition.TR05.Jet.Cluster.EdgeEven.Limits.split,
    ``RankCompetition.TR05.Jet.Cluster.EdgeEven.Limits.limits,
    ``RankCompetition.TR05.Jet.Cluster.EdgeEven.Limits.item,
    ``RankCompetition.TR05.Jet.Cluster.Batches.build]),
  (``RankCompetition.TR05.Jet.Cluster.edge_odd_three, [
    ``RankCompetition.TR05.Jet.Cluster.EdgeOdd.split,
    ``RankCompetition.TR05.Jet.Cluster.EdgeOdd.Rows.routes,
    ``RankCompetition.TR05.Jet.Cluster.EdgeOdd.Rows.bounds,
    ``RankCompetition.TR05.Jet.Cluster.Batches.build]),
  (``RankCompetition.TR05.Jet.Cluster.edge_wide, [
    ``RankCompetition.TR05.Jet.Cluster.edge_bounds,
    ``RankCompetition.TR05.Jet.Cluster.edge_even_three,
    ``RankCompetition.TR05.Jet.Cluster.edge_odd_three]),
  (``RankCompetition.TR05.Jet.wide_edge, [
    ``RankCompetition.TR05.Jet.of_clusters,
    ``RankCompetition.TR05.Jet.Cluster.edge_wide,
    ``RankCompetition.TR05.Jet.short_five,
    ``RankCompetition.TR05.Jet.triangle_three]),
  (``RankCompetition.TR05.Jet.Cluster.Split.Blocks.ready, [
    ``RankCompetition.TR05.Jet.Cluster.Split.Blocks.inward,
    ``RankCompetition.TR05.Jet.Cluster.Split.Blocks.outgoing,
    ``RankCompetition.TR05.Jet.Cluster.Batches.build]),
  (``RankCompetition.TR05.Jet.Cluster.Split.cyclic, [
    ``RankCompetition.TR05.Jet.Cluster.Split.two,
    ``RankCompetition.TR05.Jet.Cluster.Split.consecutive,
    ``RankCompetition.TR05.Jet.Cluster.Split.Blocks.ready,
    ``RankCompetition.TR05.Jet.Cluster.Split.small_carry,
    ``RankCompetition.TR05.Jet.Cluster.Split.pay,
    ``RankCompetition.TR05.Jet.Duo.account,
    ``RankCompetition.TR05.Jet.Duo.step])]

private def expected : List (Name × List Name) :=
  expected0 ++ expected1 ++ expected2 ++ expected3 ++ expected4 ++ expected5 ++ expected6 ++ expected7 ++ expected8 ++ expected9 ++ expected10 ++ [
  (``RankCompetition.TR05.Jet.Cluster.Split.realize, [
    ``RankCompetition.TR05.Jet.Cluster.Split.room,
    ``RankCompetition.TR05.Jet.Cluster.Split.cyclic]),
  (``RankCompetition.TR05.Jet.split_rows, [
    ``RankCompetition.TR05.Jet.of_clusters,
    ``RankCompetition.TR05.Jet.Cluster.Split.realize,
    ``RankCompetition.TR05.Jet.short_five,
    ``RankCompetition.TR05.Jet.triangle_three]),
  (``RankCompetition.TR05.Jet.split_quadratic, [
    ``RankCompetition.TR05.Jet.split_rows,
    ``RankCompetition.TR05.Jet.Cluster.Split.quadratic,
    ``RankCompetition.TR05.Jet.Cluster.Split.scaled]),
  (``RankCompetition.TR05.Jet.first_layer, [
    ``RankCompetition.TR05.Jet.wide_edge,
    ``RankCompetition.TR05.Jet.split_rows,
    ``RankCompetition.TR05.Jet.Cluster.Split.middle,
    ``RankCompetition.TR05.Jet.Cluster.edge_wide,
    ``RankCompetition.TR05.Jet.Cluster.Split.cyclic,
    ``RankCompetition.TR05.Jet.Cluster.witness,
    ``RankCompetition.TR05.Pair.angular,
    ``RankCompetition.TR05.Pair.infinite_of_test]),
  (``RankCompetition.TR05.Jet.Cluster.Packed.amount, [
    ``RankCompetition.TR05.Jet.Cluster.Packed.shift,
    ``RankCompetition.TR05.Jet.Cluster.Packed.get_succ,
    ``RankCompetition.TR05.Jet.Cluster.Packed.split]),
  (``RankCompetition.TR05.Jet.Cluster.Packed.Sheet.sound, [
    ``RankCompetition.TR05.Jet.Cluster.Packed.amount,
    ``RankCompetition.TR05.Jet.Cluster.Packed.Sheet.outgoing,
    ``RankCompetition.TR05.Jet.Cluster.Packed.Sheet.incoming,
    ``RankCompetition.TR05.Jet.Cluster.Batches.build]),
  (``RankCompetition.TR05.Jet.Cluster.Packed.edge_table, [
    ``RankCompetition.TR05.Jet.Cluster.Packed.check,
    ``RankCompetition.TR05.Jet.Cluster.Packed.Sheet.sound,
    ``RankCompetition.TR05.Jet.Cluster.Packed.segment6,
    ``RankCompetition.TR05.Jet.Cluster.Packed.segment77]),
  (``RankCompetition.TR05.Jet.Cluster.edge_mid_even, [
    ``RankCompetition.TR05.Jet.Cluster.MidEven.digits,
    ``RankCompetition.TR05.Jet.Cluster.MidEven.Range.pack2,
    ``RankCompetition.TR05.Jet.Cluster.MidEven.Range.pack3,
    ``RankCompetition.TR05.Jet.Cluster.MidEven.Range.pack4,
    ``RankCompetition.TR05.Jet.Cluster.MidEven.Model.ready,
    ``RankCompetition.TR05.Jet.Cluster.Batches.build]),
  (``RankCompetition.TR05.Jet.Cluster.edge_mid_odd_rank, [
    ``RankCompetition.TR05.Jet.Cluster.edge_mid_odd,
    ``RankCompetition.TR05.Jet.Cluster.MidOdd.dense_ready,
    ``RankCompetition.TR05.Jet.Cluster.MidOdd.Bounds.sparse_ready,
    ``RankCompetition.TR05.Jet.Cluster.MidOdd.Fits.build,
    ``RankCompetition.TR05.Jet.Cluster.Batches.build]),
  (``RankCompetition.TR05.Jet.Cluster.edge_all, [
    ``RankCompetition.TR05.Jet.Cluster.edge_mid_even,
    ``RankCompetition.TR05.Jet.Cluster.edge_mid_odd_rank,
    ``RankCompetition.TR05.Jet.Cluster.edge_wide,
    ``RankCompetition.TR05.Jet.Cluster.Packed.edge_table]),
  (``RankCompetition.TR05.Jet.projective_frontier, [
    ``RankCompetition.TR05.Jet.Cluster.edge_all,
    ``RankCompetition.TR05.Jet.of_clusters,
    ``RankCompetition.TR05.Jet.short_five,
    ``RankCompetition.TR05.Jet.Cluster.witness]),
  (``RankCompetition.TR05.Jet.triangle_projective_three, [
    ``RankCompetition.TR05.Jet.projective_frontier,
    ``RankCompetition.TR05.Jet.triangle_three,
    ``RankCompetition.TR05.Jet.Cluster.Packed.Sheet.sound,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.binary_edge, [
    ``RankCompetition.TR05.Jet.BinaryEdge.ordinary,
    ``RankCompetition.TR05.Jet.BinaryEdge.room,
    ``RankCompetition.TR05.Jet.transpose_axis]),
  (``RankCompetition.TR05.Jet.Edge.options, [
    ``RankCompetition.TR05.Jet.Edge.spread,
    ``RankCompetition.TR05.Jet.Edge.select,
    ``RankCompetition.TR05.Jet.Edge.large,
    ``RankCompetition.TR05.Jet.Edge.table,
    ``RankCompetition.TR05.Jet.Edge.walk,
    ``RankCompetition.TR05.Jet.Edge.grow_tall,
    ``RankCompetition.TR05.Jet.Edge.regular,
    ``RankCompetition.TR05.Jet.Edge.choose_range,
    ``RankCompetition.TR05.Jet.Edge.small_lift,
    ``RankCompetition.TR05.Jet.Edge.climb_from]),
  (``RankCompetition.TR05.Jet.Edge.half_frame, [
    ``RankCompetition.TR05.Jet.Edge.half,
    ``RankCompetition.TR05.Jet.Edge.lane_half,
    ``RankCompetition.TR05.Jet.Triangle.straight]),
  (``RankCompetition.TR05.Jet.Edge.drop_fit, [
    ``RankCompetition.TR05.Jet.Edge.half_frame,
    ``RankCompetition.TR05.Jet.Edge.exception,
    ``RankCompetition.TR05.Jet.Binomial.Mark3_6_8_9.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark3_8_10_12.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark3_10_12_15.result,
    ``RankCompetition.TR05.Jet.Binomial.triple,
    ``RankCompetition.TR05.Jet.Twin.grow]),
  (``RankCompetition.TR05.Jet.Edge.paired_single, [
    ``RankCompetition.TR05.Jet.MaxAxis.three_ordinary,
    ``RankCompetition.TR05.Jet.transpose_axis]),
  (``RankCompetition.TR05.Jet.Edge.strict_long, [
    ``RankCompetition.TR05.Jet.Edge.options,
    ``RankCompetition.TR05.Jet.Edge.drop_fit,
    ``RankCompetition.TR05.Jet.Edge.paired_single,
    ``RankCompetition.TR05.Jet.Twin.use_reach,
    ``RankCompetition.TR05.Jet.of_square_bound,
    ``RankCompetition.TR05.Jet.Twin.transpose_cost]),
  (``RankCompetition.TR05.Jet.strict_balance, [
    ``RankCompetition.TR05.Jet.below_half,
    ``RankCompetition.TR05.Jet.Edge.ordered,
    ``RankCompetition.TR05.Jet.Edge.strict_long,
    ``RankCompetition.TR05.Jet.triangle_axes,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.projective_axes, [
    ``RankCompetition.TR05.Jet.Edge.triangle,
    ``RankCompetition.TR05.Jet.Edge.single_binary,
    ``RankCompetition.TR05.Jet.binary_edge,
    ``RankCompetition.TR05.Jet.projective_frontier,
    ``RankCompetition.TR05.Jet.below_half,
    ``RankCompetition.TR05.Jet.Cluster.Packed.edge_table,
    ``RankCompetition.TR05.Pair.infinite_of_test,
    ``RankCompetition.TR05.Pair.angular]),
  (``RankCompetition.TR05.Jet.Terminal.odd_half, [
    ``RankCompetition.TR05.Jet.Terminal.OddHalf.flexible,
    ``RankCompetition.TR05.Jet.Terminal.OddHalf.residual]),
  (``RankCompetition.TR05.Jet.Edge.Balance.upper_half, [
    ``RankCompetition.TR05.Jet.Terminal.odd_half,
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.fit,
    ``RankCompetition.TR05.Jet.Edge.half_frame]),
  (``RankCompetition.TR05.Jet.Edge.Balance.grow_half, [
    ``RankCompetition.TR05.Jet.Edge.Balance.cost,
    ``RankCompetition.TR05.Jet.Edge.Balance.spare,
    ``RankCompetition.TR05.Jet.Replicate.ExistsAt.more,
    ``RankCompetition.TR05.Jet.Replicate.ExistsAt.down]),
  (``RankCompetition.TR05.Jet.Edge.Balance.full, [
    ``RankCompetition.TR05.Jet.Edge.Balance.grow_half,
    ``RankCompetition.TR05.Jet.Edge.Balance.upper_half,
    ``RankCompetition.TR05.Jet.Replicate.ExistsAt.grid]),
  (``RankCompetition.TR05.Jet.Edge.Balance.small_range, [
    ``RankCompetition.TR05.Jet.Edge.Balance.first,
    ``RankCompetition.TR05.Jet.Edge.Balance.checked,
    ``RankCompetition.TR05.Jet.Edge.Balance.walk,
    ``RankCompetition.TR05.Jet.Edge.Balance.run_ok,
    ``RankCompetition.TR05.Jet.Edge.Balance.flag_ok,
    ``RankCompetition.TR05.Jet.Binomial.Mark3_3_6_5.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark5_5_12_13.result]),
  (``RankCompetition.TR05.Jet.Edge.Balance.center, [
    ``RankCompetition.TR05.Jet.Edge.Balance.full,
    ``RankCompetition.TR05.Jet.Edge.Balance.small_range,
    ``RankCompetition.TR05.Jet.Twin.use_reach,
    ``RankCompetition.TR05.Jet.of_square_bound,
    ``RankCompetition.TR05.Jet.Twin.transpose_cost]),
  (``RankCompetition.TR05.Jet.at_half, [
    ``RankCompetition.TR05.Jet.Edge.Balance.center,
    ``RankCompetition.TR05.Jet.Edge.triangle,
    ``RankCompetition.TR05.Jet.below_half]),
  (``RankCompetition.TR05.Jet.balanced_all, [
    ``RankCompetition.TR05.Jet.at_half,
    ``RankCompetition.TR05.Jet.Edge.Balance.grow_half,
    ``RankCompetition.TR05.Jet.Edge.strict_long,
    ``RankCompetition.TR05.Jet.Terminal.odd_half,
    ``RankCompetition.TR05.Pair.angular,
    ``RankCompetition.TR05.Pair.infinite_of_test]),
  (``RankCompetition.TR05.Jet.Terminal.six_exact, [
    ``RankCompetition.TR05.Jet.Terminal.Six.network,
    ``RankCompetition.TR05.Jet.Terminal.Six.residue_zero,
    ``RankCompetition.TR05.Jet.Terminal.Six.residue_one,
    ``RankCompetition.TR05.Jet.Terminal.Six.residue_two,
    ``RankCompetition.TR05.Jet.Terminal.Six.residue_three,
    ``RankCompetition.TR05.Jet.Terminal.Six.residue_four,
    ``RankCompetition.TR05.Jet.Terminal.Six.residue_five,
    ``RankCompetition.TR05.Jet.Terminal.Net.strip]),
  (``RankCompetition.TR05.Jet.short_six_long, [
    ``RankCompetition.TR05.Jet.Terminal.six_exact,
    ``RankCompetition.TR05.Jet.of_flexible,
    ``RankCompetition.TR05.Jet.Binomial.Mark6_6_23_25.result,
    ``RankCompetition.TR05.Jet.Binomial.Mark6_6_24_25.result,
    ``RankCompetition.TR05.Jet.Binomial.triple,
    ``RankCompetition.TR05.Radix.Residue.sound]),
  (``RankCompetition.TR05.Jet.short_six, [
    ``RankCompetition.TR05.Jet.short_six_long,
    ``RankCompetition.TR05.Jet.short_five,
    ``RankCompetition.TR05.Jet.Edge.triangle,
    ``RankCompetition.TR05.Jet.Terminal.Net.Flexible.witness,
    ``RankCompetition.TR05.Pair.angular,
    ``RankCompetition.TR05.Pair.infinite_of_test])]

private def inProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i]!
  return (`RankCompetition).isPrefixOf m || (`StructureCompetition).isPrefixOf m || (`NLA).isPrefixOf m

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

set_option maxHeartbeats 18000000 in
run_cmd
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  let mut mods : Nat := 0
  let mut thms : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !(`RankCompetition).isPrefixOf m then continue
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
