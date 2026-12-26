import Lean
import Hist56.WordExclusions
import Hist56.FiniteFlags
import Hist56.Cuts
import Hist56.CanonicalSlots
import Hist56.Shape

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Hist56.Pricing, `Hist56.ThreeSquares, `Hist56.Planes, `Hist56.Seventh, `Hist56.Restored, `Hist56.WordExclusions, `Hist56.FiniteFlags, `Hist56.Cuts, `Hist56.RegisterPrefix, `Hist56.BasisData, `Hist56.CanonicalSlots, `Hist56.Shape].contains m then
      let mut proofs : Nat := 0
      let mut total : Nat := 0
      for name in data.constNames do
        let some ci := env.find? name | throwError "missing declaration {name}"
        total := total + 1
        if let .axiomInfo _ := ci then
          throwError "new axiom {name}"
        let axs ← collectAxioms name
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "nonstandard axiom {ax} in {name}"
        if ci.isTheorem then
          proofs := proofs + 1
          let deps := String.intercalate ", " (axs.toList.map toString)
          logInfo s!"V2THEOREM {m} {name} [{deps}]"
      logInfo s!"V2MODULE {m} {total} {proofs}"

#print axioms MF25.ChapterSix.RealHistory.pivot_slice_stable
#print axioms MF25.ChapterSix.RealHistory.pre_room
#print axioms MF25.ChapterSix.RealHistory.original_program_history56
#print axioms MF25.ChapterSix.ForcedHigh.distinct_row_price
#print axioms MF25.ChapterSix.ForcedHigh.forced_recovery
#print axioms MF25.ChapterSix.ForcedHigh.sharpen
#print axioms MF25.ChapterSix.ForcedHigh.exact56_bound
#print axioms MF25.ChapterSix.LowColumns.above_cut
#print axioms MF25.ChapterSix.LowColumns.cut_column
#print axioms MF25.ChapterSix.LowColumns.sharpen_all
#print axioms MF25.ChapterSix.LowColumns.exact56_bound_all
#print axioms MF25.ChapterSix.PackedBudget.packed_rank
#print axioms MF25.ChapterSix.PackedBudget.in_product
#print axioms MF25.ChapterSix.PackedBudget.family_degrees
#print axioms MF25.ChapterSix.PackedBudget.pack_column
#print axioms MF25.ChapterSix.PackedSupport.original_support
#print axioms MF25.ChapterSix.PackedSupport.degrees_exact
#print axioms MF25.ChapterSix.PackedSupport.original_column
#print axioms MF25.ChapterSix.PackedShapes.pivot_collision
#print axioms MF25.ChapterSix.PackedShapes.history_pivot
#print axioms MF25.ChapterSix.MainBudget.exact_budget
#print axioms MF25.ChapterSix.MainBudget.prefix_budget
#print axioms MF25.ChapterSix.MainBudget.original_eight
#print axioms MF25.ChapterSix.Table56.cash_eq
#print axioms MF25.ChapterSix.Table56.admit_shape
#print axioms MF25.ChapterSix.GramCharge.pay_basis
#print axioms MF25.ChapterSix.GramCharge.seven_four
#print axioms MF25.ChapterSix.Special20.high_symmetric
#print axioms MF25.ChapterSix.GramTail.two_last
#print axioms MF25.ChapterSix.GramTail.gram_product
#print axioms MF25.ChapterSix.GramTail.pay_products
#print axioms MF25.ChapterSix.Special20.quadratic_closes
#print axioms MF25.ChapterSix.Special20.independent_cost
#print axioms MF25.ChapterSix.Table56.complete
#print axioms MF25.ChapterSix.GramTail.erase_three_squares
#print axioms MF25.ChapterSix.Special20.special_terminal
#print axioms MF25.ChapterSix.Table56.sieveK_eq
#print axioms MF25.ChapterSix.RealHistory.saved_plane_funding
#print axioms MF25.ChapterSix.RealHistory.continue_funding
#print axioms MF25.ChapterSix.RealHistory.four_plane_histories_no_independent_output
#print axioms MF25.ChapterSix.RealHistory.four_plane_image_dependent
#print axioms MF25.ChapterSix.RealHistory.four_plane_image_null
#print axioms MF25.ChapterSix.RealHistory.four_plane_image_empty_interior
#print axioms MF25.ChapterSix.RealHistory.recorded_iff_walk
#print axioms MF25.ChapterSix.RealHistory.history_semialgebraic
#print axioms MF25.ChapterSix.RealHistory.four_plane_image_semialgebraic
#print axioms MF25.ChapterSix.RealHistory.four_plane_closure_thin
#print axioms MF25.ChapterSix.RealHistory.four_plane_closure_null
#print axioms MF25.ChapterSix.RealHistory.four_plane_closure_empty_interior
#print axioms MF25.ChapterSix.RealHistory.upper_plane_funding
#print axioms MF25.ChapterSix.RealHistory.finite_history_family_thin
#print axioms MF25.ChapterSix.RealHistory.upper_four_no_independent
#print axioms MF25.ChapterSix.RealHistory.upper_four_closure_thin
#print axioms MF25.ChapterSix.RealHistory.repeat24_funded
#print axioms MF25.ChapterSix.RealHistory.ten_plane_words_card
#print axioms MF25.ChapterSix.RealHistory.ten_plane_closure_thin
#print axioms MF25.ChapterSix.RealHistory.ten_plane_closure_null
#print axioms MF25.ChapterSix.RealHistory.ten_plane_closure_empty
#print axioms MF25.ChapterSix.RealHistory.power_jet
#print axioms MF25.ChapterSix.RealHistory.seventh_approximation
#print axioms MF25.ChapterSix.RealHistory.seventh_approx_dependent
#print axioms MF25.ChapterSix.RealHistory.seventh_level_dependent
#print axioms MF25.ChapterSix.RealHistory.allowed_suffix
#print axioms MF25.ChapterSix.RealHistory.twelve_words_card
#print axioms MF25.ChapterSix.RealHistory.twelve_seventh_closure_thin
#print axioms MF25.ChapterSix.RealHistory.twenty_two_distinct
#print axioms MF25.ChapterSix.RealHistory.twenty_two_closure_thin
#print axioms MF25.ChapterSix.RealHistory.twenty_two_measure_zero
#print axioms MF25.ChapterSix.RealHistory.ninth_dependent
#print axioms MF25.ChapterSix.RealHistory.first_dependent
#print axioms MF25.ChapterSix.RealHistory.fourteen_distinct
#print axioms MF25.ChapterSix.RealHistory.all_seventh_closure_thin
#print axioms MF25.ChapterSix.RealHistory.twenty_four_distinct
#print axioms MF25.ChapterSix.RealHistory.twenty_four_closure_thin
#print axioms MF25.ChapterSix.RealHistory.twenty_four_measure_zero
#print axioms MF25.ChapterSix.RealHistory.twenty_four_empty_interior
#print axioms MF25.ChapterSix.RealHistory.half_approximation
#print axioms MF25.ChapterSix.RealHistory.half_dependent
#print axioms MF25.ChapterSix.RealHistory.all_excluded_card
#print axioms MF25.ChapterSix.RealHistory.all_excluded_closure_thin
#print axioms MF25.ChapterSix.RealHistory.all_excluded_measure_zero
#print axioms MF25.ChapterSix.RealHistory.all_excluded_empty_interior
#print axioms MF25.ChapterSix.RealHistory.exact_partition
#print axioms MF25.ChapterSix.RealHistory.source_counts
#print axioms MF25.ChapterSix.RealHistory.early_root_dependent
#print axioms MF25.ChapterSix.RealHistory.original_exclusions_thin
#print axioms MF25.ChapterSix.RealHistory.restored_minus_32_thin
#print axioms MF25.ChapterSix.RealHistory.restored_minus_32_null
#print axioms MF25.ChapterSix.Table56.roster
#print axioms MF25.ChapterSix.UpperComplete.original_to_restored
#print axioms MF25.ChapterSix.UpperComplete.original_minus_32
#print axioms MF25.ChapterSix.UpperComplete.original_density_iff_words
#print axioms MF25.ChapterSix.UpperComplete.unlisted_word_thin
#print axioms MF25.ChapterSix.ZeroSlack.budget32
#print axioms MF25.ChapterSix.ZeroSlack.terminal32
#print axioms MF25.ChapterSix.ZeroSlack.exchange
#print axioms MF25.ChapterSix.ZeroSlack.terminal
#print axioms MF25.ChapterSix.ZeroSlack.history_iff_trail
#print axioms MF25.ChapterSix.ZeroSlack.flag32
#print axioms MF25.ChapterSix.Marked.relation_iff
#print axioms MF25.ChapterSix.ScalarFiber.generic_scalar
#print axioms MF25.ChapterSix.Marked.combined_thin
#print axioms MF25.ChapterSix.FlagFiber.stage_finite
#print axioms MF25.ChapterSix.FlagFiber.thirty_two_finite
#print axioms MF25.ChapterSix.Table56.cost_packed
#print axioms MF25.ChapterSix.Table56.leaf_gram
#print axioms MF25.ChapterSix.Table56.Stage53
#print axioms MF25.ChapterSix.Table56.deficit
#print axioms MF25.ChapterSix.Table56.illegal_prefix
#print axioms MF25.ChapterSix.Table56.L8_108
#print axioms MF25.ChapterSix.Table56.row5_53
#print axioms MF25.ChapterSix.HistoryJets.horizontal_eight_gate_program
#print axioms MF25.ChapterSix.HistoryJets.tilted_eight_gate_program
#print axioms MF25.ChapterSix.PhysicalWord.raw_as_written
#print axioms MF25.ChapterSix.PhysicalWord.raw_product_lift
#print axioms MF25.ChapterSix.PhysicalWord.actual_factor
#print axioms MF25.ChapterSix.PhysicalWord.cancellation_exact
#print axioms MF25.ChapterSix.PhysicalWord.listed_simple
#print axioms MF25.ChapterSix.PhysicalWord.representation
#print axioms MF25.ChapterSix.PhysicalWord.word_lifts_to_free
#print axioms MF25.ChapterSix.PhysicalWord.representation_clean
#print axioms MF25.ChapterSix.PhysicalWord.word_lifts_canonical
#print axioms MF25.ChapterSix.EightFlags.literal_profile
