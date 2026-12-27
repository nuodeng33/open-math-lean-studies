import TR03

open Lean

#print axioms TR03.schur
#print axioms TR03.x_attained
#print axioms TR03.le_x_iff
#print axioms TR03.y_compl
#print axioms TR03.x_le_y
#print axioms TR03.equality_iff
#print axioms TR03.menu_all
#print axioms TR03.strict_gap
#print axioms TR03.R_basic
#print axioms TR03.area_fourth
#print axioms TR03.projection_estimate
#print axioms TR03.spike_cap
#print axioms TR03.ratio_lower
#print axioms TR03.strict_spectrum
#print axioms TR03.proper_penalty
#print axioms TR03.simultaneous_gap
#print axioms TR03.rho_fold
#print axioms TR03.grouped_x
#print axioms TR03.Flat.lift
#print axioms TR03.delete_cost
#print axioms TR03.group_transfer
#print axioms TR03.spectrum_to_balanced
#print axioms TR03.precision_reduction
#print axioms TR03.sqrt_transfer
#print axioms TR03.menu_comparison
#print axioms TR03.priced_tail
#print axioms TR03.annihilator
#print axioms TR03.extend_balanced
#print axioms TR03.Reads.discard
#print axioms TR03.Reads.total
#print axioms TR03.walsh_comparison
#print axioms TR03.rho_shift
#print axioms TR03.noise_proved
#print axioms TR03.Rotates.reads
#print axioms TR03.covariance_to_balanced
#print axioms TR03.covariance_reduction
#print axioms TR03.balanced_reduction
#print axioms TR03.envelope
#print axioms TR03.unconditional_bounds
#print axioms TR03.balanced_transfer
#print axioms TR03.Cof.packing
#print axioms TR03.Cof.slope_eq
#print axioms TR03.Cof.fixed_at_max
#print axioms TR03.Cof.stationary
#print axioms TR03.Cof.scalar_test
#print axioms TR03.Cof.sum_test
#print axioms TR03.quadratic_support
#print axioms TR03.reweight
#print axioms TR03.Cof.layer_bound
#print axioms TR03.layer_carry
#print axioms TR03.rank_transfer
#print axioms TR03.rank_bound
#print axioms TR03.rank_estimate
#print axioms TR03.approaches_three
#print axioms TR03.reverse_gram_swap
#print axioms TR03.Reverse.select_rows
#print axioms TR03.Reverse.bound_x
#print axioms TR03.Reverse.bound_y
#print axioms TR03.reverse_precision_spectrum
#print axioms TR03.reverse_precision
#print axioms TR03.Dual.step
#print axioms TR03.Dual.chooseRows
#print axioms TR03.Dual.compress
#print axioms TR03.Dual.large_zero
#print axioms TR03.Dual.extend
#print axioms TR03.reverse_covariance_spectrum
#print axioms TR03.reverse_covariance
#print axioms TR03.from_balanced
#print axioms TR03.pointwise_comparison
#print axioms TR03.growth_lower_transfer
#print axioms TR03.Angle.rule_quad
#print axioms TR03.Angle.project_drop
#print axioms TR03.Angle.drop_rule_minor
#print axioms TR03.Angle.drop_rule_layer
#print axioms TR03.Angle.off_top
#print axioms TR03.Angle.off_carry
#print axioms TR03.Angle.two_layers
#print axioms TR03.Angle.sum_ext
#print axioms TR03.Angle.overlap
#print axioms TR03.Angle.shell_le
#print axioms TR03.Angle.mean_two_bound
#print axioms TR03.Angle.mean_two_estimate
#print axioms TR03.simultaneous_rank
#print axioms TR03.Angle.finite_step
#print axioms TR03.Angle.telescoping
#print axioms TR03.Angle.meanSwap_two
#print axioms TR03.Angle.all_swaps
#print axioms TR03.Gauss.trace_upper
#print axioms TR03.Gauss.trace_lower
#print axioms TR03.Gauss.upper
#print axioms TR03.Gauss.lower
#print axioms TR03.Gauss.iid_upper
#print axioms TR03.Gauss.iid_lower
#print axioms TR03.Gauss.splitRows
#print axioms TR03.Gauss.left
#print axioms TR03.Gauss.right
#print axioms TR03.Gauss.mix
#print axioms TR03.Gauss.det_ne_ae
#print axioms TR03.Gauss.injective_ae
#print axioms TR03.Clip.clip
#print axioms TR03.Clip.harmonic
#print axioms TR03.Clip.inverse_diagonal
#print axioms TR03.Clip.balance
#print axioms TR03.Clip.equalize
#print axioms TR03.Clip.miss_balance
#print axioms TR03.Clip.missed_count
#print axioms TR03.Clip.cap_control
#print axioms TR03.Clip.mass
#print axioms TR03.Clip.y_le
#print axioms TR03.Hard.balanced
#print axioms TR03.Hard.balanced_spectrum
#print axioms TR03.Hard.balanced_cost
#print axioms TR03.Hard.simultaneous
#print axioms TR03.Hard.one_selector
#print axioms TR03.Hard.invariant
#print axioms TR03.Hard.transfer
#print axioms TR03.Hard.orient
#print axioms TR03.Hard.probability
#print axioms TR03.Hard.cost_bound
#print axioms TR03.Hard.small_ridge
#print axioms TR03.Hard.surge_witness
#print axioms TR03.Hard.surge_bound
#print axioms TR03.Hard.inverse_block
#print axioms TR03.Hard.cheap
#print axioms TR03.Hard.conditional_bound
#print axioms TR03.Hard.mixed_bound
#print axioms TR03.Hard.poor_test
#print axioms TR03.Hard.clip
#print axioms TR03.Hard.test_trace
#print axioms TR03.Hard.test_cap
#print axioms TR03.Hard.noise_fit
#print axioms TR03.Hard.noise_test
#print axioms TR03.Hard.read_head
#print axioms TR03.Hard.read_tail
#print axioms TR03.Hard.read_poor
#print axioms TR03.Hard.read
#print axioms TR03.Hard.joint
#print axioms TR03.Hard.spectrum

private def expected : List (Name × List Name) := [
  (``TR03.ratio_lower, [``TR03.dominated_mixed,
    ``TR03.projection_estimate,
    ``TR03.Projection.layers_two,
    ``TR03.area_fourth,
    ``TR03.moment_bound,
    ``TR03.close_at_zero,
    ``TR03.spike_polynomial,
    ``TR03.ratio_le_R,
    ``TR03.schur,
    ``TR03.x_attained,
    ``TR03.sum_minors,
    ``TR03.sum_flags,
    ``TR03.y_compl,
    ``TR03.contract_trace,
    ``TR03.minor_two]),
  (``TR03.simultaneous_gap, [``TR03.area_fourth,
    ``TR03.spike_cap,
    ``TR03.proper_penalty,
    ``TR03.menu_all,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_attaining_menu,
    ``TR03.lower_of_private,
    ``TR03.permute_sets]),
  (``TR03.equality_iff, [``TR03.equal_on_all,
    ``TR03.x_le_y,
    ``TR03.inverse_trace_det]),
  (``TR03.precision_reduction, [``TR03.spectrum_to_balanced,
    ``TR03.transfer_ratio,
    ``TR03.lifted_x,
    ``TR03.grouped_x,
    ``TR03.grouped_ratio,
    ``TR03.rho_groups,
    ``TR03.rho_fold,
    ``TR03.rho_merge_pair,
    ``TR03.elem_log,
    ``TR03.arrangement,
    ``TR03.flat_exists,
    ``TR03.Flat.lift,
    ``TR03.realize_rotation,
    ``TR03.Flat.grouped_raw,
    ``TR03.group_transfer,
    ``TR03.delete_cost,
    ``TR03.duplicate,
    ``TR03.many_costs,
    ``TR03.le_x_compl]),
  (``TR03.sqrt_transfer, [``TR03.precision_reduction]),
  (``TR03.menu_comparison, [``TR03.menu_all,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``TR03.spectrum_to_balanced]),
  (``TR03.covariance_reduction, [``TR03.walsh_comparison,
    ``TR03.Walsh.ordered_double,
    ``TR03.rho_shift,
    ``TR03.Flat.PairFloor.noise_bound,
    ``TR03.noise_proved,
    ``TR03.Rotates.reads,
    ``TR03.covariance_x,
    ``TR03.Reads.total,
    ``TR03.Reads.estimate,
    ``TR03.compressed_loss,
    ``TR03.loss_minimal,
    ``TR03.annihilator,
    ``TR03.priced_tail,
    ``TR03.joint_exact,
    ``TR03.tail_le_err,
    ``TR03.x_le_y,
    ``TR03.label_count]),
  (``TR03.unconditional_bounds, [``TR03.ratio_lower,
    ``TR03.covariance_to_balanced,
    ``TR03.spectrum_to_balanced,
    ``TR03.balanced_reduction]),
  (``TR03.envelope, [``TR03.balanced_reduction]),
  (``TR03.balanced_transfer, [``TR03.all_spectra]),
  (``TR03.Cof.packing, [``TR03.Cof.maximum,
    ``TR03.Cof.stationary,
    ``TR03.reweight,
    ``TR03.Reweight.minor_change,
    ``TR03.Cof.linear_vanish,
    ``TR03.Cof.norm_vary,
    ``TR03.Cof.fixed_at_max,
    ``TR03.Cof.local_cut,
    ``TR03.Cof.norm_adjust,
    ``TR03.Cof.col_vector,
    ``TR03.Cof.scalar_test,
    ``TR03.Cof.sum_test,
    ``TR03.quadratic_support,
    ``TR03.Cof.energy_sum]),
  (``TR03.rank_bound, [``TR03.Cof.packing,
    ``TR03.layer_carry,
    ``TR03.rank_transfer,
    ``TR03.Cof.layer_bound,
    ``TR03.RankTransfer.ratio,
    ``TR03.RankTransfer.cap,
    ``TR03.dominated_mixed,
    ``TR03.y_compl,
    ``TR03.schur,
    ``TR03.x_attained]),
  (``TR03.approaches_three, [``TR03.rank_bound,
    ``TR03.rank_estimate]),
  (``TR03.reverse_precision, [``TR03.reverse_precision_spectrum,
    ``TR03.Reverse.precision_extension,
    ``TR03.Reverse.select_rows,
    ``TR03.Reverse.delete_many,
    ``TR03.Reverse.trace_barrier,
    ``TR03.Reverse.scalar_shift,
    ``TR03.Reverse.bound_x,
    ``TR03.Reverse.bound_y,
    ``TR03.Reverse.upper_rho,
    ``TR03.Reverse.rho_slack,
    ``TR03.reverse_gram_swap,
    ``TR03.schur]),
  (``TR03.reverse_covariance, [``TR03.reverse_covariance_spectrum,
    ``TR03.Dual.extend,
    ``TR03.Dual.down,
    ``TR03.Dual.expand_y,
    ``TR03.Dual.large_zero,
    ``TR03.Dual.closed_large,
    ``TR03.Dual.compress,
    ``TR03.Dual.readings,
    ``TR03.Dual.fit_small,
    ``TR03.Dual.fit_large,
    ``TR03.Dual.chooseRows,
    ``TR03.Dual.run,
    ``TR03.Dual.step,
    ``TR03.Dual.low_shift,
    ``TR03.Dual.high_shift,
    ``TR03.Dual.update_prod,
    ``TR03.reverse_gram_swap,
    ``TR03.x_attained]),
  (``TR03.from_balanced, [``TR03.reverse_precision_spectrum,
    ``TR03.reverse_covariance_spectrum]),
  (``TR03.pointwise_comparison, [``TR03.reverse_precision,
    ``TR03.reverse_covariance,
    ``TR03.balanced_reduction]),
  (``TR03.growth_lower_transfer, [``TR03.pointwise_comparison]),
  (``TR03.Angle.mean_two_estimate, [``TR03.Angle.mean_two_bound,
    ``TR03.Angle.shell_le,
    ``TR03.Angle.overlap,
    ``TR03.Angle.sum_ext,
    ``TR03.Angle.projection_extension,
    ``TR03.Angle.count_supersets,
    ``TR03.Angle.two_layers,
    ``TR03.Angle.off_carry,
    ``TR03.Angle.off_top,
    ``TR03.Angle.drop_rule_layer,
    ``TR03.Angle.drop_rule_minor,
    ``TR03.Angle.det_drop,
    ``TR03.Angle.rule_quad,
    ``TR03.Angle.signs_four,
    ``TR03.Cof.layer_bound]),
  (``TR03.simultaneous_rank, [``TR03.small_rank_shift,
    ``TR03.layer_carry,
    ``TR03.Cof.layer_bound,
    ``TR03.RankTransfer.cap,
    ``TR03.proper_penalty,
    ``TR03.menu_all,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover,
    ``StructureCompetition.exists_attaining_menu,
    ``TR03.lower_of_private,
    ``TR03.permute_sets]),
  (``TR03.Angle.all_swaps, [``TR03.Angle.telescoping,
    ``TR03.Angle.finite_step,
    ``TR03.Angle.shell_le,
    ``TR03.Angle.overlap,
    ``TR03.Angle.off_carry,
    ``TR03.Angle.drop_rule_layer,
    ``TR03.Angle.rule_quad,
    ``TR03.Cof.mass_positive]),
  (``TR03.Hard.joint, [``TR03.Gauss.trace_upper,
    ``TR03.Gauss.trace_lower,
    ``TR03.Gauss.upper,
    ``TR03.Gauss.lower,
    ``TR03.Gauss.iid_upper,
    ``TR03.Gauss.iid_lower,
    ``TR03.Gauss.splitRows,
    ``TR03.Gauss.left,
    ``TR03.Gauss.right,
    ``TR03.Gauss.mix,
    ``TR03.Gauss.det_ne_ae,
    ``TR03.Gauss.injective_ae,
    ``TR03.Clip.clip,
    ``TR03.Clip.harmonic,
    ``TR03.Clip.inverse_diagonal,
    ``TR03.Clip.balance,
    ``TR03.Clip.equalize,
    ``TR03.Clip.miss_balance,
    ``TR03.Clip.missed_count,
    ``TR03.Clip.cap_control,
    ``TR03.Clip.mass,
    ``TR03.Clip.y_le,
    ``TR03.Hard.balanced,
    ``TR03.Hard.balanced_spectrum,
    ``TR03.Hard.balanced_cost,
    ``TR03.Hard.simultaneous,
    ``TR03.Hard.one_selector,
    ``TR03.Hard.invariant,
    ``TR03.Hard.transfer,
    ``TR03.Hard.orient,
    ``TR03.Hard.probability,
    ``TR03.Hard.cost_bound,
    ``TR03.Hard.small_ridge,
    ``TR03.Hard.surge_witness,
    ``TR03.Hard.surge_bound,
    ``TR03.Hard.inverse_block,
    ``TR03.Hard.cheap,
    ``TR03.Hard.conditional_bound,
    ``TR03.Hard.mixed_bound,
    ``TR03.Hard.poor_test,
    ``TR03.Hard.clip,
    ``TR03.Hard.test_trace,
    ``TR03.Hard.test_cap,
    ``TR03.Hard.noise_fit,
    ``TR03.Hard.noise_test,
    ``TR03.Hard.read_head,
    ``TR03.Hard.read_tail,
    ``TR03.Hard.read_poor,
    ``TR03.Hard.read,
    ``TR03.balanced_transfer,
    ``TR03.balanced_reduction,
    ``TR03.covariance_to_balanced,
    ``TR03.spectrum_to_balanced]),
  (``TR03.Hard.spectrum, [``TR03.Hard.joint,
    ``TR03.ratio_le_R,
    ``TR03.Hard.simultaneous])]

private def inProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i]!
  return (`TR03).isPrefixOf m || (`StructureCompetition).isPrefixOf m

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
    if !((`TR03).isPrefixOf m || (`StructureCompetition).isPrefixOf m) then continue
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
