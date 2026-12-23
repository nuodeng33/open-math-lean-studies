import SignCompetition

/-!
This consumer is outside the proof library. It checks every declaration
of every bridge module (including private ones) and follows actual proof
bodies to the required MF-01, P0 and P1 theorems.
-/

open Lean

#print axioms SignCompetition.budget_set
#print axioms SignCompetition.no_uniform_budget
#print axioms SignCompetition.program_range
#print axioms SignCompetition.program_errors
#print axioms SignCompetition.compile_family
#print axioms SignCompetition.continuous_output
#print axioms SignCompetition.dist_eq_worst
#print axioms SignCompetition.original_minimax
#print axioms SignCompetition.full_interval
#print axioms SignCompetition.gap_menu
#print axioms SignCompetition.complete_menu
#print axioms SignCompetition.no_intrinsic_advantage
#print axioms SignCompetition.all_minima
#print axioms SignCompetition.raw_stable_dense
#print axioms SignCompetition.uniform_branch
#print axioms SignCompetition.Routes.compile_routes
#print axioms SignCompetition.Routes.fixed_program
#print axioms SignCompetition.Routes.thresholds_nonempty_iff
#print axioms SignCompetition.Routes.indexed_program
#print axioms SignCompetition.Routes.three_winners
#print axioms SignCompetition.Routes.winner_costs
#print axioms SignCompetition.Routes.raw_one_branch
#print axioms SignCompetition.Routes.universal_one_branch
#print axioms SignCompetition.Routes.indexed_robust
#print axioms SignCompetition.Routes.common_witness
#print axioms SignCompetition.Four.centered_necessary
#print axioms SignCompetition.Four.full_model
#print axioms SignCompetition.Four.seed_eval
#print axioms SignCompetition.Four.fold_lift
#print axioms SignCompetition.Four.closure_values
#print axioms SignCompetition.Four.patch_open
#print axioms SignCompetition.Four.explicit_patch
#print axioms SignCompetition.Four.stable_dense
#print axioms SignCompetition.Four.stable_tracks
#print axioms SignCompetition.Four.minimax_four
#print axioms SignCompetition.Four.not_intrinsic
#print axioms SignCompetition.Four.robust_tracks
#print axioms SignCompetition.Four.robust_all_gaps
#print axioms SignCompetition.Zero.continuous_optimal
#print axioms SignCompetition.Zero.fixed_excess
#print axioms SignCompetition.Zero.raw_single_branch
#print axioms SignCompetition.Zero.artificial_robust
#print axioms SignCompetition.Zero.artificial_presents
#print axioms SignCompetition.Zero.artificial_connected_fibers
#print axioms SignCompetition.Zero.artificial_proper
#print axioms SignCompetition.Zero.artificial_cover
#print axioms SignCompetition.Zero.artificial_loss
#print axioms SignCompetition.Zero.artificial_exact
#print axioms SignCompetition.Zero.artificial_no_common_optimum

private def expected : List (Name × List Name) := [
  (``SignCompetition.Zero.artificial_no_common_optimum, [
    ``StructureCompetition.deadzoneMap_loci,
    ``SignCompetition.Zero.error]),
  (``SignCompetition.program_range, [
    ``SignBudget.Pencil.Compiler.readout_complete,
    ``SignBudget.Pencil.Compiler.readout_feasible]),
  (``SignCompetition.complete_menu, [
    ``StructureCompetition.tendsto_W_atTop,
    ``SignBudget.Stretch.expand_fits,
    ``SignBudget.MF01.optimal_eq]),
  (``SignCompetition.no_intrinsic_advantage, [
    ``StructureCompetition.theorem1_strict_advantage_iff,
    ``StructureCompetition.SemiGeometry.dense_robust]),
  (``SignCompetition.all_minima, [
    ``StructureCompetition.SemiGeometry.simultaneous_minimum,
    ``StructureCompetition.universal_attains,
    ``SignBudget.MF01.optimal_eq]),
  (``SignCompetition.uniform_branch, [
    ``StructureCompetition.SemiGeometry.closed_cover,
    ``StructureCompetition.robustComponent_maps_into_stableCore]),
  (``SignCompetition.Routes.raw_one_branch, [
    ``StructureCompetition.SemiGeometry.closed_cover,
    ``StructureCompetition.robustComponent_maps_into_stableCore,
    ``SignBudget.Concrete.prepare,
    ``SignBudget.Concrete.prepare_cheb,
    ``SignBudget.Concrete.prepare_lag,
    ``SignBudget.Asymmetric.explicit_iterate]),
  (``SignCompetition.Routes.common_witness, [
    ``SignCompetition.Routes.one_branch,
    ``StructureCompetition.SemiGeometry.closed_cover,
    ``StructureCompetition.robustComponent_maps_into_stableCore]),
  (``SignCompetition.Routes.indexed_robust, [
    ``SignCompetition.Routes.raw_one_branch]),
  (``SignCompetition.Four.minimax_four, [
    ``StructureCompetition.theorem1_simultaneous_minimum]),
  (``SignCompetition.Four.robust_all_gaps, [
    ``StructureCompetition.component_surj_of_connected_fibers,
    ``StructureCompetition.universal_component_lift_robust,
    ``StructureCompetition.subset_stableCore_of_isOpenMap,
    ``SignCompetition.Four.centered_necessary,
    ``SignCompetition.Four.seed_eval,
    ``SignCompetition.Four.fold_lift,
    ``SignBudget.Pencil.Compiler.readout_complete])]

private def inProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i]!
  return (`SignCompetition).isPrefixOf m || (`StructureCompetition).isPrefixOf m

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

set_option maxHeartbeats 4000000 in
run_cmd
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  let mut mods : Nat := 0
  let mut thms : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !(`SignCompetition).isPrefixOf m then continue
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
