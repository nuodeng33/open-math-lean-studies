import TensorFrontiers

/-! Check proof terms and axiom dependencies after importing the library. -/

open Lean

#print axioms TensorFrontiers.TR19.answer
#print axioms TensorFrontiers.TR19.entrywise
#print axioms TensorFrontiers.TR19.solve_correct

private def expected : List (Name × List Name) := [
  (``TensorFrontiers.TR19.entrywise, [
    ``TensorFrontiers.TR19.answer,
    ``TensorFrontiers.TR19.tau_attained,
    ``TensorFrontiers.TR19.spectral_attained,
    ``TensorFrontiers.TR19.tau_isGreatest,
    ``TensorFrontiers.TR19.solve_correct,
    ``TensorFrontiers.TR19.Effective.horner,
    ``TensorFrontiers.TR19.Effective.enumerate_correct,
    ``TensorFrontiers.TR19.Effective.project_bound,
    ``TensorFrontiers.TR19.Effective.universal_root,
    ``TensorFrontiers.TR19.Effective.ratio_root,
    ``TensorFrontiers.TR19.Effective.separated,
    ``TensorFrontiers.TR19.grid_error,
    ``TensorFrontiers.TR19.Effective.quick_sound,
    ``StructureCompetition.RealProjection.Control.lift,
    ``TensorFrontiers.TR19.Effective.dispatch_sound,
    ``TensorFrontiers.TR19.Effective.oddPrefix_sound,
    ``TensorFrontiers.TR19.Effective.xor_extension,
    ``TensorFrontiers.TR19.Effective.extra_sound,
    ``TensorFrontiers.TR19.Xor.available,
    ``TensorFrontiers.TR19.tau_odd_reduction_iff,
    ``TensorFrontiers.TR19.FourMixed.quad,
    ``TensorFrontiers.TR19.FourPfaffian.square,
    ``TensorFrontiers.TR19.FourMixed.paired_five,
    ``TensorFrontiers.TR19.FourMixed.two,
    ``TensorFrontiers.TR19.Hopf.Many.zero_property]),
  (``TensorFrontiers.TR19.solve, [
    ``TensorFrontiers.TR19.Effective.arithmetic,
    ``TensorFrontiers.TR19.Effective.universal,
    ``TensorFrontiers.TR19.Effective.projectBound,
    ``TensorFrontiers.TR19.Effective.gapStep,
    ``TensorFrontiers.TR19.Effective.quick,
    ``TensorFrontiers.TR19.gK,
    ``TensorFrontiers.TR19.Effective.linear,
    ``TensorFrontiers.TR19.Effective.dispatch,
    ``TensorFrontiers.TR19.Effective.oddPrefix,
    ``TensorFrontiers.TR19.Xor.counts,
    ``TensorFrontiers.TR19.Effective.fourSpecial]),
  (``TensorFrontiers.TR19.tau_odd_sharp_iff, [
    ``TensorFrontiers.TR19.Rigidity.sharp_requires_neighbor,
    ``StructureCompetition.BinaryMode.exceptional_slices]),
  (``TensorFrontiers.TR19.tau_odd_reduction_iff, [
    ``TensorFrontiers.TR19.tau_odd_sharp_iff]),
  (``TensorFrontiers.TR19.FourMixed.quad, [
    ``TensorFrontiers.TR19.FourNine.nine_zero,
    ``TensorFrontiers.TR19.FourNine.coefficient,
    ``TensorFrontiers.TR19.FourMixed.frame_defects,
    ``TensorFrontiers.TR19.Hopf.Many.zero_property]),
  (``TensorFrontiers.TR19.FourPfaffian.rectangle, [
    ``TensorFrontiers.TR19.FourPfaffian.selection,
    ``TensorFrontiers.TR19.FourPfaffian.coefficient,
    ``TensorFrontiers.TR19.Hopf.Many.zero_property]),
  (``TensorFrontiers.TR19.FourMixed.paired_six, [
    ``TensorFrontiers.TR19.Hopf.five_zero,
    ``TensorFrontiers.TR19.Hopf.FiveTest.coefficient,
    ``TensorFrontiers.TR19.FourMixed.two_defects]),
  (``TensorFrontiers.TR19.Xor.counts_eq_card, [
    ``TensorFrontiers.TR19.Xor.tensor_mass,
    ``TensorFrontiers.TR19.Xor.coordinate_sq])]

private def inProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i]!
  return (`TensorFrontiers).isPrefixOf m || (`StructureCompetition).isPrefixOf m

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
  if root == ``TensorFrontiers.TR19.solve then
    for n in [``TensorFrontiers.TR19.tau, ``TensorFrontiers.TR19.spectral,
        ``TensorFrontiers.TR19.Cut, ``TensorFrontiers.TR19.ratio] do
      if seen.contains n then throwError "Circular data dependency {n}"
    logInfo "PASS dimension map independent of the real optimization functions"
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
    if !((`TensorFrontiers).isPrefixOf m || (`StructureCompetition).isPrefixOf m) then continue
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
