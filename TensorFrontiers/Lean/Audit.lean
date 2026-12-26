import TensorFrontiers

/-! Check proof terms and axiom dependencies after importing the library. -/

open Lean

#print axioms TensorFrontiers.TR10.answer
#print axioms TensorFrontiers.TR10.Stability.every_dimension
#print axioms TensorFrontiers.TR10.Stability.rigid_add
#print axioms TensorFrontiers.TR10.Stability.cancel
#print axioms TensorFrontiers.TR10.Concrete.ranks
#print axioms TensorFrontiers.TR10.least_rank_gap
#print axioms TensorFrontiers.TR10.rational_separation
#print axioms TensorFrontiers.TR10.refutes_universal
#print axioms TensorFrontiers.TR10.negative
#print axioms TensorFrontiers.TR10.exact_separation
#print axioms TensorFrontiers.TR10.Cubic.Instance.counterexample
#print axioms TensorFrontiers.TR10.symBorder_of_le_order
#print axioms TensorFrontiers.TR10.symBorder_of_contractionMinor
#print axioms TensorFrontiers.TR10.passes_iff
#print axioms TensorFrontiers.TR10.exact_obstruction
#print axioms TensorFrontiers.TR10.finite_ordinary_advantage

private def expected : List (Name × List Name) := [
  (``TensorFrontiers.TR10.Stability.every_dimension, [
    ``TensorFrontiers.TR10.Stability.first,
    ``TensorFrontiers.TR10.Stability.Witness.next,
    ``TensorFrontiers.TR10.Stability.rigid_add,
    ``TensorFrontiers.TR10.Stability.cancel,
    ``TensorFrontiers.TR10.Cubic.Normalize.matched,
    ``TensorFrontiers.TR10.Cubic.Normalize.exclude_collision,
    ``TensorFrontiers.TR10.Stability.ordinary_add,
    ``TensorFrontiers.TR10.Stability.concise_of_witness,
    ``TensorFrontiers.TR10.Cubic.Local.Certificate.no_escape,
    ``TensorFrontiers.TR10.Cubic.Compress.image,
    ``TensorFrontiers.TR10.Cubic.Upper.Data.upper,
    ``TensorFrontiers.TR10.polarize]),
  (``TensorFrontiers.TR10.answer, [
    ``TensorFrontiers.TR10.least_rank_gap,
    ``TensorFrontiers.TR10.exact_separation,
    ``TensorFrontiers.TR10.polarize,
    ``TensorFrontiers.TR10.ordinary_iff,
    ``TensorFrontiers.TR10.symmetric_iff,
    ``TensorFrontiers.TR10.Cubic.Rigid.compress,
    ``TensorFrontiers.TR10.Cubic.Verify.Witness.obstruction,
    ``TensorFrontiers.TR10.Cubic.escape_of_symBorder,
    ``TensorFrontiers.TR10.Cubic.Local.Certificate.no_escape,
    ``TensorFrontiers.TR10.Cubic.Upper.Data.upper,
    ``TensorFrontiers.TR10.Cubic.Instance.concrete_dual,
    ``TensorFrontiers.TR10.Cubic.Instance.closed,
    ``TensorFrontiers.TR10.Cubic.Instance.cup,
    ``TensorFrontiers.TR10.Cubic.Instance.cliques,
    ``TensorFrontiers.TR10.Cubic.Instance.opposite,
    ``TensorFrontiers.TR10.Cubic.Instance.dual_wheel]),
  (``TensorFrontiers.TR10.rational_separation, [
    ``TensorFrontiers.TR10.arithmetic_witness,
    ``TensorFrontiers.TR10.Cubic.Compress.image,
    ``TensorFrontiers.TR10.Cubic.Instance.counterexample,
    ``TensorFrontiers.TR10.polarize]),
  (``TensorFrontiers.TR10.symBorder_of_le_order, [
    ``TensorFrontiers.TR10.HighDegree.boundary_range,
    ``TensorFrontiers.TR10.HighDegree.strict_range]),
  (``TensorFrontiers.TR10.finite_ordinary_advantage, [
    ``TensorFrontiers.TR10.ordinary_limit,
    ``TensorFrontiers.TR10.positive_menu_limit,
    ``TensorFrontiers.TR10.exact_separation,
    ``TensorFrontiers.TR10.exact_obstruction,
    ``StructureCompetition.tendsto_W_atTop,
    ``StructureCompetition.W_inf_le_W,
    ``StructureCompetition.RealProjection.Control.lift]),
  (``TensorFrontiers.TR10.Concrete.ranks, [
    ``TensorFrontiers.TR10.Concrete.basis,
    ``TensorFrontiers.TR10.Concrete.Plan.propagate,
    ``TensorFrontiers.TR10.Concrete.pivots_valid,
    ``TensorFrontiers.TR10.Cubic.Compress.image_of_basis,
    ``TensorFrontiers.TR10.Cubic.Instance.counterexample,
    ``TensorFrontiers.TR10.arithmetic_witness,
    ``TensorFrontiers.TR10.polarize])]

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
