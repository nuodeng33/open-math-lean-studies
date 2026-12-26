import Fourteen

/-! Audit the axioms of every local declaration and the paths from the public answers. -/

open Lean

#print axioms NonrationalFourPolytopes.firsching_four.variants.upper
#print axioms NonrationalFourPolytopes.fourteen
#print axioms Thirteen.exact_field
#print axioms Fourteen.exact_field
#print axioms NonrationalFourPolytopes.thirteen
#print axioms Thirteen.no_rational
#print axioms Thirteen.forced_value
#print axioms Thirteen.Transfer.pattern_transfer
#print axioms Thirteen.Transfer.vertex_set
#print axioms Fourteen.no_rational
#print axioms Fourteen.irrational_ratio
#print axioms Fourteen.Chart.quadratic
#print axioms Fourteen.Anchors.ratio_mem
#print axioms Fourteen.triangular_face
#print axioms Fourteen.Construction.checked
#print axioms Fourteen.Support.minimum13
#print axioms Fourteen.Menu.scores13
#print axioms Thirteen.approximants
#print axioms Fourteen.Menu.single13_iff
#print axioms Thirteen.AffineRepair.vertex_set
#print axioms Thirteen.Repair.repaired
#print axioms Thirteen.LimitFamily.limit_pattern
#print axioms Fourteen.Support.minimum14
#print axioms Fourteen.Menu.scores14
#print axioms Fourteen.approximants
#print axioms Fourteen.Menu.single14_iff
#print axioms Fourteen.AffineRepair.vertex_set
#print axioms Fourteen.Repair.repaired
#print axioms Fourteen.LimitFamily.limit_pattern
#print axioms Fourteen.Menu.Relabeling.witnesses
#print axioms Fourteen.Menu.Relabeling.larger_budgets
#print axioms Fourteen.Menu.dichotomy
#print axioms Fourteen.Support.Extracts.exact_min

private def expected : List (Name × List Name) := [
  (``NonrationalFourPolytopes.firsching_four.variants.upper,[
    ``NonrationalFourPolytopes.thirteen,
    ``Thirteen.nonrational,
    ``Thirteen.real_model,
    ``Fourteen.Construction.checked,
    ``Thirteen.Transfer.vertex_set,
    ``Thirteen.Transfer.pattern_transfer,
    ``Thirteen.no_rational,
    ``Thirteen.field_of_points,
    ``Thirteen.forced_value,
    ``Fourteen.Anchors.forced_value,
    ``Thirteen.Pattern.anchors,
    ``Thirteen.Pattern.seven,
    ``Fourteen.Chart.quadratic,
    ``Fourteen.triangular_face,
    ``Fourteen.Anchors.ratio_mem,
    ``Fourteen.subfield_expansion,
    ``Fourteen.Transfer.incidence_iff,
    ``Fourteen.Transfer.face_form,
    ``Fourteen.Transfer.contains_generator]),
  (``NonrationalFourPolytopes.fourteen,[
    ``Fourteen.real_model,
    ``Fourteen.transfer,
    ``Fourteen.Transfer.vertex_set,
    ``Fourteen.Transfer.rational_transfer,
    ``Fourteen.irrational_ratio,
    ``Fourteen.Chart.quadratic,
    ``Fourteen.rat_ratio,
    ``Fourteen.subfield_expansion]),
  (``Thirteen.exact_field,[
    ``Thirteen.field_model,
    ``Thirteen.necessary_field,
    ``Thirteen.field_of_points,
    ``Fourteen.Anchors.ratio_mem,
    ``Thirteen.Transfer.pattern_transfer,
    ``Fourteen.Construction.coord_mem]),
  (``Fourteen.exact_field,[
    ``Fourteen.field_model,
    ``Fourteen.necessary_field,
    ``Fourteen.ratio_mem,
    ``Fourteen.forced_value,
    ``Fourteen.Transfer.pattern_transfer,
    ``Fourteen.Construction.coord_mem]),
  (``Fourteen.Support.minimum13,[
    ``Fourteen.Support.Extracts.exact_min,
    ``Fourteen.Support.Extracts.necessary,
    ``Fourteen.Support.Extracts.lower,
    ``Fourteen.Support.factor,
    ``Fourteen.Support.repair_rank,
    ``Fourteen.selected_independent,
    ``Fourteen.Chart.quadratic,
    ``Thirteen.Repair.repaired,
    ``Thirteen.field_pairing]),
  (``Fourteen.Menu.scores13,[
    ``Fourteen.Menu.single13_iff,
    ``Fourteen.Menu.exact_scores,
    ``Fourteen.Menu.Relabeling.witnesses,
    ``Fourteen.Menu.Relabeling.larger_budgets,
    ``Fourteen.Menu.dichotomy,
    ``Fourteen.Menu.row_mem_iff,
    ``Fourteen.Menu.split,
    ``Fourteen.Menu.single,
    ``StructureCompetition.W_inf_le_W,
    ``StructureCompetition.menuErr_le_iff,
    ``StructureCompetition.W_le_menuErr,
    ``StructureCompetition.W_antitone,
    ``Fourteen.Chart.quadratic,
    ``Thirteen.field_model,
    ``Thirteen.AffineRepair.vertex_set]),
  (``Thirteen.approximants,[
    ``Fourteen.LimitFamily.Table.approximants,
    ``Fourteen.LimitFamily.Table.limit_pattern,
    ``Fourteen.LimitFamily.Table.interval,
    ``Fourteen.LimitFamily.parameters,
    ``Fourteen.LimitFamily.Table.rational,
    ``Thirteen.LimitFamily.verified]),
  (``Fourteen.Support.minimum14,[
    ``Fourteen.Support.Extracts.exact_min,
    ``Fourteen.Support.Extracts.necessary,
    ``Fourteen.Support.Extracts.lower,
    ``Fourteen.Support.factor,
    ``Fourteen.Support.repair_rank,
    ``Fourteen.selected_independent,
    ``Fourteen.Chart.quadratic,
    ``Fourteen.Repair.repaired,
    ``Fourteen.field_pairing]),
  (``Fourteen.Menu.scores14,[
    ``Fourteen.Menu.single14_iff,
    ``Fourteen.Menu.exact_scores,
    ``Fourteen.Menu.Relabeling.witnesses,
    ``Fourteen.Menu.Relabeling.larger_budgets,
    ``Fourteen.Menu.dichotomy,
    ``Fourteen.Menu.row_mem_iff,
    ``Fourteen.Menu.split,
    ``Fourteen.Menu.single,
    ``StructureCompetition.W_inf_le_W,
    ``StructureCompetition.menuErr_le_iff,
    ``StructureCompetition.W_le_menuErr,
    ``StructureCompetition.W_antitone,
    ``Fourteen.Chart.quadratic,
    ``Fourteen.field_model,
    ``Fourteen.AffineRepair.vertex_set]),
  (``Fourteen.approximants,[
    ``Fourteen.LimitFamily.Table.approximants,
    ``Fourteen.LimitFamily.Table.limit_pattern,
    ``Fourteen.LimitFamily.Table.interval,
    ``Fourteen.LimitFamily.parameters,
    ``Fourteen.LimitFamily.Table.rational,
    ``Fourteen.LimitFamily.verified])]

private def inProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i]!
  return (`Fourteen).isPrefixOf m || (`StructureCompetition).isPrefixOf m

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
    if !((`Fourteen).isPrefixOf m || (`StructureCompetition).isPrefixOf m) then continue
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
