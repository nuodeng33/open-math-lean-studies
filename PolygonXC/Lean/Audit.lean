import PolygonXC

/-! Audit the axioms of every local declaration and the paths from the public answers. -/

open Lean

#print axioms PolygonExtensionComplexity.polygon_extension_complexity_sqrt
#print axioms PolygonExtensionComplexity.planar_hull_formulation
#print axioms PolygonXC.Chain.supports
#print axioms PolygonXC.Selection.explicit_bound
#print axioms PolygonXC.Selection.five
#print axioms PolygonXC.Share.residual_row
#print axioms PolygonXC.cycle_scaling
#print axioms PolygonXC.Frame.guard_law
#print axioms PolygonXC.reverse_scaling
#print axioms PolygonXC.compare_rows
#print axioms PolygonXC.patch_bound
#print axioms PolygonXC.block_bound
#print axioms PolygonXC.chain_bound
#print axioms PolygonXC.formulation_of_affineWidth
#print axioms PolygonXC.formulation_of_chainBound

private def expected : List (Name × List Name) := [
  (``PolygonExtensionComplexity.polygon_extension_complexity_sqrt,[
    ``PolygonXC.extensionComplexity_le_of_chainBound,
    ``PolygonXC.formulation_of_chainBound,
    ``PolygonXC.affineWidth_of_chainBound,
    ``PolygonXC.lowerWidth_of_chainBound,
    ``PolygonXC.formulation_of_affineWidth,
    ``PolygonXC.formulation_of_lift,
    ``PolygonXC.chain_bound,
    ``PolygonXC.Selection.explicit_bound,
    ``PolygonXC.Selection.five,
    ``PolygonXC.Selection.step,
    ``PolygonXC.block_bound,
    ``PolygonXC.patch_bound,
    ``PolygonXC.Share.width,
    ``PolygonXC.Share.interior_dictionary,
    ``PolygonXC.Share.gap_dictionary,
    ``PolygonXC.compare_rows,
    ``PolygonXC.Frame.scale_all,
    ``PolygonXC.Frame.guard_law,
    ``PolygonXC.Frame.Costs.price,
    ``PolygonXC.Frame.Costs.reverse_price,
    ``PolygonXC.Axis.crossedUp,
    ``PolygonXC.Axis.crossedDown,
    ``PolygonXC.cycle_scaling,
    ``PolygonXC.Cycle.compress,
    ``PolygonXC.Cycle.closed_cost,
    ``PolygonXC.Cycle.scale_of_cost,
    ``PolygonXC.Chain.supports]),
  (``PolygonExtensionComplexity.planar_hull_formulation,[
    ``PolygonXC.formulation_of_chainBound,
    ``PolygonXC.Selection.blocks,
    ``PolygonXC.Share.residual_row,
    ``PolygonXC.reverse_scaling,
    ``PolygonXC.price_scaling,
    ``PolygonXC.Frame.make_costs])]

private def inProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i]!
  return (`PolygonXC).isPrefixOf m || (`StructureCompetition).isPrefixOf m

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
    if !((`PolygonXC).isPrefixOf m || (`StructureCompetition).isPrefixOf m) then continue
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
