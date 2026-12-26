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
    ``RA18.Weight.sparse_iff_unit])]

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
