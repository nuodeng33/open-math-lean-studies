import PolygonXC

/-! Audit the axioms of every local declaration and the paths from the public answers. -/

open Lean

#print axioms PolygonExtensionComplexity.polygon_extension_complexity_sqrt
#print axioms PolygonExtensionComplexity.planar_hull_formulation
#print axioms PolygonXC.generic_polygon_xc_lower_exists
#print axioms PolygonXC.polygon_xc_lower_exists
#print axioms PolygonXC.Dictionary.rank_three
#print axioms PolygonXC.Dictionary.obstruction
#print axioms PolygonXC.Dictionary.curve_profile
#print axioms PolygonXC.Blocks.chain_bound
#print axioms PolygonXC.Blocks.bounded_rows
#print axioms PolygonXC.Blocks.choose_five
#print axioms PolygonXC.Frame.suitable_scale
#print axioms PolygonXC.cycle_scaling
#print axioms PolygonXC.Cycle.closed_cost
#print axioms PolygonXC.formulation_of_chainBound
#print axioms PolygonXC.generic_polygon_ef_lower_exists
#print axioms PolygonXC.chainBound_ge_two
#print axioms PolygonXC.distance_lower_four
#print axioms PolygonXC.planar_of_rank
#print axioms PolygonXC.Dictionary.menuValue_zero_iff
#print axioms PolygonXC.Dictionary.robust
#print axioms PolygonXC.Dictionary.curve_adaptive
#print axioms PolygonXC.Dictionary.width_one_positive
#print axioms PolygonXC.Dictionary.exact_curve
#print axioms PolygonExtensionComplexity.square_root_order
#print axioms PolygonExtensionComplexity.worst_bounds
#print axioms PolygonXC.Dictionary.generic_obstruction
#print axioms PolygonXC.Dictionary.generic_menu_lower_exists
#print axioms PolygonXC.Dictionary.generic_necessary
#print axioms PolygonXC.Dictionary.tangent_lower
#print axioms PolygonXC.Dictionary.exact_threshold
#print axioms PolygonXC.Dictionary.width_two_positive
#print axioms PolygonXC.Dictionary.width_three_exact
#print axioms PolygonXC.Dictionary.adjacent_dictionary

private def expected : List (Name × List Name) := [
  (``PolygonExtensionComplexity.polygon_extension_complexity_sqrt,[
    ``PolygonXC.extensionComplexity_le_of_chainBound,
    ``PolygonXC.formulation_of_chainBound,
    ``PolygonXC.affineWidth_of_chainBound,
    ``PolygonXC.lowerWidth_of_chainBound,
    ``PolygonXC.formulation_of_affineWidth,
    ``PolygonXC.formulation_of_lift,
    ``PolygonXC.Blocks.chain_bound,
    ``PolygonXC.Blocks.step,
    ``PolygonXC.Blocks.blocks,
    ``PolygonXC.Blocks.choose_five,
    ``PolygonXC.Blocks.bounded_rows,
    ``PolygonXC.Blocks.compact_width,
    ``PolygonXC.Blocks.compact_interior,
    ``PolygonXC.Blocks.extend_ray,
    ``PolygonXC.Share.residual_row,
    ``PolygonXC.Frame.suitable_scale,
    ``PolygonXC.Frame.uniform_law,
    ``PolygonXC.Frame.skew_law,
    ``PolygonXC.Frame.Costs.price,
    ``PolygonXC.price_transpose,
    ``PolygonXC.Axis.crossedUp,
    ``PolygonXC.Axis.crossedDown,
    ``PolygonXC.cycle_scaling,
    ``PolygonXC.Cycle.compress,
    ``PolygonXC.Cycle.closed_cost,
    ``PolygonXC.Cycle.scale_of_cost,
    ``PolygonXC.Chain.supports]),
  (``PolygonExtensionComplexity.planar_hull_formulation,[
    ``PolygonXC.formulation_of_chainBound,
    ``PolygonXC.Blocks.chain_bound,
    ``PolygonXC.Frame.make_costs]),
  (``PolygonXC.generic_polygon_xc_lower_exists,[
    ``PolygonXC.generic_polygon_ef_lower_exists,
    ``PolygonXC.generic_ef_lower,
    ``PolygonXC.Lower.vertex_field,
    ``PolygonXC.Lower.coordinate_basis,
    ``PolygonXC.Lower.independent_in_open,
    ``PolygonXC.Lower.card_le_generators]),
  (``PolygonXC.polygon_xc_lower_exists,[
    ``PolygonXC.parabola_xc_lower,
    ``PolygonXC.chain_isConvexPolygon,
    ``PolygonXC.Lower.vertex_field]),
  (``PolygonXC.Dictionary.rank_three,[
    ``PolygonXC.Dictionary.sufficient,
    ``PolygonXC.planar_of_rank,
    ``PolygonXC.affineWidth_of_chainBound,
    ``PolygonXC.Blocks.chain_bound,
    ``PolygonXC.Dictionary.upper,
    ``PolygonXC.Dictionary.normalized,
    ``PolygonXC.Dictionary.menuValue_eq,
    ``StructureCompetition.W_le_menuErr,
    ``StructureCompetition.menuErr_le_iff,
    ``PolygonXC.Dictionary.generic_necessary,
    ``PolygonXC.Dictionary.generic_menu_lower_exists,
    ``PolygonXC.Dictionary.PairedSupports.dictionary_field,
    ``PolygonXC.Dictionary.PairedSupports.menu_lower,
    ``PolygonXC.Lower.subspace_retraction,
    ``PolygonXC.Lower.independent_in_open]),
  (``PolygonXC.Dictionary.obstruction,[
    ``PolygonXC.Dictionary.robust,
    ``PolygonXC.Dictionary.menu_close,
    ``PolygonXC.Dictionary.adaptive_le,
    ``StructureCompetition.W_inf_le_W,
    ``StructureCompetition.W_antitone,
    ``PolygonXC.distance_lower_four]),
  (``PolygonXC.Dictionary.curve_profile,[
    ``PolygonXC.Dictionary.exact_curve,
    ``PolygonXC.Dictionary.sweep_dictionary,
    ``PolygonXC.Blocks.chain_bound,
    ``PolygonXC.Dictionary.width_one_positive,
    ``PolygonXC.Dictionary.curve_convergence,
    ``PolygonXC.Dictionary.finite_le_curve,
    ``StructureCompetition.tendsto_W_atTop,
    ``StructureCompetition.W_inf_le_W,
    ``StructureCompetition.exists_max_infDist_globalClosure,
    ``PolygonXC.distance_lower_four]),
  (``PolygonXC.Dictionary.generic_obstruction,[
    ``PolygonXC.Dictionary.generic_menu_lower_exists,
    ``PolygonXC.Dictionary.adaptive_zero,
    ``PolygonXC.Dictionary.robust,
    ``PolygonXC.Dictionary.menu_close,
    ``StructureCompetition.W_inf_le_W,
    ``StructureCompetition.W_antitone,
    ``PolygonXC.Dictionary.PairedSupports.class_bound]),
  (``PolygonExtensionComplexity.square_root_order,[
    ``PolygonExtensionComplexity.worst_bounds,
    ``PolygonExtensionComplexity.planar_hull_formulation,
    ``PolygonXC.generic_polygon_xc_lower_exists,
    ``PolygonXC.Blocks.chain_bound,
    ``PolygonXC.Lower.vertex_field]),
  (``PolygonXC.Dictionary.exact_threshold,[
    ``PolygonXC.Dictionary.width_two_positive,
    ``PolygonXC.Dictionary.width_one_positive,
    ``PolygonXC.Dictionary.width_three_exact,
    ``PolygonXC.Dictionary.adjacent_dictionary,
    ``PolygonXC.Dictionary.curve_adaptive,
    ``PolygonXC.Dictionary.curve_convergence,
    ``PolygonXC.Dictionary.menuValue_zero_iff,
    ``PolygonXC.Dictionary.finite_le_curve,
    ``StructureCompetition.tendsto_W_atTop,
    ``StructureCompetition.W_inf_le_W,
    ``StructureCompetition.menuErr_le_iff])]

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
