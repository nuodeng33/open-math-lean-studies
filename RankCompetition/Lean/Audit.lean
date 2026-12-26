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

private def expected : List (Name × List Name) := [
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
    ``StructureCompetition.RealProjection.finite_table])]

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
