import LogRank

/-! Verify the axioms and proof dependencies of the public results. -/

open Lean

#print axioms LogRankConjecture.log_lower_bound
#print axioms LogRank.computes_rank_succ
#print axioms LogRank.finite_reduction
#print axioms LogRank.computes_of_covers
#print axioms LogRank.claim_iff_polyCost
#print axioms LogRank.claim_iff_covers
#print axioms LogRank.claim_iff_menus
#print axioms LogRank.claim_iff_width
#print axioms LogRank.claim_iff_half
#print axioms LogRank.menus_iff_half
#print axioms LogRank.menu_gap_of_failed_direction
#print axioms LogRank.MenuObservation.half
#print axioms LogRank.MenuObservation.gap
#print axioms LogRank.balancedRank_drop
#print axioms LogRank.balancedRank_zero
#print axioms LogRank.balanced_direction_of_covers
#print axioms LogRank.computes_balanced_strip_of_covers
#print axioms LogRank.computes_cover_rank
#print axioms LogRank.computes_cover_height

private def expected : List (Name × List Name) := [
  (``LogRankConjecture.log_lower_bound, [
    ``LogRank.Computes.rank_le,
    ``LogRank.width_rank,
    ``LogRank.computes_min]),
  (``LogRank.computes_rank_succ, [
    ``LogRank.row_separator,
    ``LogRank.sendLeft]),
  (``LogRank.finite_reduction, [
    ``LogRank.row_card,
    ``LogRank.column_card,
    ``LogRank.pull_protocol]),
  (``LogRank.computes_of_covers, [
    ``LogRank.sendLeft,
    ``LogRank.sendRight]),
  (``LogRank.claim_iff_polyCost, [
    ``LogRank.computes_iff,
    ``LogRank.log_height]),
  (``LogRank.claim_iff_covers, [
    ``LogRank.protocol_width,
    ``LogRank.width_covers,
    ``LogRank.computes_of_covers]),
  (``LogRank.claim_iff_menus, [
    ``LogRank.claim_iff_covers,
    ``LogRank.covers_iff_menu,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.claim_iff_width, [
    ``LogRank.claim_iff_covers,
    ``LogRank.color_rank_le,
    ``LogRank.protocol_width]),
  (``LogRank.claim_iff_half, [
    ``LogRank.direction_of_covers,
    ``LogRank.rank_cross,
    ``LogRank.HalfRule.compute,
    ``LogRank.Extracts.library,
    ``LogRank.sendLeft,
    ``LogRank.finite_reduction]),
  (``LogRank.menus_iff_half, [
    ``LogRank.claim_iff_menus,
    ``LogRank.claim_iff_half,
    ``StructureCompetition.W_le_iff_closed_nbhd_cover]),
  (``LogRank.menu_gap_of_failed_direction, [
    ``LogRank.no_cover_iff_gap,
    ``LogRank.direction_of_covers]),
  (``LogRank.MenuObservation.half, [
    ``LogRank.MenuObservation.encode,
    ``LogRank.MenuObservation.decode]),
  (``LogRank.MenuObservation.gap, [
    ``LogRank.MenuObservation.adaptive]),
  (``LogRank.balancedRank_drop, [
    ``LogRank.rank_cross]),
  (``LogRank.balanced_direction_of_covers, [
    ``LogRank.balancedRank_drop,
    ``LogRank.large_block_of_covers]),
  (``LogRank.computes_balanced_strip_of_covers, [
    ``LogRank.balanced_library_of_covers,
    ``LogRank.Library.compute]),
  (``LogRank.computes_cover_rank, [
    ``LogRank.balanced_library_of_covers,
    ``LogRank.Library.compute,
    ``LogRank.balancedRank_zero,
    ``LogRank.Covers.pullInputs]),
  (``LogRank.computes_cover_height, [
    ``LogRank.computes_cover_rank,
    ``LogRank.balancedRank_le])]

private def inProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i]!
  return (`LogRank).isPrefixOf m || (`PolygonXC).isPrefixOf m || (`StructureCompetition).isPrefixOf m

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
    if !((`LogRank).isPrefixOf m || (`PolygonXC).isPrefixOf m || (`StructureCompetition).isPrefixOf m) then continue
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
