import FixedXC

/-! Verify the axioms and proof dependencies of the public results. -/

open Lean

#print axioms FixedXC.sublinear_extensions
#print axioms FixedXC.bounded_extensions
#print axioms FixedXC.sublinear_facets
#print axioms FixedXC.bounded_extensions_of_inequalities
#print axioms FixedXC.fixed_dimension_bounds
#print axioms FixedXC.sublinear_factorizations
#print axioms FixedXC.exact_nonnegative_factorizations
#print axioms FixedXC.worstRank_lower
#print axioms FixedXC.generic_menu_lower
#print axioms FixedXC.generic_menu_obstruction
#print axioms FixedXC.menu_bounds
#print axioms FixedXC.sublinear_menu
#print axioms FixedXC.adjacent_gap
#print axioms FixedXC.long_coverage
#print axioms FixedXC.fixed_dimension_power
#print axioms FixedXC.power_vertices
#print axioms FixedXC.power_facets
#print axioms FixedXC.power_factorization
#print axioms FixedXC.power_menu
#print axioms FixedXC.fixed_dimension_range
#print axioms FixedXC.Spatial.ordered_bound
#print axioms FixedXC.Spatial.moment_bound
#print axioms FixedXC.Spatial.centre_bound
#print axioms FixedXC.Spatial.cover_bound
#print axioms FixedXC.geometric_extension_iff
#print axioms FixedXC.facetCosts_eq_geometric
#print axioms FixedXC.power_geometric_projection
#print axioms FixedXC.power_vertex_projection
#print axioms FixedXC.Spatial.weak_bound
#print axioms FixedXC.Spatial.weak_odd_bound
#print axioms FixedXC.Spatial.split_iff_signs
#print axioms FixedXC.Spatial.charts_extension
#print axioms FixedXC.Spatial.Prism.exact_two
#print axioms FixedXC.Spatial.Prism.no_split
#print axioms FixedXC.Direct.moment_adjacent
#print axioms FixedXC.Direct.moment_range
#print axioms FixedXC.Direct.moment_geometric
#print axioms FixedXC.Library.profile
#print axioms FixedXC.Library.sharp_decay
#print axioms FixedXC.Library.long_at_threshold
#print axioms FixedXC.sublinear_projection
#print axioms FixedXC.Spatial.Grid.separation_full
#print axioms FixedXC.Spatial.Grid.grid_upper
#print axioms FixedXC.Spatial.Grid.root_cost
#print axioms FixedXC.Spatial.rectangle_extension

private def expected : List (Name × List Name) := [
  (``FixedXC.sublinear_extensions,[
    ``FixedXC.Economy.worst_littleO,
    ``FixedXC.Economy.extensions,
    ``FixedXC.formulation_of_test_width,
    ``FixedXC.balance_width,
    ``FixedXC.formulation_of_balanced_lift,
    ``FixedXC.economy,
    ``FixedXC.fixed_rank,
    ``FixedXC.uniform_of_piece,
    ``FixedXC.peel,
    ``FixedXC.stitch,
    ``FixedXC.piece_of_rank,
    ``FixedXC.rapid_piece,
    ``FixedXC.thin_rank,
    ``FixedXC.Thinning.all_ranks,
    ``FixedXC.Thinning.ranked,
    ``FixedXC.Thinning.rapid_scaled,
    ``FixedXC.Thinning.span_scaled,
    ``FixedXC.Thinning.column_basis,
    ``FixedXC.Ramsey.explicit,
    ``FixedXC.plucker,
    ``FixedXC.anchor_span,
    ``FixedXC.ordered_minor_of_full_rank,
    ``FixedXC.Masks.words,
    ``FixedXC.Masks.changes,
    ``FixedXC.compress_width,
    ``FixedXC.compressed,
    ``FixedXC.pool,
    ``FixedXC.Label.outside,
    ``FixedXC.correction,
    ``FixedXC.Label.copied,
    ``FixedXC.base,
    ``FixedXC.Bands.stable_at,
    ``FixedXC.pay_nonneg,
    ``FixedXC.stable_identity,
    ``FixedXC.major_nonneg,
    ``FixedXC.Rapid.majors,
    ``FixedXC.exists_label,
    ``FixedXC.staircase,
    ``FixedXC.Rapid.amplify,
    ``FixedXC.budget_le,
    ``PolygonXC.Share.Dictionary.width]),
  (``FixedXC.bounded_extensions,[
    ``FixedXC.test_coordinates,
    ``FixedXC.formulation_of_test_width,
    ``FixedXC.fixed_rank,
    ``FixedXC.thin_rank,
    ``FixedXC.compressed]),
  (``FixedXC.sublinear_facets,[
    ``FixedXC.worstFacets_bound,
    ``FixedXC.bounded_extensions_of_inequalities,
    ``FixedXC.slack_coordinates,
    ``FixedXC.formulation_of_slack_width,
    ``FixedXC.balance_coefficients,
    ``FixedXC.Graph.extension,
    ``FixedXC.fixed_rank,
    ``FixedXC.thin_rank,
    ``FixedXC.compressed]),
  (``FixedXC.bounded_extensions_of_inequalities,[
    ``FixedXC.formulation_of_slack_width,
    ``FixedXC.fixed_rank]),
  (``FixedXC.fixed_dimension_bounds,[
    ``FixedXC.full_dimensional_lower,
    ``FixedXC.generic_lower,
    ``FixedXC.Lower.vertex_field,
    ``FixedXC.Lower.generic_vertices,
    ``PolygonXC.Lower.subspace_retraction,
    ``PolygonXC.Lower.card_le_generators,
    ``FixedXC.Economy.worst_littleO]),
  (``FixedXC.sublinear_factorizations,[
    ``FixedXC.Economy.worstRank_littleO,
    ``FixedXC.Economy.matrix,
    ``FixedXC.rank_coordinates,
    ``FixedXC.fixed_rank]),
  (``FixedXC.exact_nonnegative_factorizations,[
    ``FixedXC.Economy.factor,
    ``FixedXC.rank_coordinates,
    ``FixedXC.fixed_rank]),
  (``FixedXC.worstRank_lower,[
    ``FixedXC.SupportFrame.rank_lower,
    ``FixedXC.SupportFrame.class_bound,
    ``PolygonXC.Dictionary.normalized]),
  (``FixedXC.generic_menu_lower,[
    ``FixedXC.SupportFrame.menu_lower,
    ``FixedXC.SupportFrame.dictionary_field,
    ``FixedXC.SupportFrame.exists_of_size,
    ``PolygonXC.Lower.subspace_retraction]),
  (``FixedXC.generic_menu_obstruction,[
    ``FixedXC.generic_menu_lower,
    ``PolygonXC.Dictionary.adaptive_zero,
    ``PolygonXC.Dictionary.robust,
    ``StructureCompetition.W_inf_le_W,
    ``StructureCompetition.W_antitone]),
  (``FixedXC.menu_bounds,[
    ``FixedXC.generic_menu_lower,
    ``FixedXC.menu_upper,
    ``PolygonXC.Dictionary.normalized,
    ``PolygonXC.Dictionary.menuValue_zero_iff,
    ``StructureCompetition.W_le_menuErr,
    ``StructureCompetition.menuErr_le_iff]),
  (``FixedXC.sublinear_menu,[
    ``FixedXC.menu_upper,
    ``FixedXC.economy,
    ``StructureCompetition.W_le_menuErr]),
  (``FixedXC.adjacent_gap,[
    ``FixedXC.stable_adjacent,
    ``FixedXC.menu_critical,
    ``FixedXC.Feasible.add,
    ``FixedXC.generic_menu_lower,
    ``StructureCompetition.W_antitone,
    ``StructureCompetition.W_inf_le_W,
    ``PolygonXC.Dictionary.menu_close]),
  (``FixedXC.long_coverage,[
    ``FixedXC.menu_upper,
    ``FixedXC.economy,
    ``FixedXC.fixed_rank,
    ``StructureCompetition.W_le_menuErr]),
  (``FixedXC.fixed_dimension_power,[
    ``FixedXC.Power.worst_vertices,
    ``FixedXC.Power.worst_facets,
    ``FixedXC.Power.worst_matrices,
    ``FixedXC.Power.geometric,
    ``FixedXC.Power.uniform_power,
    ``FixedXC.Power.tree_piece,
    ``FixedXC.Power.hash_linear,
    ``FixedXC.Power.tree,
    ``FixedXC.Power.Fits.step,
    ``FixedXC.Power.split_guarded_at,
    ``FixedXC.Power.bucket_rows_at,
    ``FixedXC.Power.raw_rows,
    ``FixedXC.Power.star,
    ``FixedXC.Power.Chart.select,
    ``FixedXC.Power.Chart.Valid.transfer,
    ``FixedXC.Power.buffered_buckets,
    ``FixedXC.Power.select_buffered,
    ``FixedXC.Power.combine,
    ``FixedXC.Power.Conditions.combine,
    ``FixedXC.Power.Conditions.tables,
    ``FixedXC.Power.partition_next,
    ``FixedXC.Power.WideLabel.transmit,
    ``FixedXC.Power.WideLabel.receiver,
    ``FixedXC.Power.WideLabel.reduce,
    ``FixedXC.Power.Guarded.steady,
    ``FixedXC.Power.Guarded.majors,
    ``FixedXC.Power.Guarded.wide,
    ``FixedXC.Power.universal_staircase,
    ``FixedXC.Power.peak,
    ``FixedXC.Power.Peak.replace,
    ``FixedXC.Power.Plan.width,
    ``FixedXC.Power.interpolate,
    ``FixedXC.Power.real_power,
    ``FixedXC.Power.denom_covers,
    ``FixedXC.staircase,
    ``FixedXC.Thinning.all_ranks,
    ``FixedXC.Thinning.rapid_scaled,
    ``FixedXC.anchor_span,
    ``FixedXC.plucker]),
  (``FixedXC.power_vertices,[
    ``FixedXC.Power.geometric,
    ``FixedXC.Power.vertices,
    ``FixedXC.formulation_of_test_width,
    ``FixedXC.Power.Conditions.combine]),
  (``FixedXC.power_facets,[
    ``FixedXC.Power.geometric,
    ``FixedXC.Power.facets,
    ``FixedXC.formulation_of_slack_width]),
  (``FixedXC.power_factorization,[
    ``FixedXC.Power.factor,
    ``FixedXC.Power.geometric,
    ``FixedXC.factor_of_rank_le,
    ``FixedXC.Power.tree]),
  (``FixedXC.power_menu,[
    ``FixedXC.Power.geometric,
    ``FixedXC.Power.worst_matrices,
    ``FixedXC.menu_upper,
    ``StructureCompetition.W_le_menuErr,
    ``StructureCompetition.menuErr_le_iff]),
  (``FixedXC.fixed_dimension_range,[
    ``FixedXC.worst_lower,
    ``FixedXC.Power.geometric]),
  (``FixedXC.Spatial.ordered_bound,[
    ``FixedXC.Spatial.ordered_extension,
    ``FixedXC.Spatial.split_ends,
    ``FixedXC.Spatial.quotient_width,
    ``FixedXC.Spatial.three_width,
    ``PolygonXC.Blocks.chain_bound,
    ``FixedXC.formulation_of_test_width]),
  (``FixedXC.Spatial.moment_bound,[
    ``FixedXC.Spatial.moment_ordered,
    ``FixedXC.Spatial.ordered_bound]),
  (``FixedXC.Spatial.centre_bound,[
    ``FixedXC.Spatial.quotient_width,
    ``FixedXC.Spatial.from_vertices,
    ``PolygonXC.Blocks.chain_bound]),
  (``FixedXC.Spatial.cover_bound,[
    ``FixedXC.Spatial.quotient_width,
    ``FixedXC.Spatial.width_sum,
    ``FixedXC.formulation_of_test_width]),
  (``FixedXC.geometric_extension_iff,[
    ``FixedXC.HasExtendedFormulation.geometric,
    ``FixedXC.HasGeometricExtension.formulation,
    ``FixedXC.Presented.facetCount_le,
    ``FixedXC.presented_of_facet_count]),
  (``FixedXC.facetCosts_eq_geometric,[
    ``FixedXC.presented_of_facet_list,
    ``FixedXC.facetSet_finite,
    ``FixedXC.Presented.vertices,
    ``FixedXC.Presented.facetCount_le]),
  (``FixedXC.power_geometric_projection,[
    ``FixedXC.power_geometric_facets,
    ``FixedXC.presented_of_facet_count,
    ``FixedXC.Facet.separating_facet,
    ``FixedXC.Facet.Saturated.isFacet,
    ``FixedXC.power_facets,
    ``FixedXC.HasExtendedFormulation.geometric,
    ``FixedXC.Presented.vertices,
    ``FixedXC.Presented.facet_is_row,
    ``FixedXC.Power.hash_linear]),
  (``FixedXC.power_vertex_projection,[
    ``FixedXC.power_vertices,
    ``FixedXC.HasExtendedFormulation.geometric,
    ``FixedXC.Presented.hull_extremePoints,
    ``FixedXC.Power.hash_linear]),
  (``FixedXC.Spatial.weak_bound,[
    ``FixedXC.Spatial.weak_extension,
    ``FixedXC.Spatial.EndSigns.spatial_width,
    ``FixedXC.Spatial.EndSigns.width,
    ``FixedXC.Spatial.WeakOrder.endSigns,
    ``FixedXC.Spatial.EndSigns.split,
    ``FixedXC.Spatial.split_of_pinned,
    ``FixedXC.Spatial.slide,
    ``PolygonXC.Blocks.chain_bound]),
  (``FixedXC.Spatial.weak_odd_bound,[
    ``FixedXC.Spatial.weak_odd_extension,
    ``FixedXC.Spatial.WeakOrder.endSigns,
    ``FixedXC.Power.geometric,
    ``FixedXC.Spatial.EndSigns.split]),
  (``FixedXC.Spatial.split_iff_signs,[
    ``FixedXC.Spatial.SplitsAt.signs,
    ``FixedXC.Spatial.EndSigns.split]),
  (``FixedXC.Spatial.charts_extension,[
    ``FixedXC.Spatial.WeakCharts.width,
    ``FixedXC.Spatial.weak_matrix,
    ``FixedXC.formulation_of_test_width]),
  (``FixedXC.Spatial.Prism.exact_two,[
    ``FixedXC.Spatial.Prism.min_charts,
    ``FixedXC.Spatial.Prism.two_charts,
    ``FixedXC.Spatial.weakCharts_iff,
    ``FixedXC.Spatial.WeakOrder.of_submodel,
    ``FixedXC.Spatial.Prism.missed_side]),
  (``FixedXC.Spatial.Prism.no_split,[
    ``FixedXC.Spatial.Prism.no_ends,
    ``FixedXC.Spatial.SplitsAt.signs]),
  (``FixedXC.Direct.moment_adjacent,[
    ``FixedXC.Direct.all_gaps,
    ``FixedXC.Direct.moment_fixed_gap,
    ``FixedXC.Direct.powers_rapid,
    ``FixedXC.Direct.width_stride,
    ``FixedXC.Direct.width,
    ``FixedXC.Direct.cost_bound,
    ``FixedXC.Direct.masks,
    ``FixedXC.Direct.table_exists,
    ``FixedXC.compress_width,
    ``FixedXC.formulation_of_test_width]),
  (``FixedXC.Direct.moment_range,[
    ``FixedXC.Direct.moment_lower,
    ``FixedXC.Direct.independent_sample,
    ``FixedXC.Lower.vertex_field,
    ``FixedXC.Direct.moment_fixed_gap]),
  (``FixedXC.Direct.moment_geometric,[
    ``FixedXC.Direct.moment_fixed_gap,
    ``FixedXC.HasExtendedFormulation.geometric]),
  (``FixedXC.Library.profile,[
    ``FixedXC.Library.one_hull,
    ``FixedXC.Library.attain,
    ``FixedXC.Library.closed_covers,
    ``FixedXC.Library.avoid,
    ``FixedXC.Library.threshold,
    ``FixedXC.finite_conic_menu,
    ``FixedXC.Conic.subtract,
    ``FixedXC.Library.only_in_the_limit,
    ``FixedXC.Library.smallest_witness,
    ``FixedXC.Library.sample,
    ``FixedXC.Library.Sparse.capacity,
    ``FixedXC.Library.finite_groups,
    ``StructureCompetition.tendsto_W_atTop,
    ``StructureCompetition.W_le_menuErr]),
  (``FixedXC.Library.sharp_decay,[
    ``FixedXC.Library.packing_lower,
    ``FixedXC.Library.Packing.capacity,
    ``FixedXC.Library.Packing.grid,
    ``FixedXC.Library.Packing.encode,
    ``FixedXC.Library.packing_upper,
    ``FixedXC.Library.Rounding.dictionary_bound,
    ``FixedXC.Library.Rounding.approx,
    ``FixedXC.Library.Rounding.rounded,
    ``FixedXC.Library.Rounding.normalize,
    ``FixedXC.finite_conic_menu,
    ``FixedXC.Library.attain,
    ``StructureCompetition.W_le_menuErr]),
  (``FixedXC.Library.long_at_threshold,[
    ``FixedXC.Library.threshold,
    ``FixedXC.Library.padded_hull,
    ``FixedXC.Library.error_mono,
    ``FixedXC.generic_menu_lower,
    ``FixedXC.SupportFrame.class_bound]),
  (``FixedXC.sublinear_projection,[
    ``FixedXC.bounded_extensions,
    ``FixedXC.bounded_extensions_of_inequalities,
    ``FixedXC.Presented.pad,
    ``FixedXC.presented_of_facet_count,
    ``FixedXC.HasExtendedFormulation.geometric,
    ``FixedXC.fixed_rank,
    ``FixedXC.thin_rank,
    ``FixedXC.compressed]),
  (``FixedXC.Spatial.Grid.separation_full,[
    ``FixedXC.Spatial.Grid.full,
    ``FixedXC.Spatial.Grid.vertex_count,
    ``FixedXC.Spatial.Grid.separation,
    ``FixedXC.Spatial.Grid.vertex_lower,
    ``FixedXC.HasExtendedFormulation.exposed_list_bound,
    ``FixedXC.Spatial.Grid.grid_width,
    ``FixedXC.Spatial.Grid.quad_width,
    ``FixedXC.Spatial.Grid.fold_data,
    ``FixedXC.Spatial.Grid.end_lower,
    ``FixedXC.Spatial.Grid.model_card,
    ``FixedXC.Spatial.recover_rows,
    ``FixedXC.Spatial.Grid.hidden_pair_of_large,
    ``FixedXC.Spatial.Grid.no_split,
    ``FixedXC.Spatial.Grid.Hidden.nonpos,
    ``FixedXC.Spatial.Grid.weak_upper,
    ``FixedXC.geometric_extension_iff]),
  (``FixedXC.Spatial.Grid.grid_upper,[
    ``FixedXC.Spatial.Grid.grid_width,
    ``FixedXC.Spatial.Grid.fold_step,
    ``FixedXC.Spatial.Grid.fold_data,
    ``FixedXC.formulation_of_test_width]),
  (``FixedXC.Spatial.Grid.root_cost,[
    ``FixedXC.Spatial.Grid.model_card,
    ``FixedXC.Spatial.Grid.card_ends]),
  (``FixedXC.Spatial.rectangle_extension,[
    ``FixedXC.Spatial.rectangle_width,
    ``FixedXC.Spatial.piece_sum,
    ``FixedXC.Spatial.WeakPiece.width,
    ``FixedXC.Spatial.weak_matrix,
    ``FixedXC.Spatial.from_vertices])]

private def inProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i]!
  return (`FixedXC).isPrefixOf m || (`PolygonXC).isPrefixOf m || (`StructureCompetition).isPrefixOf m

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
    if !((`FixedXC).isPrefixOf m || (`PolygonXC).isPrefixOf m || (`StructureCompetition).isPrefixOf m) then continue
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
