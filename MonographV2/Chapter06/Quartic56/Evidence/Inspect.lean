import Lean
import Ch6Upper.Plane56FullSphere
import Ch6Upper.Plane56JointEstimate
import Ch6Upper.Plane56SectionBounds
import Ch6Upper.Plane56SemiErrors
import Ch6Upper.Plane56Tips

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.Plane56AxisAccess, `Ch6Upper.Plane56AxisBoundary, `Ch6Upper.Plane56AxisDecode, `Ch6Upper.Plane56AxisNormalize, `Ch6Upper.Plane56AxisRatio, `Ch6Upper.Plane56AxisScale, `Ch6Upper.Plane56AxisSeed, `Ch6Upper.Plane56AxisTranslate, `Ch6Upper.Plane56BaseData, `Ch6Upper.Plane56BoxCoordinates, `Ch6Upper.Plane56CanonicalLift, `Ch6Upper.Plane56Comparison, `Ch6Upper.Plane56Conditional, `Ch6Upper.Plane56Cone, `Ch6Upper.Plane56DominantError, `Ch6Upper.Plane56DominantTranslate, `Ch6Upper.Plane56ExteriorWord, `Ch6Upper.Plane56FullDensity, `Ch6Upper.Plane56FullSphere, `Ch6Upper.Plane56Horizontal, `Ch6Upper.Plane56JointEstimate, `Ch6Upper.Plane56JointValue, `Ch6Upper.Plane56LargeReadout, `Ch6Upper.Plane56LowerCompare, `Ch6Upper.Plane56MetricRows, `Ch6Upper.Plane56Record, `Ch6Upper.Plane56RestoreRows, `Ch6Upper.Plane56RowLipschitz, `Ch6Upper.Plane56ScaleEstimate, `Ch6Upper.Plane56SectionBounds, `Ch6Upper.Plane56SectionChart, `Ch6Upper.Plane56SectionEndpoints, `Ch6Upper.Plane56SectionModel, `Ch6Upper.Plane56SectionOriginal, `Ch6Upper.Plane56SectionTails, `Ch6Upper.Plane56SemiDistances, `Ch6Upper.Plane56SemiErrors, `Ch6Upper.Plane56Thin, `Ch6Upper.Plane56Tips, `Ch6Upper.Plane56UpperCompare].contains m then
      let mut proofs : Nat := 0
      let mut total : Nat := 0
      for name in data.constNames do
        let some ci := env.find? name | throwError "missing declaration {name}"
        total := total + 1
        if let .axiomInfo _ := ci then
          throwError "new axiom {name}"
        let axs ← collectAxioms name
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "nonstandard axiom {ax} in {name}"
        if ci.isTheorem then
          proofs := proofs + 1
          let deps := String.intercalate ", " (axs.toList.map toString)
          logInfo s!"V2THEOREM {m} {name} [{deps}]"
      logInfo s!"V2MODULE {m} {total} {proofs}"

#print axioms Ch6Upper.Plane56.Axis.program_iff
#print axioms Ch6Upper.Plane56.Axis.initial_iff
#print axioms Ch6Upper.Plane56.Axis.first_product
#print axioms Ch6Upper.Plane56.Axis.square_of_output
#print axioms Ch6Upper.Plane56.Axis.physical_subst
#print axioms Ch6Upper.Plane56.Axis.axis_seed
#print axioms Ch6Upper.Plane56.Axis.boundary_criterion
#print axioms Ch6Upper.Plane56.Axis.small_in_full
#print axioms Ch6Upper.Plane56.Axis.undo_exact
#print axioms Ch6Upper.Plane56.Axis.observed_cost
#print axioms Ch6Upper.Plane56.Axis.restore_estimate
#print axioms Ch6Upper.Plane56.Axis.reduced_to_full
#print axioms Ch6Upper.Plane56.Axis.straight_undo
#print axioms Ch6Upper.Plane56.Axis.straight_head
#print axioms Ch6Upper.Plane56.Axis.small_rows
#print axioms Ch6Upper.Plane56.Axis.inside
#print axioms Ch6Upper.Plane56.Axis.approach_degree55
#print axioms Ch6Upper.Plane56.Axis.drop_face
#print axioms Ch6Upper.Plane56.Axis.leading_bound
#print axioms Ch6Upper.Plane56.Axis.ratios_of_next
#print axioms Ch6Upper.Plane56.Axis.next_bound
#print axioms Ch6Upper.Plane56.Axis.axisScale_bound
#print axioms Ch6Upper.Plane56.Axis.axisCentered_close
#print axioms Ch6Upper.Plane56.Axis.axis_seed_readout
#print axioms Ch6Upper.Plane56.Axis.boundary_input_of_axis_seed
#print axioms Ch6Upper.Plane56.Axis.taylor_heads
#print axioms Ch6Upper.Plane56.Axis.translate_bound
#print axioms Ch6Upper.Plane56.Axis.change_bound
#print axioms Ch6Upper.Plane56.QuarticData.horizontal_parameterization
#print axioms Ch6Upper.Plane56.QuarticData.tilted_parameterization
#print axioms Ch6Upper.Plane56.QuarticData.horizontal_semi
#print axioms Ch6Upper.Plane56.QuarticData.tilted_semi
#print axioms Ch6Upper.Plane56.Dominant.vec_project
#print axioms Ch6Upper.Plane56.Dominant.section_family
#print axioms Ch6Upper.Plane56.Dominant.unit_projection_bound
#print axioms Ch6Upper.Plane56.QuarticLine.trace_label
#print axioms Ch6Upper.Plane56.QuarticLine.trace_lift
#print axioms Ch6Upper.Plane56.QuarticLine.trace_on_line
#print axioms Ch6Upper.Plane56.ThinError.comparison
#print axioms Ch6Upper.Plane56.ThinError.listed_pointwise
#print axioms Ch6Upper.Plane56.ThinError.zero_iff
#print axioms Ch6Upper.Plane56.ThinError.dense_control
#print axioms Ch6Upper.Plane56.ThinError.controls_limit
#print axioms Ch6Upper.Plane56.ThinError.transfer
#print axioms Ch6Upper.Plane56.ThinError.transfer_gap
#print axioms Ch6Upper.Plane56.ThinError.listed_nonempty
#print axioms Ch6Upper.Plane56.ThinError.words_stable
#print axioms Ch6Upper.Plane56.ThinError.full_stable
#print axioms Ch6Upper.Plane56.ThinError.listed_bound
#print axioms Ch6Upper.Plane56.ThinError.full_bound
#print axioms Ch6Upper.Plane56.Dominant.scale_one
#print axioms Ch6Upper.Plane56.Dominant.normalized_word
#print axioms Ch6Upper.Plane56.Dominant.into_reduced
#print axioms Ch6Upper.Plane56.Dominant.translated_history
#print axioms Ch6Upper.Plane56.QuarticLine.exterior_image
#print axioms Ch6Upper.Plane56.QuarticLine.same_compact_interval
#print axioms Ch6Upper.Plane56.QuarticLine.pointwise_joint
#print axioms Ch6Upper.Plane56.QuarticLine.unit_box_maximizer
#print axioms Ch6Upper.Plane56.ThinError.exact_at_budget
#print axioms Ch6Upper.Plane56.ThinError.dense_iff_complete
#print axioms Ch6Upper.Plane56.ThinError.error_zero
#print axioms Ch6Upper.Plane56.ThinError.seven_gap
#print axioms Ch6Upper.Plane56.ThinError.eight_gap
#print axioms Ch6Upper.Plane56.ThinError.all_scales
#print axioms Ch6Upper.Plane56.ThinError.homogeneous_error
#print axioms Ch6Upper.Plane56.ThinError.exact_sphere_lub
#print axioms Ch6Upper.Plane56.Horizontal.all_rows
#print axioms Ch6Upper.Plane56.ThinError.comparison_with_entire_image
#print axioms Ch6Upper.Plane56.ThinError.reduced_gap
#print axioms Ch6Upper.Plane56.ThinError.conditional_exponent
#print axioms Ch6Upper.Plane56.ThinError.conditional_gap
#print axioms Ch6Upper.Plane56.ThinError.joint_max
#print axioms Ch6Upper.Plane56.ThinError.joint_bounds
#print axioms Ch6Upper.Plane56.ThinError.seven_nonempty
#print axioms Ch6Upper.Plane56.ThinError.seven_range
#print axioms Ch6Upper.Plane56.ThinError.eight_range
#print axioms Ch6Upper.Plane56.QuarticLine.centered
#print axioms Ch6Upper.Plane56.QuarticLine.projection
#print axioms Ch6Upper.Plane56.QuarticLine.large_quartic
#print axioms Ch6Upper.Plane56.Axis.pointwise_lower
#print axioms Ch6Upper.Plane56.Axis.lower_estimate
#print axioms Ch6Upper.Plane56.MeasureRows.dist_of_bounds
#print axioms Ch6Upper.Plane56.MeasureRows.proj_bound
#print axioms Ch6Upper.Plane56.MeasureRows.row_of_normalized
#print axioms Ch6Upper.Plane56.MeasureRows.lift_raw
#print axioms Ch6Upper.Plane56.Word.Trace.record
#print axioms Ch6Upper.Plane56.Word.Trace.record56
#print axioms Ch6Upper.Plane56.Word.Trace.physical_word
#print axioms Ch6Upper.Plane56.Axis.restore_low
#print axioms Ch6Upper.Plane56.Axis.unscale_cap
#print axioms Ch6Upper.Plane56.Axis.unscale_program
#print axioms Ch6Upper.Plane56.Dominant.Family.shift_le
#print axioms Ch6Upper.Plane56.Dominant.Family.normal_error
#print axioms Ch6Upper.Plane56.Dominant.Family.project_near
#print axioms Ch6Upper.Plane56.Axis.root_power53
#print axioms Ch6Upper.Plane56.Axis.power_cost
#print axioms Ch6Upper.Plane56.Intervals.degree56_overlap_geometry
#print axioms Ch6Upper.Plane56.Intervals.projected_contacts
#print axioms Ch6Upper.Plane56.Intervals.overlap_contacts
#print axioms Ch6Upper.Plane56.Intervals.unbounded_vertices
#print axioms Ch6Upper.Plane56.Intervals.left_component
#print axioms Ch6Upper.Plane56.Intervals.uniform_incidence
#print axioms Ch6Upper.Plane56.Intervals.plane_exterior
#print axioms Ch6Upper.Plane56.Intervals.entire_miss_bounded
#print axioms Ch6Upper.Plane56.Intervals.chamber_compact
#print axioms Ch6Upper.Plane56.Intervals.bounded_chamber
#print axioms Ch6Upper.Plane56.Intervals.projected_interval
#print axioms Ch6Upper.Plane56.Intervals.overlap_interval
#print axioms Ch6Upper.Plane56.Intervals.endpoint_condition
#print axioms Ch6Upper.Plane56.Intervals.same_component
#print axioms Ch6Upper.Plane56.Intervals.attained_radii
#print axioms Ch6Upper.Plane56.Intervals.inradius_bounds
#print axioms Ch6Upper.Plane56.Intervals.graph_gap_iff
#print axioms Ch6Upper.Plane56.Intervals.Chart39.chart_trace
#print axioms Ch6Upper.Plane56.Intervals.low_scale
#print axioms Ch6Upper.Plane56.Intervals.maximal_disk
#print axioms Ch6Upper.Plane56.Intervals.boundary_contact
#print axioms Ch6Upper.Plane56.Intervals.horizontal_contacts
#print axioms Ch6Upper.Plane56.Intervals.contacted_interval
#print axioms Ch6Upper.Plane56.Intervals.piece_contacts
#print axioms Ch6Upper.Plane56.Intervals.vertices_of_exterior
#print axioms Ch6Upper.Plane56.Intervals.components_iff
#print axioms Ch6Upper.Plane56.Intervals.actual_joint_miss_iff
#print axioms Ch6Upper.Plane56.Intervals.no_overlap_iff_one_component
#print axioms Ch6Upper.Plane56.Intervals.open_interval
#print axioms Ch6Upper.Plane56.Intervals.disk_iff_physical
#print axioms Ch6Upper.Plane56.Intervals.radius_positive
#print axioms Ch6Upper.Plane56.Intervals.radius_image
#print axioms Ch6Upper.Plane56.Intervals.fit_strip
#print axioms Ch6Upper.Plane56.Intervals.radius_inequalities
#print axioms Ch6Upper.Plane56.Intervals.actual_inradius
#print axioms Ch6Upper.Plane56.Intervals.reverse_test
#print axioms Ch6Upper.Plane56.Intervals.reverse_intervals
#print axioms Ch6Upper.Plane56.Intervals.first_gap
#print axioms Ch6Upper.Plane56.Intervals.first_physical_gap
#print axioms Ch6Upper.Plane56.Intervals.horizontal_slice_semi
#print axioms Ch6Upper.Plane56.Intervals.joint_missing_semi
#print axioms Ch6Upper.Plane56.Intervals.uniform_four_bounds
#print axioms Ch6Upper.Plane56.Intervals.moving_neighborhood
#print axioms Ch6Upper.Plane56.Intervals.rational_plane
#print axioms Ch6Upper.Plane56.Intervals.positive_at_point
#print axioms Ch6Upper.Plane56.Intervals.graphFailure_iff
#print axioms Ch6Upper.Plane56.Intervals.rational_graph_iff
#print axioms Ch6Upper.Plane56.Intervals.original_rational_gap_iff
#print axioms Ch6Upper.Plane56.Intervals.original_rational_miss_iff
#print axioms Ch6Upper.Plane56.Intervals.dense_implies_covered
#print axioms Ch6Upper.Plane56.Intervals.covered_implies_degree56
#print axioms Ch6Upper.Plane56.Intervals.original_density_iff
#print axioms Ch6Upper.Plane56.Intervals.open_miss_iff
#print axioms Ch6Upper.Plane56.Intervals.original_gap_iff_overlap
#print axioms Ch6Upper.Plane56.Intervals.target_gap
#print axioms Ch6Upper.Plane56.Intervals.degree56_gap_iff_overlap
#print axioms Ch6Upper.Plane56.Intervals.positive_error_iff_overlap
#print axioms Ch6Upper.Plane56.Intervals.degree56_typical_iff
#print axioms Ch6Upper.Plane56.Intervals.degree56_gap_iff_rational_graph
#print axioms Ch6Upper.Plane56.Intervals.Chart39.history39
#print axioms Ch6Upper.Plane56.Intervals.Chart39.scaled_chart
#print axioms Ch6Upper.Plane56.Intervals.Chart39.cubic_tails
#print axioms Ch6Upper.Plane56.Intervals.Chart39.raw_tails
#print axioms Ch6Upper.Plane56.Intervals.horizontal_bounded
#print axioms Ch6Upper.Plane56.Intervals.horizontal_interval
#print axioms Ch6Upper.Plane56.QuarticData.base_sq
#print axioms Ch6Upper.Plane56.QuarticData.plane_sq
#print axioms Ch6Upper.Plane56.QuarticData.horizontal_lt
#print axioms Ch6Upper.Plane56.QuarticData.tilted_lt
#print axioms Ch6Upper.Plane56.QuarticData.horizontal_threshold
#print axioms Ch6Upper.Plane56.QuarticData.tilted_threshold
#print axioms Ch6Upper.Plane56.QuarticData.horizontal_graph
#print axioms Ch6Upper.Plane56.QuarticData.tilted_graph
#print axioms Ch6Upper.Plane56.QuarticData.joint_graph
#print axioms Ch6Upper.Plane56.ThinError.peak_attained
#print axioms Ch6Upper.Plane56.ThinError.uniform_comparison
#print axioms Ch6Upper.Plane56.ThinError.on_closed_difference
#print axioms Ch6Upper.Plane56.ThinError.compare
#print axioms Ch6Upper.Plane56.QuarticLine.exterior_for_base
#print axioms Ch6Upper.Plane56.QuarticLine.missed_line
#print axioms Ch6Upper.Plane56.Dominant.raw_compare
#print axioms Ch6Upper.Plane56.Dominant.listed_compare
#print axioms Ch6Upper.Plane56.Dominant.upper_estimate
