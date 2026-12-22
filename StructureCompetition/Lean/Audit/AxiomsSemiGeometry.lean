module

public import StructureCompetition.SemiGeometry

-- Every public lemma and theorem in this chapter.

-- Components.lean
#print axioms StructureCompetition.SemiGeometry.finite_on_paths
#print axioms StructureCompetition.SemiGeometry.components_of_homeomorph
#print axioms StructureCompetition.SemiGeometry.finite_components
#print axioms StructureCompetition.SemiGeometry.finite_embedded

-- Compose.lean
#print axioms StructureCompetition.SemiGeometry.semi_pull
#print axioms StructureCompetition.SemiGeometry.proj_pull
#print axioms StructureCompetition.SemiGeometry.sections_transfer
#print axioms StructureCompetition.SemiGeometry.semi_reassociate
#print axioms StructureCompetition.SemiGeometry.proj_reassociate
#print axioms StructureCompetition.SemiGeometry.sections_step

-- ComposeOpen.lean
#print axioms StructureCompetition.SemiGeometry.open_trans
#print axioms StructureCompetition.SemiGeometry.open_piece_trans

-- ConstantSigns.lean
#print axioms StructureCompetition.SemiGeometry.one_test
#print axioms StructureCompetition.SemiGeometry.uniform_signs
#print axioms StructureCompetition.SemiGeometry.uniform_truth

-- Cover.lean
#print axioms StructureCompetition.SemiGeometry.Covered.refine
#print axioms StructureCompetition.SemiGeometry.Covered.map
#print axioms StructureCompetition.SemiGeometry.Covered.finite
#print axioms StructureCompetition.SemiGeometry.Covered.of_finite
#print axioms StructureCompetition.SemiGeometry.Covered.of_labels

-- Crossing.lean
#print axioms StructureCompetition.SemiGeometry.cross_limits

-- Curve.lean
#print axioms StructureCompetition.SemiGeometry.curve_selection
#print axioms StructureCompetition.SemiGeometry.closure_path

-- Dense.lean
#print axioms StructureCompetition.SemiGeometry.diagram_image
#print axioms StructureCompetition.SemiGeometry.graph_open_iff
#print axioms StructureCompetition.SemiGeometry.dense_robust

-- Dimension.lean
#print axioms StructureCompetition.SemiGeometry.shows_zero
#print axioms StructureCompetition.SemiGeometry.ShowsDim.le_rank
#print axioms StructureCompetition.SemiGeometry.dims_bdd
#print axioms StructureCompetition.SemiGeometry.ShowsDim.le
#print axioms StructureCompetition.SemiGeometry.realized
#print axioms StructureCompetition.SemiGeometry.dim_mono
#print axioms StructureCompetition.SemiGeometry.increase

-- Drop.lean
#print axioms StructureCompetition.SemiGeometry.relative_interior
#print axioms StructureCompetition.SemiGeometry.dimension_drop

-- EndpointSelection.lean
#print axioms StructureCompetition.SemiGeometry.Covered.near
#print axioms StructureCompetition.SemiGeometry.interval_near
#print axioms StructureCompetition.SemiGeometry.select_near
#print axioms StructureCompetition.SemiGeometry.nearby_family

-- Endpoints.lean
#print axioms StructureCompetition.SemiGeometry.semi_lower
#print axioms StructureCompetition.SemiGeometry.semi_upper
#print axioms StructureCompetition.SemiGeometry.semi_glb
#print axioms StructureCompetition.SemiGeometry.semi_lub

-- Failure.lean
#print axioms StructureCompetition.SemiGeometry.thin_of_failure
#print axioms StructureCompetition.SemiGeometry.lift_survivor
#print axioms StructureCompetition.SemiGeometry.first_thin
#print axioms StructureCompetition.SemiGeometry.later_thin

-- Generic.lean
#print axioms StructureCompetition.SemiGeometry.lifts_union
#print axioms StructureCompetition.SemiGeometry.lifts_piece
#print axioms StructureCompetition.SemiGeometry.generic_lifting

-- Images.lean
#print axioms StructureCompetition.SemiGeometry.semi_eq
#print axioms StructureCompetition.SemiGeometry.semi_restricted_graph
#print axioms StructureCompetition.SemiGeometry.semi_image
#print axioms StructureCompetition.SemiGeometry.polynomial_diagram
#print axioms StructureCompetition.SemiGeometry.pmap_continuous

-- Interior.lean
#print axioms StructureCompetition.SemiGeometry.uniform_patch
#print axioms StructureCompetition.SemiGeometry.interior_of_closure
#print axioms StructureCompetition.SemiGeometry.closure_dimension
#print axioms StructureCompetition.SemiGeometry.Covered.semi
#print axioms StructureCompetition.SemiGeometry.Covered.interior
#print axioms StructureCompetition.SemiGeometry.section_patch

-- Isolated.lean
#print axioms StructureCompetition.SemiGeometry.coord_separation
#print axioms StructureCompetition.SemiGeometry.section_isolated

-- Iterates.lean
#print axioms StructureCompetition.SemiGeometry.semi_target
#print axioms StructureCompetition.SemiGeometry.semi_step
#print axioms StructureCompetition.SemiGeometry.semi_iter
#print axioms StructureCompetition.SemiGeometry.semi_bad

-- LocalPaths.lean
#print axioms StructureCompetition.SemiGeometry.near_paths
#print axioms StructureCompetition.SemiGeometry.lift_path
#print axioms StructureCompetition.SemiGeometry.locally_path_connected

-- Loci.lean
#print axioms StructureCompetition.SemiGeometry.semi_parameter
#print axioms StructureCompetition.SemiGeometry.semi_open_locus
#print axioms StructureCompetition.SemiGeometry.interior_image_iff
#print axioms StructureCompetition.SemiGeometry.semi_robust

-- Maximal.lean
#print axioms StructureCompetition.SemiGeometry.robust_finite
#print axioms StructureCompetition.SemiGeometry.robust_component
#print axioms StructureCompetition.SemiGeometry.closed_cover
#print axioms StructureCompetition.SemiGeometry.robust_nonempty
#print axioms StructureCompetition.SemiGeometry.maximal_strategies
#print axioms StructureCompetition.SemiGeometry.attainability

-- Midpoints.lean
#print axioms StructureCompetition.SemiGeometry.mid_unique
#print axioms StructureCompetition.SemiGeometry.mid_exists
#print axioms StructureCompetition.SemiGeometry.semi_clipped
#print axioms StructureCompetition.SemiGeometry.semi_mid

-- Minima.lean
#print axioms StructureCompetition.SemiGeometry.least_errors
#print axioms StructureCompetition.SemiGeometry.strict_iff
#print axioms StructureCompetition.SemiGeometry.simultaneous_minimum

-- Moving.lean
#print axioms StructureCompetition.SemiGeometry.match_add
#print axioms StructureCompetition.SemiGeometry.moves_insert
#print axioms StructureCompetition.SemiGeometry.moves

-- Neighborhoods.lean
#print axioms StructureCompetition.SemiGeometry.gap_self
#print axioms StructureCompetition.SemiGeometry.gap_nonneg
#print axioms StructureCompetition.SemiGeometry.gap_symm
#print axioms StructureCompetition.SemiGeometry.gap_cont
#print axioms StructureCompetition.SemiGeometry.gap_nhds
#print axioms StructureCompetition.SemiGeometry.gap_small
#print axioms StructureCompetition.SemiGeometry.semi_real_dist
#print axioms StructureCompetition.SemiGeometry.semi_gap

-- OpenCover.lean
#print axioms StructureCompetition.SemiGeometry.open_step
#print axioms StructureCompetition.SemiGeometry.forward_open
#print axioms StructureCompetition.SemiGeometry.open_transfer
#print axioms StructureCompetition.SemiGeometry.model_open
#print axioms StructureCompetition.SemiGeometry.open_cover

-- OpenTest.lean
#print axioms StructureCompetition.SemiGeometry.fiber_iff
#print axioms StructureCompetition.SemiGeometry.semi_outputs
#print axioms StructureCompetition.SemiGeometry.semi_fiber_open

-- PairInterior.lean
#print axioms StructureCompetition.SemiGeometry.fiber_near
#print axioms StructureCompetition.SemiGeometry.interior_of_pair
#print axioms StructureCompetition.SemiGeometry.fiber_unique

-- Parameters.lean
#print axioms StructureCompetition.SemiGeometry.poly_continuous
#print axioms StructureCompetition.SemiGeometry.poly_value
#print axioms StructureCompetition.SemiGeometry.value_joint
#print axioms StructureCompetition.SemiGeometry.value_fixed
#print axioms StructureCompetition.SemiGeometry.sign_near
#print axioms StructureCompetition.SemiGeometry.same_semi

-- PathCover.lean
#print axioms StructureCompetition.SemiGeometry.restrict_semi
#print axioms StructureCompetition.SemiGeometry.strip_cover
#print axioms StructureCompetition.SemiGeometry.cover_step
#print axioms StructureCompetition.SemiGeometry.cover_transfer
#print axioms StructureCompetition.SemiGeometry.model_cover
#print axioms StructureCompetition.SemiGeometry.path_cover
#print axioms StructureCompetition.SemiGeometry.finite_path_cover

-- Presentations.lean
#print axioms StructureCompetition.SemiGeometry.presents_of_graph
#print axioms StructureCompetition.SemiGeometry.diagram_comp

-- RealSections.lean
#print axioms StructureCompetition.SemiGeometry.sections_of_subfamily
#print axioms StructureCompetition.SemiGeometry.interval_sections
#print axioms StructureCompetition.SemiGeometry.nonnegative_sections
#print axioms StructureCompetition.SemiGeometry.scalar_sections

-- Realization.lean
#print axioms StructureCompetition.SemiGeometry.universal_presents
#print axioms StructureCompetition.SemiGeometry.presentation_adaptive
#print axioms StructureCompetition.SemiGeometry.presentation_lower

-- Relative.lean
#print axioms StructureCompetition.SemiGeometry.within_gap
#print axioms StructureCompetition.SemiGeometry.semi_within
#print axioms StructureCompetition.SemiGeometry.semi_nhds
#print axioms StructureCompetition.SemiGeometry.semi_closure
#print axioms StructureCompetition.SemiGeometry.semi_interior

-- Restricted.lean
#print axioms StructureCompetition.SemiGeometry.restricted_image
#print axioms StructureCompetition.SemiGeometry.semi_restricted
#print axioms StructureCompetition.SemiGeometry.along_iff
#print axioms StructureCompetition.SemiGeometry.semi_along

-- Sections.lean
#print axioms StructureCompetition.SemiGeometry.Selects.mono
#print axioms StructureCompetition.SemiGeometry.Sections.of_cover
#print axioms StructureCompetition.SemiGeometry.section_continuous
#print axioms StructureCompetition.SemiGeometry.graph_sections

-- Separation.lean
#print axioms StructureCompetition.SemiGeometry.strip_isolate
#print axioms StructureCompetition.SemiGeometry.isolate

-- Stabilization.lean
#print axioms StructureCompetition.SemiGeometry.first_drop
#print axioms StructureCompetition.SemiGeometry.later_drop
#print axioms StructureCompetition.SemiGeometry.stabilization
#print axioms StructureCompetition.SemiGeometry.stable_semi
#print axioms StructureCompetition.SemiGeometry.stable_finite
#print axioms StructureCompetition.SemiGeometry.stable_local

-- StableSets.lean
#print axioms StructureCompetition.SemiGeometry.stable_component
#print axioms StructureCompetition.SemiGeometry.dense_stable
#print axioms StructureCompetition.SemiGeometry.stable_cover
#print axioms StructureCompetition.SemiGeometry.stable_nonempty
#print axioms StructureCompetition.SemiGeometry.adaptive

-- Strips.lean
#print axioms StructureCompetition.SemiGeometry.semi_signs
#print axioms StructureCompetition.SemiGeometry.signs_strip
#print axioms StructureCompetition.SemiGeometry.label_eq
#print axioms StructureCompetition.SemiGeometry.strips

-- Trapping.lean
#print axioms StructureCompetition.SemiGeometry.derivative_sign
#print axioms StructureCompetition.SemiGeometry.fixed_on_cell
#print axioms StructureCompetition.SemiGeometry.opposite
#print axioms StructureCompetition.SemiGeometry.trapped

-- VectorSections.lean
#print axioms StructureCompetition.SemiGeometry.model_sections
#print axioms StructureCompetition.SemiGeometry.vector_sections
#print axioms StructureCompetition.SemiGeometry.continuous_selection_cover

-- Vertical.lean
#print axioms StructureCompetition.SemiGeometry.vertical_join
#print axioms StructureCompetition.SemiGeometry.path_over
#print axioms StructureCompetition.SemiGeometry.over_proj
