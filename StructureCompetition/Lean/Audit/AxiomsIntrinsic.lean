module

public import StructureCompetition.Intrinsic

-- Every public lemma and theorem in this chapter.

-- ActiveIndices.lean
#print axioms StructureCompetition.Intrinsic.Lift.active_mem
#print axioms StructureCompetition.Intrinsic.Lift.pointLift.mono
#print axioms StructureCompetition.Intrinsic.Lift.center_self
#print axioms StructureCompetition.Intrinsic.Lift.small_far

-- AllNorms.lean
#print axioms StructureCompetition.Intrinsic.Contact.Matches.measured
#print axioms StructureCompetition.Intrinsic.Contact.all_norms

-- AmbientLifts.lean
#print axioms StructureCompetition.Intrinsic.Lift.ambient_lifts

-- Auxiliary.lean
#print axioms StructureCompetition.Intrinsic.auxCube_semi

-- Average.lean
#print axioms StructureCompetition.Intrinsic.Geometric.Region.allowed
#print axioms StructureCompetition.Intrinsic.Geometric.Region.Allowed.average
#print axioms StructureCompetition.Intrinsic.Geometric.Region.slide_zero
#print axioms StructureCompetition.Intrinsic.Geometric.Region.slide_one

-- AxisCosts.lean
#print axioms StructureCompetition.Intrinsic.Axes.costs

-- BalancedChart.lean

-- BoundedEmbed.lean
#print axioms StructureCompetition.Intrinsic.Reduction.bounded_embed
#print axioms StructureCompetition.Intrinsic.Reduction.bounded_range
#print axioms StructureCompetition.Intrinsic.Reduction.bounded_iff
#print axioms StructureCompetition.Intrinsic.Reduction.semi_bounded

-- BoundedProvider.lean
#print axioms StructureCompetition.Intrinsic.proper_of_bounded
#print axioms StructureCompetition.Intrinsic.full_of_bounded

-- BoundedReduction.lean
#print axioms StructureCompetition.Intrinsic.Reduction.bounded_image
#print axioms StructureCompetition.Intrinsic.Reduction.graph_back
#print axioms StructureCompetition.Intrinsic.Reduction.balanced_of_bounded

-- ChangeTrace.lean
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.flip
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.clock_map
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.switch
#print axioms StructureCompetition.Intrinsic.Geometric.Motion.switch
#print axioms StructureCompetition.Intrinsic.Geometric.Equivalence.switch

-- ChartRealization.lean
#print axioms StructureCompetition.Intrinsic.BalancedChart.realizations
#print axioms StructureCompetition.Intrinsic.BalancedChart.intermediate_equivalence
#print axioms StructureCompetition.Intrinsic.BalancedChart.positive_equivalence

-- ClosedBalls.lean
#print axioms StructureCompetition.Intrinsic.Balls.le
#print axioms StructureCompetition.Intrinsic.Balls.prod
#print axioms StructureCompetition.Intrinsic.balls_real
#print axioms StructureCompetition.Intrinsic.balls_aux
#print axioms StructureCompetition.Intrinsic.poly_coord
#print axioms StructureCompetition.Intrinsic.balls_euclidean

-- CompactLevels.lean
#print axioms StructureCompetition.Intrinsic.image_tube
#print axioms StructureCompetition.Intrinsic.compact_level
#print axioms StructureCompetition.Intrinsic.common_cost

-- Compatible.lean
#print axioms StructureCompetition.Intrinsic.BalancedChart.compatible
#print axioms StructureCompetition.Intrinsic.BalancedChart.preserves_empty
#print axioms StructureCompetition.Intrinsic.BalancedChart.preserves_robust
#print axioms StructureCompetition.Intrinsic.BalancedChart.preserves_full

-- ComponentMenus.lean
#print axioms StructureCompetition.Intrinsic.Contact.part_robust
#print axioms StructureCompetition.Intrinsic.Contact.menus_of_matches

-- Coverage.lean
#print axioms StructureCompetition.Intrinsic.aux_metric
#print axioms StructureCompetition.Intrinsic.first_coverage

-- CubicBands.lean
#print axioms StructureCompetition.Intrinsic.TurningCubic.split
#print axioms StructureCompetition.Intrinsic.TurningCubic.unit_tests
#print axioms StructureCompetition.Intrinsic.TurningCubic.perturbed

-- CubicJump.lean
#print axioms StructureCompetition.Intrinsic.TurningCubic.one_component
#print axioms StructureCompetition.Intrinsic.TurningCubic.uniform_jump

-- Descent.lean
#print axioms StructureCompetition.Intrinsic.Contact.descends_eventually

-- DistanceGap.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.distances_lipschitz
#print axioms StructureCompetition.Intrinsic.PowerEstimate.empty_distances
#print axioms StructureCompetition.Intrinsic.PowerEstimate.distance_gap

-- EmbeddedLifts.lean
#print axioms StructureCompetition.Intrinsic.Lift.transfer
#print axioms StructureCompetition.Intrinsic.Lift.embedded_lifts

-- EmptyInterior.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.regular_chains
#print axioms StructureCompetition.Intrinsic.PowerEstimate.empty_interior
#print axioms StructureCompetition.Intrinsic.PowerEstimate.gap

-- EuclideanAxes.lean
#print axioms StructureCompetition.Intrinsic.Axes.radius_pos
#print axioms StructureCompetition.Intrinsic.Axes.radius_sq
#print axioms StructureCompetition.Intrinsic.Axes.unit_iff
#print axioms StructureCompetition.Intrinsic.Axes.square
#print axioms StructureCompetition.Intrinsic.Axes.hit_lower
#print axioms StructureCompetition.Intrinsic.Axes.fixed_unit
#print axioms StructureCompetition.Intrinsic.Axes.upper
#print axioms StructureCompetition.Intrinsic.Axes.diagonal
#print axioms StructureCompetition.Intrinsic.Axes.euclidean

-- EveryPresentation.lean
#print axioms StructureCompetition.Intrinsic.empty_menus
#print axioms StructureCompetition.Intrinsic.empty_parts
#print axioms StructureCompetition.Intrinsic.any_lower

-- FamilyDistances.lean
#print axioms StructureCompetition.Intrinsic.model_balls
#print axioms StructureCompetition.Intrinsic.Balls.family_lower
#print axioms StructureCompetition.Intrinsic.Balls.family_graph

-- FamilyGap.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.semi_distances
#print axioms StructureCompetition.Intrinsic.PowerEstimate.family_gap

-- FiberHomotopy.lean
#print axioms StructureCompetition.Intrinsic.HeightRule.shrink_project
#print axioms StructureCompetition.Intrinsic.HeightRule.shrink_zero
#print axioms StructureCompetition.Intrinsic.HeightRule.shrink_one
#print axioms StructureCompetition.Intrinsic.HeightRule.shrink_fixed
#print axioms StructureCompetition.Intrinsic.HeightRule.continuous_shrink

-- FirstBound.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.drop_push
#print axioms StructureCompetition.Intrinsic.PowerEstimate.Rapid.push
#print axioms StructureCompetition.Intrinsic.PowerEstimate.Rapid.upper
#print axioms StructureCompetition.Intrinsic.PowerEstimate.remove_first

-- FixedHomotopy.lean
#print axioms StructureCompetition.Intrinsic.Relative.homotopy_of_chart

-- FixedModel.lean
#print axioms StructureCompetition.Intrinsic.Relative.fixed_model
#print axioms StructureCompetition.Intrinsic.Relative.fixed_target

-- FullModel.lean
#print axioms StructureCompetition.Intrinsic.BalancedChart.full_models

-- HausdorffMenus.lean
#print axioms StructureCompetition.Intrinsic.FiniteMenus.hd_le
#print axioms StructureCompetition.Intrinsic.FiniteMenus.nearby
#print axioms StructureCompetition.Intrinsic.FiniteMenus.strategy_bound
#print axioms StructureCompetition.Intrinsic.FiniteMenus.hausdorff_perturbation

-- Height.lean
#print axioms StructureCompetition.Intrinsic.HeightRule.closed
#print axioms StructureCompetition.Intrinsic.HeightRule.continuous_project
#print axioms StructureCompetition.Intrinsic.HeightRule.continuous_height
#print axioms StructureCompetition.Intrinsic.HeightRule.continuous_base
#print axioms StructureCompetition.Intrinsic.HeightRule.section_id
#print axioms StructureCompetition.Intrinsic.HeightRule.onto
#print axioms StructureCompetition.Intrinsic.HeightRule.proper
#print axioms StructureCompetition.Intrinsic.HeightRule.positive_open

-- HeightPresentation.lean
#print axioms StructureCompetition.Intrinsic.restrict_domain
#print axioms StructureCompetition.Intrinsic.proper_presents

-- HeightSlack.lean
#print axioms StructureCompetition.Intrinsic.HeightRule.below
#print axioms StructureCompetition.Intrinsic.HeightRule.slack
#print axioms StructureCompetition.Intrinsic.HeightRule.neighborhood_lower

-- Hitting.lean
#print axioms StructureCompetition.Intrinsic.FiniteMenus.finite_patterns
#print axioms StructureCompetition.Intrinsic.FiniteMenus.hitting
#print axioms StructureCompetition.Intrinsic.FiniteMenus.maximal_choices

-- Horner.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.lower_add
#print axioms StructureCompetition.Intrinsic.PowerEstimate.horner

-- Induced.lean
#print axioms StructureCompetition.Intrinsic.Contact.Descends.components

-- Infimum.lean
#print axioms StructureCompetition.Intrinsic.Balls.ge
#print axioms StructureCompetition.Intrinsic.Balls.graph
#print axioms StructureCompetition.Intrinsic.Balls.inf_lower
#print axioms StructureCompetition.Intrinsic.Balls.cap_graph

-- InnerRadii.lean
#print axioms StructureCompetition.Intrinsic.Lift.center_inside
#print axioms StructureCompetition.Intrinsic.Lift.Data.fills

-- Intermediate.lean
#print axioms StructureCompetition.Intrinsic.Contact.Descends.intermediate
#print axioms StructureCompetition.Intrinsic.Contact.matching_eventually

-- Labels.lean
#print axioms StructureCompetition.Intrinsic.Contact.finite_glue
#print axioms StructureCompetition.Intrinsic.Contact.label_descent

-- Layers.lean
#print axioms StructureCompetition.Intrinsic.Contact.layer_mono
#print axioms StructureCompetition.Intrinsic.Contact.Represents.interval
#print axioms StructureCompetition.Intrinsic.Contact.Represents.constant
#print axioms StructureCompetition.Intrinsic.Contact.layer_semi
#print axioms StructureCompetition.Intrinsic.Contact.layer_image

-- LevelContact.lean
#print axioms StructureCompetition.Intrinsic.Contact.same_level
#print axioms StructureCompetition.Intrinsic.Contact.level_contact
#print axioms StructureCompetition.Intrinsic.Contact.Represents.limit

-- LevelGraph.lean
#print axioms StructureCompetition.Intrinsic.Scalar.pre
#print axioms StructureCompetition.Intrinsic.levels_semi
#print axioms StructureCompetition.Intrinsic.levels_domain

-- LiftFrame.lean
#print axioms StructureCompetition.Intrinsic.Lift.compact_patch
#print axioms StructureCompetition.Intrinsic.Lift.far.subset
#print axioms StructureCompetition.Intrinsic.Lift.Data.compact_center

-- LiftingInduction.lean
#print axioms StructureCompetition.Intrinsic.Lift.Data.fixed_indices
#print axioms StructureCompetition.Intrinsic.Lift.Data.base
#print axioms StructureCompetition.Intrinsic.Lift.Data.uniform
#print axioms StructureCompetition.Intrinsic.Lift.Data.lifts

-- LiftingMap.lean
#print axioms StructureCompetition.Intrinsic.HeightRule.test_mono
#print axioms StructureCompetition.Intrinsic.HeightRule.lifts_mono
#print axioms StructureCompetition.Intrinsic.HeightRule.positive_push
#print axioms StructureCompetition.Intrinsic.HeightRule.positive_open_map

-- MarkProvider.lean
#print axioms StructureCompetition.Intrinsic.Pullback.stratum_iff
#print axioms StructureCompetition.Intrinsic.Pullback.embedded_inverse
#print axioms StructureCompetition.Intrinsic.Pullback.inverse_graph
#print axioms StructureCompetition.Intrinsic.Pullback.image_eq
#print axioms StructureCompetition.Intrinsic.bounded_of_mark

-- MarkedDomain.lean
#print axioms StructureCompetition.Intrinsic.Marked.rule_test
#print axioms StructureCompetition.Intrinsic.Marked.rule_domain
#print axioms StructureCompetition.Intrinsic.Marked.vertical_iff

-- MarkedMotion.lean
#print axioms StructureCompetition.Intrinsic.BalancedChart.original
#print axioms StructureCompetition.Intrinsic.BalancedChart.positive_mass
#print axioms StructureCompetition.Intrinsic.BalancedChart.inside
#print axioms StructureCompetition.Intrinsic.BalancedChart.fixed_top
#print axioms StructureCompetition.Intrinsic.BalancedChart.preserve
#print axioms StructureCompetition.Intrinsic.BalancedChart.return_point
#print axioms StructureCompetition.Intrinsic.BalancedChart.turn_eq
#print axioms StructureCompetition.Intrinsic.BalancedChart.turn_zero
#print axioms StructureCompetition.Intrinsic.BalancedChart.turn_robust

-- Matching.lean
#print axioms StructureCompetition.Intrinsic.Contact.matches_of_subtype
#print axioms StructureCompetition.Intrinsic.Contact.Descends.matches

-- MaximalHeight.lean
#print axioms StructureCompetition.Intrinsic.HeightRule.zero_lifts_core
#print axioms StructureCompetition.Intrinsic.HeightRule.core_eq
#print axioms StructureCompetition.Intrinsic.HeightRule.robust_image
#print axioms StructureCompetition.Intrinsic.HeightRule.core_image

-- MaximumAxes.lean
#print axioms StructureCompetition.Intrinsic.Axes.max_lower
#print axioms StructureCompetition.Intrinsic.Axes.max_unit
#print axioms StructureCompetition.Intrinsic.Axes.maximum

-- MenuTransport.lean
#print axioms StructureCompetition.Intrinsic.Contact.move_menu
#print axioms StructureCompetition.Intrinsic.Contact.move_values
#print axioms StructureCompetition.Intrinsic.Contact.move_all

-- MotionJoin.lean
#print axioms StructureCompetition.Intrinsic.Geometric.Motion.join

-- NearbyNorms.lean
#print axioms StructureCompetition.Intrinsic.FiniteMenus.two_sided
#print axioms StructureCompetition.Intrinsic.FiniteMenus.stable_strict

-- Obstacles.lean
#print axioms StructureCompetition.Intrinsic.Obstacle.always
#print axioms StructureCompetition.Intrinsic.Obstacle.congr
#print axioms StructureCompetition.Intrinsic.Obstacle.and
#print axioms StructureCompetition.Intrinsic.Obstacle.family
#print axioms StructureCompetition.Intrinsic.Obstacle.prescribed

-- OpenPresentation.lean
#print axioms StructureCompetition.Intrinsic.Presentations.open_presentation

-- OpenProper.lean
#print axioms StructureCompetition.Intrinsic.Presentations.component_image
#print axioms StructureCompetition.Intrinsic.Presentations.part_at
#print axioms StructureCompetition.Intrinsic.Presentations.lift_at
#print axioms StructureCompetition.Intrinsic.Presentations.full_image

-- OriginalCoordinates.lean
#print axioms StructureCompetition.Intrinsic.BalancedChart.coordinate_eq
#print axioms StructureCompetition.Intrinsic.BalancedChart.lower_switch
#print axioms StructureCompetition.Intrinsic.BalancedChart.upper_switch
#print axioms StructureCompetition.Intrinsic.BalancedChart.switch_equivalence

-- OriginalPresentation.lean
#print axioms StructureCompetition.Intrinsic.BalancedChart.graph_forward
#print axioms StructureCompetition.Intrinsic.BalancedChart.marked_image
#print axioms StructureCompetition.Intrinsic.BalancedChart.reversed
#print axioms StructureCompetition.Intrinsic.BalancedChart.present_back
#print axioms StructureCompetition.Intrinsic.BalancedChart.original_model

-- Partition.lean
#print axioms StructureCompetition.Intrinsic.Presentations.Partition.identify
#print axioms StructureCompetition.Intrinsic.Presentations.Partition.family
#print axioms StructureCompetition.Intrinsic.Presentations.Partition.errors

-- Passive.lean
#print axioms StructureCompetition.Intrinsic.Presentations.sections_through_points
#print axioms StructureCompetition.Intrinsic.Presentations.passive_components

-- PatchSemi.lean
#print axioms StructureCompetition.Intrinsic.Lift.semi_zero
#print axioms StructureCompetition.Intrinsic.Lift.patch_semi
#print axioms StructureCompetition.Intrinsic.Lift.narrow_semi
#print axioms StructureCompetition.Intrinsic.Lift.buffer_semi
#print axioms StructureCompetition.Intrinsic.Lift.Data.image
#print axioms StructureCompetition.Intrinsic.Lift.Data.center_semi

-- PathMenus.lean
#print axioms StructureCompetition.Intrinsic.Presentations.confined

-- PlaneGaps.lean
#print axioms StructureCompetition.Intrinsic.Axes.same_lines
#print axioms StructureCompetition.Intrinsic.Axes.two_norms

-- PositiveImage.lean
#print axioms StructureCompetition.Intrinsic.HeightRule.positive_subset
#print axioms StructureCompetition.Intrinsic.HeightRule.exists_height
#print axioms StructureCompetition.Intrinsic.HeightRule.positive_image

-- PositiveModel.lean
#print axioms StructureCompetition.Intrinsic.AttainsProper.robust_criterion
#print axioms StructureCompetition.Intrinsic.BalancedChart.positive_models

-- PositiveOpen.lean
#print axioms StructureCompetition.Intrinsic.Realizes.positive_open_map

-- PowerBounds.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.horizontal
#print axioms StructureCompetition.Intrinsic.PowerEstimate.graph_estimates

-- PowerChoice.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.continuous_pair
#print axioms StructureCompetition.Intrinsic.PowerEstimate.rapid_pair
#print axioms StructureCompetition.Intrinsic.PowerEstimate.vertical
#print axioms StructureCompetition.Intrinsic.PowerEstimate.uniform_choice

-- PowerGraph.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.lower_graph
#print axioms StructureCompetition.Intrinsic.PowerEstimate.upper_graph

-- ProperLifts.lean
#print axioms StructureCompetition.Intrinsic.realize_by_rule
#print axioms StructureCompetition.Intrinsic.proper_realization

-- ProperMinimum.lean
#print axioms StructureCompetition.Intrinsic.AttainsProper.minimum
#print axioms StructureCompetition.Intrinsic.proper_simultaneous_minimum

-- ProperModel.lean
#print axioms StructureCompetition.Intrinsic.proper_model
#print axioms StructureCompetition.Intrinsic.proper_core_model

-- Radii.lean
#print axioms StructureCompetition.Intrinsic.Lift.radii
#print axioms StructureCompetition.Intrinsic.Lift.far.mono
#print axioms StructureCompetition.Intrinsic.Lift.Data.radii_gap

-- Rapid.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.continuous_front
#print axioms StructureCompetition.Intrinsic.PowerEstimate.continuous_drop
#print axioms StructureCompetition.Intrinsic.PowerEstimate.continuous_last
#print axioms StructureCompetition.Intrinsic.PowerEstimate.Rapid.mono
#print axioms StructureCompetition.Intrinsic.PowerEstimate.Rapid.init
#print axioms StructureCompetition.Intrinsic.PowerEstimate.Rapid.step
#print axioms StructureCompetition.Intrinsic.PowerEstimate.Rapid.bounds
#print axioms StructureCompetition.Intrinsic.PowerEstimate.LowerAt.mono
#print axioms StructureCompetition.Intrinsic.PowerEstimate.dominate
#print axioms StructureCompetition.Intrinsic.PowerEstimate.base_case

-- Reach.lean
#print axioms StructureCompetition.Intrinsic.Contact.Reaches.mono
#print axioms StructureCompetition.Intrinsic.Contact.piece_power
#print axioms StructureCompetition.Intrinsic.Contact.family_power

-- Realizes.lean
#print axioms StructureCompetition.Intrinsic.HeightRule.connected_fiber

-- Region.lean
#print axioms StructureCompetition.Intrinsic.Geometric.Region.continuous_project
#print axioms StructureCompetition.Intrinsic.Geometric.Region.down_embedding
#print axioms StructureCompetition.Intrinsic.Geometric.Region.up_embedding
#print axioms StructureCompetition.Intrinsic.Geometric.Region.projection
#print axioms StructureCompetition.Intrinsic.Geometric.Region.ext

-- RegionGraph.lean
#print axioms StructureCompetition.Intrinsic.Geometric.region_of_rule

-- RelativeLargest.lean
#print axioms StructureCompetition.Intrinsic.Relative.largest_upstairs
#print axioms StructureCompetition.Intrinsic.Relative.robust_image
#print axioms StructureCompetition.Intrinsic.Relative.robust_test

-- RelativeMinimum.lean
#print axioms StructureCompetition.Intrinsic.Relative.homotopy_of_bounded

-- RelativeOutputs.lean
#print axioms StructureCompetition.Intrinsic.Relative.exact_outputs
#print axioms StructureCompetition.Intrinsic.Relative.three_outputs

-- RelativeRobust.lean
#print axioms StructureCompetition.Intrinsic.Relative.OpenRestriction.image
#print axioms StructureCompetition.Intrinsic.Relative.robust_open
#print axioms StructureCompetition.Intrinsic.Relative.Largest.robust
#print axioms StructureCompetition.Intrinsic.Relative.base_open
#print axioms StructureCompetition.Intrinsic.Relative.positive_robust
#print axioms StructureCompetition.Intrinsic.Relative.robust_eq

-- RelativeTarget.lean

-- Reweight.lean
#print axioms StructureCompetition.Intrinsic.Marked.weight_floor
#print axioms StructureCompetition.Intrinsic.Marked.mass_floor
#print axioms StructureCompetition.Intrinsic.Marked.weight_nn
#print axioms StructureCompetition.Intrinsic.Marked.mass_pos
#print axioms StructureCompetition.Intrinsic.Marked.normalized_move
#print axioms StructureCompetition.Intrinsic.Marked.support_move
#print axioms StructureCompetition.Intrinsic.Marked.start
#print axioms StructureCompetition.Intrinsic.Marked.finish

-- RobustHeight.lean
#print axioms StructureCompetition.Intrinsic.HeightRule.zero_or_positive
#print axioms StructureCompetition.Intrinsic.HeightRule.base_open_iff
#print axioms StructureCompetition.Intrinsic.HeightRule.positive_robust
#print axioms StructureCompetition.Intrinsic.HeightRule.robust_eq

-- Scalar.lean
#print axioms StructureCompetition.Intrinsic.Scalar.polynomial
#print axioms StructureCompetition.Intrinsic.Scalar.constant
#print axioms StructureCompetition.Intrinsic.Scalar.merge
#print axioms StructureCompetition.Intrinsic.Scalar.combine_poly
#print axioms StructureCompetition.Intrinsic.Scalar.add
#print axioms StructureCompetition.Intrinsic.Scalar.mul
#print axioms StructureCompetition.Intrinsic.Scalar.sub

-- ScalarOrder.lean
#print axioms StructureCompetition.Intrinsic.Scalar.max_value
#print axioms StructureCompetition.Intrinsic.Scalar.min_value
#print axioms StructureCompetition.Intrinsic.Scalar.pow
#print axioms StructureCompetition.Intrinsic.Scalar.le

-- ScaleConstraint.lean
#print axioms StructureCompetition.Intrinsic.Marked.factor_bounds
#print axioms StructureCompetition.Intrinsic.Marked.scaled
#print axioms StructureCompetition.Intrinsic.Marked.lower_coordinate
#print axioms StructureCompetition.Intrinsic.Marked.scale_bound
#print axioms StructureCompetition.Intrinsic.Marked.move_height
#print axioms StructureCompetition.Intrinsic.Marked.one_height

-- SectionEquivalence.lean
#print axioms StructureCompetition.Intrinsic.Geometric.Region.section_equivalence
#print axioms StructureCompetition.Intrinsic.Geometric.Region.full_equivalence

-- SharpProjection.lean
#print axioms StructureCompetition.Intrinsic.sharp_projection_one
#print axioms StructureCompetition.Intrinsic.sharp_projection_succ
#print axioms StructureCompetition.Intrinsic.sharp_projection

-- ShellStep.lean
#print axioms StructureCompetition.Intrinsic.Lift.buffer_test
#print axioms StructureCompetition.Intrinsic.Lift.Data.shell_step

-- ShellTests.lean
#print axioms StructureCompetition.Intrinsic.Lift.Data.first
#print axioms StructureCompetition.Intrinsic.Lift.Data.second

-- Shells.lean
#print axioms StructureCompetition.Intrinsic.Lift.Data.length_graph
#print axioms StructureCompetition.Intrinsic.Lift.Data.length_power
#print axioms StructureCompetition.Intrinsic.Lift.Data.shell_semi

-- SignPresentation.lean
#print axioms StructureCompetition.Intrinsic.agrees_of_signs
#print axioms StructureCompetition.Intrinsic.sign_obstacle
#print axioms StructureCompetition.Intrinsic.height_presentation

-- SlackCost.lean
#print axioms StructureCompetition.Intrinsic.Lift.slack_cost
#print axioms StructureCompetition.Intrinsic.Lift.pointLift.buffer

-- SlideMotion.lean
#print axioms StructureCompetition.Intrinsic.Geometric.Region.mix_poly
#print axioms StructureCompetition.Intrinsic.Geometric.Region.slide_motion

-- Smaller.lean
#print axioms StructureCompetition.Intrinsic.Lift.smaller
#print axioms StructureCompetition.Intrinsic.Lift.Data.shell_cost

-- StableEquivalence.lean
#print axioms StructureCompetition.Intrinsic.Realizes.full
#print axioms StructureCompetition.Intrinsic.stable_equivalence

-- StableOpen.lean
#print axioms StructureCompetition.Intrinsic.Presentations.same_family
#print axioms StructureCompetition.Intrinsic.Presentations.stable_outputs
#print axioms StructureCompetition.Intrinsic.Presentations.stable_menu_open_proper

-- StableProper.lean
#print axioms StructureCompetition.Intrinsic.Realizes.attains
#print axioms StructureCompetition.Intrinsic.proper_minimum

-- StableSigns.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.fiber_signs
#print axioms StructureCompetition.Intrinsic.PowerEstimate.regular_near_zero

-- StepGraphs.lean
#print axioms StructureCompetition.Intrinsic.first_graph
#print axioms StructureCompetition.Intrinsic.poly_init
#print axioms StructureCompetition.Intrinsic.graph_step
#print axioms StructureCompetition.Intrinsic.step_semi

-- Symmetry.lean
#print axioms StructureCompetition.Intrinsic.Presentations.finite_quotient
#print axioms StructureCompetition.Intrinsic.Presentations.identity_choice
#print axioms StructureCompetition.Intrinsic.Presentations.passive_factor

-- TopVertex.lean
#print axioms StructureCompetition.Intrinsic.Marked.normalized.bound
#print axioms StructureCompetition.Intrinsic.Marked.normalized.trim_eq
#print axioms StructureCompetition.Intrinsic.Marked.normalized.nonempty
#print axioms StructureCompetition.Intrinsic.Marked.top_vertex
#print axioms StructureCompetition.Intrinsic.Marked.above_zero
#print axioms StructureCompetition.Intrinsic.Marked.above_positive
#print axioms StructureCompetition.Intrinsic.Marked.condition

-- TraceMaps.lean
#print axioms StructureCompetition.Intrinsic.Geometric.clock_injective
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.domain
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.eval
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.comp
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.identity
#print axioms StructureCompetition.Intrinsic.Geometric.Motion.stationary

-- TracePairs.lean
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.pair
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.polynomial
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.snd
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.time

-- Traces.lean
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.of_relation
#print axioms StructureCompetition.Intrinsic.Geometric.Trace.of_poly
#print axioms StructureCompetition.Intrinsic.Geometric.semi_clock

-- Transport.lean
#print axioms StructureCompetition.Intrinsic.FiniteMenus.cost_isometric
#print axioms StructureCompetition.Intrinsic.FiniteMenus.transport
#print axioms StructureCompetition.Intrinsic.FiniteMenus.single_pool

-- TubeLifts.lean
#print axioms StructureCompetition.Intrinsic.Lift.narrow_mem
#print axioms StructureCompetition.Intrinsic.Lift.Data.tube
#print axioms StructureCompetition.Intrinsic.Lift.Data.initial_step

-- TurnAbove.lean
#print axioms StructureCompetition.Intrinsic.BalancedChart.top_graph
#print axioms StructureCompetition.Intrinsic.BalancedChart.turnUp_zero
#print axioms StructureCompetition.Intrinsic.BalancedChart.turnUp_graph

-- TurnEquivalence.lean
#print axioms StructureCompetition.Intrinsic.BalancedChart.region_equivalence

-- TurnTrace.lean
#print axioms StructureCompetition.Intrinsic.BalancedChart.down_embed
#print axioms StructureCompetition.Intrinsic.BalancedChart.continuous_turn
#print axioms StructureCompetition.Intrinsic.BalancedChart.trace_turn
#print axioms StructureCompetition.Intrinsic.BalancedChart.trace_last

-- UniformCubic.lean
#print axioms StructureCompetition.Intrinsic.TurningCubic.bounded
#print axioms StructureCompetition.Intrinsic.TurningCubic.uniform_compact
#print axioms StructureCompetition.Intrinsic.TurningCubic.proper
#print axioms StructureCompetition.Intrinsic.TurningCubic.polynomial

-- UniformPolynomial.lean
#print axioms StructureCompetition.Intrinsic.PowerEstimate.join_inverse
#print axioms StructureCompetition.Intrinsic.PowerEstimate.plug_step
#print axioms StructureCompetition.Intrinsic.PowerEstimate.continuous_plug
#print axioms StructureCompetition.Intrinsic.PowerEstimate.uniform_plug
#print axioms StructureCompetition.Intrinsic.PowerEstimate.uniform_polynomial

-- VertexGuards.lean
#print axioms StructureCompetition.Intrinsic.Marked.vector_balls
#print axioms StructureCompetition.Intrinsic.Marked.closed_guard
#print axioms StructureCompetition.Intrinsic.Marked.trim_scalar
#print axioms StructureCompetition.Intrinsic.Marked.sum_scalar
#print axioms StructureCompetition.Intrinsic.Marked.above_scalar

-- VertexRule.lean
#print axioms StructureCompetition.Intrinsic.Marked.has_guard
#print axioms StructureCompetition.Intrinsic.Marked.offset_scalar
#print axioms StructureCompetition.Intrinsic.Marked.gate_scalar
#print axioms StructureCompetition.Intrinsic.Marked.rule_definable

-- VerticalIntervals.lean
#print axioms StructureCompetition.Intrinsic.HeightRule.vertical_zero
#print axioms StructureCompetition.Intrinsic.HeightRule.vertical_lower
#print axioms StructureCompetition.Intrinsic.HeightRule.vertical_compact
#print axioms StructureCompetition.Intrinsic.HeightRule.vertical_interval
#print axioms StructureCompetition.Intrinsic.HeightRule.project_fiber

-- Visits.lean
#print axioms StructureCompetition.Intrinsic.Contact.visit_semi
#print axioms StructureCompetition.Intrinsic.Contact.visit_small

-- Wedge.lean
#print axioms StructureCompetition.Intrinsic.sector_semi
#print axioms StructureCompetition.Intrinsic.sector_base_semi
#print axioms StructureCompetition.Intrinsic.copy_semi
#print axioms StructureCompetition.Intrinsic.sharp_semi

-- WeightGraph.lean
#print axioms StructureCompetition.Intrinsic.Marked.weight_poly
#print axioms StructureCompetition.Intrinsic.Marked.mass_poly
#print axioms StructureCompetition.Intrinsic.Marked.motion_relation
