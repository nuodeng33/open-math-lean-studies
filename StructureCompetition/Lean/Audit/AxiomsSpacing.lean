module

public import StructureCompetition.Spacing

-- Every public lemma and theorem in this chapter.

-- Confinement.lean
#print axioms StructureCompetition.Spacing.BoundedMenus.confined
#print axioms StructureCompetition.Spacing.Assumptions.boundedMenus
#print axioms StructureCompetition.Spacing.LongGapLaw.confined
#print axioms StructureCompetition.Spacing.Assumptions.of_edge_limits

-- Core.lean
#print axioms StructureCompetition.Spacing.Menu.mono
#print axioms StructureCompetition.Spacing.Menu.node_mem
#print axioms StructureCompetition.Spacing.Menu.strict_between
#print axioms StructureCompetition.Spacing.Menu.countLE_le
#print axioms StructureCompetition.Spacing.Menu.countLE_bracket
#print axioms StructureCompetition.Spacing.Problem.value_le_iff
#print axioms StructureCompetition.Spacing.Problem.edgeCost_le
#print axioms StructureCompetition.Spacing.Problem.edge_of_valid
#print axioms StructureCompetition.Spacing.Problem.edge_bounds
#print axioms StructureCompetition.Spacing.Problem.values_finite
#print axioms StructureCompetition.Spacing.Problem.optimum_le
#print axioms StructureCompetition.Spacing.Problem.exists_optimal

-- Counterexample.lean
#print axioms StructureCompetition.Spacing.Oscillation.value_ge
#print axioms StructureCompetition.Spacing.Oscillation.witness_optimal
#print axioms StructureCompetition.Spacing.Oscillation.first_edge
#print axioms StructureCompetition.Spacing.Oscillation.first_cost_eq
#print axioms StructureCompetition.Spacing.Oscillation.first_scaled_tendsto
#print axioms StructureCompetition.Spacing.Oscillation.first_cost_not_convergent
#print axioms StructureCompetition.Spacing.Oscillation.no_sequential_law
#print axioms StructureCompetition.Spacing.Oscillation.threshold_not_sequential

-- Discrepancy.lean
#print axioms StructureCompetition.Spacing.Menu.countLE_negative
#print axioms StructureCompetition.Spacing.Menu.countLE_one_le
#print axioms StructureCompetition.Spacing.MassBound.ratio_error
#print axioms StructureCompetition.Spacing.MassBound.empirical_error_unit
#print axioms StructureCompetition.Spacing.MassBound.empirical_error

-- Grid.lean
#print axioms StructureCompetition.Spacing.mem_integerGrid
#print axioms StructureCompetition.Spacing.integerGrid_walls
#print axioms StructureCompetition.Spacing.integerGrid_bounds
#print axioms StructureCompetition.Spacing.integerGrid_round
#print axioms StructureCompetition.Spacing.Fine.real_grow
#print axioms StructureCompetition.Spacing.Fine.large
#print axioms StructureCompetition.Spacing.Fine.of_mesh
#print axioms StructureCompetition.Spacing.Fine.of_integer

-- Linear.lean
#print axioms StructureCompetition.Spacing.total_lt_of_strict
#print axioms StructureCompetition.Spacing.Family.of_pointwise
#print axioms StructureCompetition.Spacing.linear_family
#print axioms StructureCompetition.Spacing.linear_cumulative
#print axioms StructureCompetition.Spacing.linear_level
#print axioms StructureCompetition.Spacing.linear_assumptions
#print axioms StructureCompetition.Spacing.linear_spacing

-- Main.lean
#print axioms StructureCompetition.Spacing.Family.close_level
#print axioms StructureCompetition.Spacing.Assumptions.deviations
#print axioms StructureCompetition.Spacing.Assumptions.count_tendsto
#print axioms StructureCompetition.Spacing.Assumptions.empirical_tendsto
#print axioms StructureCompetition.Spacing.spacing

-- Optimum.lean
#print axioms StructureCompetition.Spacing.Assumptions.exists_unique_level
#print axioms StructureCompetition.Spacing.Assumptions.feasible
#print axioms StructureCompetition.Spacing.Assumptions.optimal_sequence
#print axioms StructureCompetition.Spacing.Assumptions.lower
#print axioms StructureCompetition.Spacing.Assumptions.upper
#print axioms StructureCompetition.Spacing.Assumptions.optimum_tendsto

-- Oscillation.lean
#print axioms StructureCompetition.Spacing.Oscillation.total_half
#print axioms StructureCompetition.Spacing.Oscillation.half_family
#print axioms StructureCompetition.Spacing.Oscillation.grid_fine
#print axioms StructureCompetition.Spacing.Oscillation.confined
#print axioms StructureCompetition.Spacing.Oscillation.cost_iff
#print axioms StructureCompetition.Spacing.Oscillation.assumptions
#print axioms StructureCompetition.Spacing.Oscillation.level
#print axioms StructureCompetition.Spacing.Oscillation.optimum_tendsto
#print axioms StructureCompetition.Spacing.Oscillation.points_last
#print axioms StructureCompetition.Spacing.Oscillation.points_step
#print axioms StructureCompetition.Spacing.Oscillation.points_on_grid
#print axioms StructureCompetition.Spacing.Oscillation.witness_valid
#print axioms StructureCompetition.Spacing.Oscillation.witness_le

-- Prefix.lean
#print axioms StructureCompetition.Spacing.eventually_massBound
#print axioms StructureCompetition.Spacing.MassBound.segment
#print axioms StructureCompetition.Spacing.MassBound.whole
#print axioms StructureCompetition.Spacing.MassBound.prefix_suffix
#print axioms StructureCompetition.Spacing.eventually_above

-- Profile.lean
#print axioms StructureCompetition.Spacing.cumulative_zero
#print axioms StructureCompetition.Spacing.unit_left
#print axioms StructureCompetition.Spacing.unit_right
#print axioms StructureCompetition.Spacing.Positive.bounds
#print axioms StructureCompetition.Spacing.Positive.reciprocal
#print axioms StructureCompetition.Spacing.Positive.int
#print axioms StructureCompetition.Spacing.Positive.sub_cumulative
#print axioms StructureCompetition.Spacing.Positive.mean
#print axioms StructureCompetition.Spacing.Positive.strict
#print axioms StructureCompetition.Spacing.Positive.total_pos
#print axioms StructureCompetition.Spacing.Positive.cumulative_cont
#print axioms StructureCompetition.Spacing.Positive.exists_cut
#print axioms StructureCompetition.Spacing.Positive.cumulative_control
#print axioms StructureCompetition.Spacing.Family.positive
#print axioms StructureCompetition.Spacing.Family.total_cont
#print axioms StructureCompetition.Spacing.Family.exists_unique_level
#print axioms StructureCompetition.Spacing.Family.sub_cumulative_anti

-- Quantiles.lean
#print axioms StructureCompetition.Spacing.eventually_good_menu

-- Sequence.lean
#print axioms StructureCompetition.Spacing.bad_subsequence
#print axioms StructureCompetition.Spacing.sample_tendsto
#print axioms StructureCompetition.Spacing.SequentialLaw.threshold
#print axioms StructureCompetition.Spacing.Assumptions.of_sequential
