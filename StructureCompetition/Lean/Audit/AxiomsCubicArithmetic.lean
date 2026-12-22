module

public import StructureCompetition.CubicArithmetic

-- Every public lemma and theorem in this chapter.

-- Algebraic.lean
#print axioms StructureCompetition.CubicArithmetic.algebraic_rational_power
#print axioms StructureCompetition.CubicArithmetic.algebraic_signCost
#print axioms StructureCompetition.CubicArithmetic.algebraic_pair_cost
#print axioms StructureCompetition.CubicArithmetic.quadratic_signCost
#print axioms StructureCompetition.CubicArithmetic.quadratic_test_iff
#print axioms StructureCompetition.CubicArithmetic.quadratic_endpoint
#print axioms StructureCompetition.CubicArithmetic.quadratic_gap

-- Clear.lean
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.denominator_pos
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.divides
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.whole_correct
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.cleared_correct
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.prepare_value
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.group_zero
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.prepare_nonzero

-- Correctness.lean
#print axioms StructureCompetition.CubicArithmetic.solve_matches
#print axioms StructureCompetition.CubicArithmetic.solve_game
#print axioms StructureCompetition.CubicArithmetic.height_has_parameter

-- Driver.lean

-- DyadicLoop.lean
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.initial
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.doubled
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.shift
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.scale_pos
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.precision
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.eventually_separated
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.advance
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.loop_correct

-- DyadicOracle.lean
#print axioms StructureCompetition.CubicArithmetic.read_expand
#print axioms StructureCompetition.CubicArithmetic.same_test
#print axioms StructureCompetition.CubicArithmetic.same_mass
#print axioms StructureCompetition.CubicArithmetic.same_oracle
#print axioms StructureCompetition.CubicArithmetic.same_solve
#print axioms StructureCompetition.CubicArithmetic.dyadic_game

-- GridBounds.lean
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.grid_cell
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.signed_cell
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.signed_width
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.grid_bounds

-- Grouping.lean
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.representatives
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.combine_grouped
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.combine_read
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.group_correct
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.zero_iff

-- IntegerRoots.lean
#print axioms StructureCompetition.CubicArithmetic.same_class_iff
#print axioms StructureCompetition.CubicArithmetic.isqrt_test
#print axioms StructureCompetition.CubicArithmetic.algebraicRoot_sq
#print axioms StructureCompetition.CubicArithmetic.algebraicRoot_ne
#print axioms StructureCompetition.CubicArithmetic.classes_independent

-- MassOracle.lean
#print axioms StructureCompetition.CubicArithmetic.exactOracle_correct
#print axioms StructureCompetition.CubicArithmetic.massOne_eval
#print axioms StructureCompetition.CubicArithmetic.massTwo_eval
#print axioms StructureCompetition.CubicArithmetic.oracleOne_correct
#print axioms StructureCompetition.CubicArithmetic.oracleTwo_correct

-- RadicalSign.lean
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.sign_correct
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.sign_zero
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.sign_pos
#print axioms StructureCompetition.CubicArithmetic.DyadicTest.sign_neg

-- Radicals.lean
#print axioms StructureCompetition.CubicArithmetic.value_embed
#print axioms StructureCompetition.CubicArithmetic.value_scale
#print axioms StructureCompetition.CubicArithmetic.value_plus
#print axioms StructureCompetition.CubicArithmetic.value_times
#print axioms StructureCompetition.CubicArithmetic.nonnegative_pair_iff
#print axioms StructureCompetition.CubicArithmetic.nonnegative_iff
#print axioms StructureCompetition.CubicArithmetic.read_opposite
#print axioms StructureCompetition.CubicArithmetic.read_pack
#print axioms StructureCompetition.CubicArithmetic.testSum_correct
#print axioms StructureCompetition.CubicArithmetic.cancellation_test

-- Solve.lean
#print axioms StructureCompetition.CubicArithmetic.degree_pos
#print axioms StructureCompetition.CubicArithmetic.oracle_correct
#print axioms StructureCompetition.CubicArithmetic.ceil_cast_rat
#print axioms StructureCompetition.CubicArithmetic.rationalCap_correct
#print axioms StructureCompetition.CubicArithmetic.exactCuts_finset
#print axioms StructureCompetition.CubicArithmetic.exactCuts_sorted
#print axioms StructureCompetition.CubicArithmetic.positiveCuts_sorted
#print axioms StructureCompetition.CubicArithmetic.walk_eq
#print axioms StructureCompetition.CubicArithmetic.positiveMenu_eq

-- SquareClasses.lean
#print axioms StructureCompetition.CubicArithmetic.ratio_sign
#print axioms StructureCompetition.CubicArithmetic.separated_chars
#print axioms StructureCompetition.CubicArithmetic.independent_radicals
