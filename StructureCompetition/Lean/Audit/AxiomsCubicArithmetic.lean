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

-- Correctness.lean
#print axioms StructureCompetition.CubicArithmetic.solve_matches
#print axioms StructureCompetition.CubicArithmetic.solve_game
#print axioms StructureCompetition.CubicArithmetic.height_has_parameter

-- Driver.lean

-- MassOracle.lean
#print axioms StructureCompetition.CubicArithmetic.exactOracle_correct
#print axioms StructureCompetition.CubicArithmetic.massOne_eval
#print axioms StructureCompetition.CubicArithmetic.massTwo_eval
#print axioms StructureCompetition.CubicArithmetic.oracleOne_correct
#print axioms StructureCompetition.CubicArithmetic.oracleTwo_correct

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
