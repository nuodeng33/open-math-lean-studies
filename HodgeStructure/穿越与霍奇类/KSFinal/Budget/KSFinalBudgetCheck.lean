import KSFinalQuarticCheck
import KSFinalCubicPoint

-- KSFinalRotations
#print axioms KSFinal.Budget.basic
#print axioms KSFinal.Budget.rotations
#print axioms KSFinal.Budget.in_rot
#print axioms KSFinal.Budget.swapped
#print axioms KSFinal.Budget.br_neg_right
#print axioms KSFinal.Budget.br_neg_left
#print axioms KSFinal.Budget.rotationsOn
#print axioms KSFinal.Budget.in_rot_on
#print axioms KSFinal.Budget.same_start
#print axioms KSFinal.Budget.basic_closed
#print axioms KSFinal.Budget.rotations_on_closed
#print axioms KSFinal.Budget.rotations_closed

-- KSFinalOpenSpan
#print axioms KSFinal.Budget.continuous_form
#print axioms KSFinal.Budget.attainable
#print axioms KSFinal.Budget.attainable_closed
#print axioms KSFinal.Budget.eventual_span

-- KSFinalJets
#print axioms KSFinal.Budget.jet
#print axioms KSFinal.Budget.jet.position
#print axioms KSFinal.Budget.jet.direction
#print axioms KSFinal.Budget.jet.add
#print axioms KSFinal.Budget.jet.smul
#print axioms KSFinal.Budget.jet.bracket
#print axioms KSFinal.Budget.jet.isolate

-- KSFinalTwoLayers
#print axioms KSFinal.Budget.X_cross_Y
#print axioms KSFinal.Budget.left_cross
#print axioms KSFinal.Budget.bracket_vanish
#print axioms KSFinal.Budget.twice_left
#print axioms KSFinal.Budget.recover_pair
#print axioms KSFinal.Budget.recover_next
#print axioms KSFinal.Budget.from_two_layers

-- KSFinalFourCoordinates
#print axioms KSFinal.Budget.enough
#print axioms KSFinal.Budget.Readings
#print axioms KSFinal.Budget.Readings.separate
#print axioms KSFinal.Budget.off_one
#print axioms KSFinal.Budget.coordinate_data
#print axioms KSFinal.Budget.readings_exist

-- KSFinalFourPackets
#print axioms KSFinal.Budget.Readings.S
#print axioms KSFinal.Budget.Readings.T
#print axioms KSFinal.Budget.Readings.a
#print axioms KSFinal.Budget.Readings.b
#print axioms KSFinal.Budget.Readings.c
#print axioms KSFinal.Budget.Readings.e
#print axioms KSFinal.Budget.Readings.xcoef
#print axioms KSFinal.Budget.Readings.ycoef
#print axioms KSFinal.Budget.Readings.reading
#print axioms KSFinal.Budget.Readings.reading_rotation
#print axioms KSFinal.Budget.Readings.by_parts
#print axioms KSFinal.Budget.Readings.tail
#print axioms KSFinal.Budget.Readings.continuous_tail
#print axioms KSFinal.Budget.Readings.ac
#print axioms KSFinal.Budget.Readings.bc
#print axioms KSFinal.Budget.Readings.ae
#print axioms KSFinal.Budget.Readings.be

-- KSFinalReconstruction
#print axioms KSFinal.Budget.Readings.expansion
#print axioms KSFinal.Budget.Readings.high
#print axioms KSFinal.Budget.Readings.centre_read
#print axioms KSFinal.Budget.Readings.continuous_high
#print axioms KSFinal.Budget.Readings.rest
#print axioms KSFinal.Budget.Readings.continuous_rest
#print axioms KSFinal.Budget.Readings.signal_read
#print axioms KSFinal.Budget.Readings.generated
#print axioms KSFinal.Budget.Readings.generated_le
#print axioms KSFinal.Budget.Readings.generated_closed
#print axioms KSFinal.Budget.Readings.in_generated
#print axioms KSFinal.Budget.Readings.first_attainable
#print axioms KSFinal.Budget.Readings.jet_exists
#print axioms KSFinal.Budget.Readings.all_small

-- KSFinalDomain
#print axioms KSFinal.Budget.Bundle
#print axioms KSFinal.Budget.eval₀
#print axioms KSFinal.Budget.eval₀_val
#print axioms KSFinal.Budget.FamilyData
#print axioms KSFinal.Budget.FamilyData.complete
#print axioms KSFinal.Budget.FamilyData.all
#print axioms KSFinal.Budget.FamilyData.all_complete
#print axioms KSFinal.Budget.Readings.leftVector
#print axioms KSFinal.Budget.Readings.rightVector
#print axioms KSFinal.Budget.Readings.rawX
#print axioms KSFinal.Budget.Readings.rawY
#print axioms KSFinal.Budget.Readings.denX
#print axioms KSFinal.Budget.Readings.denY
#print axioms KSFinal.Budget.Readings.good
#print axioms KSFinal.Budget.Readings.eventually_good
#print axioms KSFinal.Budget.Readings.vDot_scaled
#print axioms KSFinal.Budget.Readings.raw_normX
#print axioms KSFinal.Budget.Readings.raw_normY
#print axioms KSFinal.Budget.Readings.raw_perp

-- KSFinalNormalize
#print axioms KSFinal.Budget.Readings.denX_mem
#print axioms KSFinal.Budget.Readings.denY_mem
#print axioms KSFinal.Budget.Readings.frames
#print axioms KSFinal.Budget.Readings.scaled_period
#print axioms KSFinal.Budget.Readings.unnormalized
#print axioms KSFinal.Budget.Readings.left_expansion
#print axioms KSFinal.Budget.Readings.right_expansion
#print axioms KSFinal.Budget.Readings.bilinear

-- KSFinalMixing
#print axioms KSFinal.Budget.Readings.joint_scalar
#print axioms KSFinal.Budget.Readings.recover_reading
#print axioms KSFinal.Budget.Readings.every_tensor
#print axioms KSFinal.Budget.Readings.punctured
#print axioms KSFinal.Budget.Readings.family_exists

-- KSFinalExactBudget
#print axioms KSFinal.Budget.FamilyData.conditions
#print axioms KSFinal.Budget.FamilyData.obstruction
#print axioms KSFinal.Budget.FamilyData.needed
#print axioms KSFinal.Budget.fields_all
#print axioms KSFinal.Budget.fields_complete
#print axioms KSFinal.Budget.total_degree

-- KSFinalCommon
#print axioms KSFinal.Budget.FamilyData.letters
#print axioms KSFinal.Budget.FamilyData.maps
#print axioms KSFinal.Budget.FamilyData.products
#print axioms KSFinal.Budget.FamilyData.basic_le
#print axioms KSFinal.Budget.FamilyData.common_eq
#print axioms KSFinal.Budget.FamilyData.each_le
#print axioms KSFinal.Budget.FamilyData.products_le
#print axioms KSFinal.Budget.FamilyData.independent_types
#print axioms KSFinal.Budget.FamilyData.products_eq
#print axioms KSFinal.Budget.FamilyData.polarized
#print axioms KSFinal.Budget.FamilyData.all_tests

-- KSFinalShort
#print axioms KSFinal.Budget.short
#print axioms KSFinal.Budget.shortDec
#print axioms KSFinal.Budget.short_star
#print axioms KSFinal.Budget.short_all
#print axioms KSFinal.Budget.six_layers

-- KSFinalThreeCoordinates
#print axioms KSFinal.Budget.enough₃
#print axioms KSFinal.Budget.three_readings
#print axioms KSFinal.Budget.Readings.short_reading
#print axioms KSFinal.Budget.Readings.six_small

-- KSFinalSixTests
#print axioms KSFinal.Budget.FamilyData.six
#print axioms KSFinal.Budget.pair_control
#print axioms KSFinal.Budget.Readings.six_detect
#print axioms KSFinal.Budget.six_exists

-- KSFinalShortEven
#print axioms KSFinal.Budget.usable
#print axioms KSFinal.Budget.small_letter
#print axioms KSFinal.Budget.commute_even
#print axioms KSFinal.Budget.witness
#print axioms KSFinal.Budget.witness_unit
#print axioms KSFinal.Budget.FamilyData.short_pair

-- KSFinalShortBlind
#print axioms KSFinal.Budget.reverse_anti
#print axioms KSFinal.Budget.trace_odd_unit
#print axioms KSFinal.Budget.trace_blind
#print axioms KSFinal.Budget.pair_data

-- KSFinalJointDivisor
#print axioms KSFinal.Budget.FamilyData.square_in
#print axioms KSFinal.Budget.FamilyData.shared_read
#print axioms KSFinal.Budget.FamilyData.one_use
#print axioms KSFinal.Budget.FamilyData.free_of_divisors

-- KSFinalJointHalf
#print axioms KSFinal.Budget.FamilyData.six_blind
#print axioms KSFinal.Budget.FamilyData.six_identity
#print axioms KSFinal.Budget.FamilyData.six_certificate
#print axioms KSFinal.Budget.FamilyData.six_error
#print axioms KSFinal.Budget.FamilyData.sharp
#print axioms KSFinal.Budget.FamilyData.sharp_of_six
#print axioms KSFinal.Budget.three_enough
#print axioms KSFinal.Budget.three_not_four

-- KSFinalDegreeThree
#print axioms KSFinal.Budget.cube_not_rat
#print axioms KSFinal.Budget.simple_cube
#print axioms KSFinal.Budget.cube_exists
#print axioms KSFinal.Budget.rationals_three
#print axioms KSFinal.Budget.rationals_four

-- KSFinalCubicPoint
#print axioms KSFinal.Budget.one_index
#print axioms KSFinal.Budget.singleton_maps
#print axioms KSFinal.Budget.singleton_products
#print axioms KSFinal.Budget.cubicPeriod
#print axioms KSFinal.Budget.single_cubic
#print axioms KSFinal.Budget.genuine_cubic
