import KSFinalOnceCheck
import KSFinalCombined

-- KSFinalEnergy
#print axioms KSFinal.Energy
#print axioms KSFinal.Energy.sq
#print axioms KSFinal.Energy.nonneg
#print axioms KSFinal.Energy.vanishes
#print axioms KSFinal.Energy.sq_smul
#print axioms KSFinal.Energy.sq_add
#print axioms KSFinal.Energy.sq_sub
#print axioms KSFinal.Energy.midpoint
#print axioms KSFinal.Energy.within
#print axioms KSFinal.Energy.similar
#print axioms KSFinal.Energy.orthogonal
#print axioms KSFinal.Energy.midpoint_error

-- KSFinalPairedCost
#print axioms KSFinal.Energy.cost_pair
#print axioms KSFinal.Energy.lower
#print axioms KSFinal.Energy.at_half
#print axioms KSFinal.Energy.upper
#print axioms KSFinal.Energy.threshold

-- KSFinalBalance
#print axioms KSFinal.Energy.balance
#print axioms KSFinal.Energy.balance_val
#print axioms KSFinal.Energy.balance_keeps
#print axioms KSFinal.Energy.balance_pair
#print axioms KSFinal.Energy.balance_new
#print axioms KSFinal.Energy.simultaneous

-- KSFinalFrobenius
#print axioms KSFinal.Energy.frobenius
#print axioms KSFinal.Energy.frobenius_val
#print axioms KSFinal.Energy.frobenius_sq
#print axioms KSFinal.Energy.frobenius_left
#print axioms KSFinal.Energy.frobenius_right
#print axioms KSFinal.Energy.frobenius_adj

-- KSFinalSides
#print axioms KSFinal.Family.side
#print axioms KSFinal.Family.sideSquare
#print axioms KSFinal.Family.side_nz
#print axioms KSFinal.Family.side_sq
#print axioms KSFinal.Family.side_pair
#print axioms KSFinal.Family.left_right_exists

-- KSFinalMetric
#print axioms KSFinal.Family.Adapted
#print axioms KSFinal.Family.adapted_exists
#print axioms KSFinal.Family.Adapted.invariant
#print axioms KSFinal.Family.Adapted.word_similar
#print axioms KSFinal.Family.Adapted.mask

-- KSFinalMetricProjection
#print axioms KSFinal.Family.different
#print axioms KSFinal.Family.perpendicular
#print axioms KSFinal.Family.orthogonal_eight

-- KSFinalHalf
#print axioms KSFinal.Family.half_witness
#print axioms KSFinal.Family.exact_half
#print axioms KSFinal.Family.joint_half

-- KSFinalTableAdjoint
#print axioms KSFinal.Actual.signed_adjoint
#print axioms KSFinal.Actual.rational_adjoint
#print axioms KSFinal.Actual.abs_axis
#print axioms KSFinal.Actual.rational_orth
#print axioms KSFinal.Actual.actual_orth
#print axioms KSFinal.Actual.chi_orthogonal
#print axioms KSFinal.Actual.actual_adapted

-- KSFinalHalfTable
#print axioms KSFinal.Actual.rational_metric
#print axioms KSFinal.Actual.frobenius_threshold
#print axioms KSFinal.Actual.frobenius_flip
#print axioms KSFinal.Actual.originalError
#print axioms KSFinal.Actual.error_iff
#print axioms KSFinal.Actual.half_or_one

-- KSFinalStableWords
#print axioms KSFinal.Family.stable_pair
#print axioms KSFinal.Family.letters_equal

-- KSFinalMarkedLower
#print axioms KSFinal.Actual.five
#print axioms KSFinal.Actual.four
#print axioms KSFinal.Actual.trial
#print axioms KSFinal.Actual.factor
#print axioms KSFinal.Actual.steady
#print axioms KSFinal.Actual.trial_ne
#print axioms KSFinal.Actual.factor_similarity
#print axioms KSFinal.Actual.uniform_pair
#print axioms KSFinal.Actual.uniform_lower

-- KSFinalMarkedUpper
#print axioms KSFinal.Family.perpendicular_all
#print axioms KSFinal.Family.orthogonal_all
#print axioms KSFinal.Family.line_background

-- KSFinalCompensation
#print axioms KSFinal.Actual.allAxes
#print axioms KSFinal.Actual.line
#print axioms KSFinal.Actual.anchor
#print axioms KSFinal.Actual.full_apply
#print axioms KSFinal.Actual.split_anchor
#print axioms KSFinal.Actual.full_orthogonal
#print axioms KSFinal.Actual.compensated
#print axioms KSFinal.Actual.compensation_error
#print axioms KSFinal.Actual.compensation_background
#print axioms KSFinal.Actual.ordinary_threshold

-- KSFinalOblique
#print axioms KSFinal.Energy.Oblique
#print axioms KSFinal.Energy.factor
#print axioms KSFinal.Energy.separates
#print axioms KSFinal.Energy.factor_ge
#print axioms KSFinal.Energy.Oblique.bessel
#print axioms KSFinal.Energy.Oblique.cross_u
#print axioms KSFinal.Energy.Oblique.cross_v

-- KSFinalObliqueBound
#print axioms KSFinal.Energy.Oblique.pair_bound
#print axioms KSFinal.Energy.Oblique.inevitable
#print axioms KSFinal.Energy.Oblique.line_q
#print axioms KSFinal.Energy.Oblique.half_upper
#print axioms KSFinal.Energy.Oblique.exact

-- KSFinalNullLines
#print axioms KSFinal.Actual.table
#print axioms KSFinal.Actual.euclidean
#print axioms KSFinal.Actual.north
#print axioms KSFinal.Actual.south
#print axioms KSFinal.Actual.plus
#print axioms KSFinal.Actual.minus
#print axioms KSFinal.Actual.north_eq
#print axioms KSFinal.Actual.south_eq
#print axioms KSFinal.Actual.north_t
#print axioms KSFinal.Actual.south_t
#print axioms KSFinal.Actual.north_sq
#print axioms KSFinal.Actual.south_sq
#print axioms KSFinal.Actual.polar_anti
#print axioms KSFinal.Actual.null_pair
#print axioms KSFinal.Actual.null_metric
#print axioms KSFinal.Actual.line_pos

-- KSFinalPlaneMetric
#print axioms KSFinal.Actual.trace_direction
#print axioms KSFinal.Actual.null_projection
#print axioms KSFinal.Actual.normal_axis
#print axioms KSFinal.Actual.null_model

-- KSFinalUnmarked
#print axioms KSFinal.Actual.O
#print axioms KSFinal.Actual.plainLetters
#print axioms KSFinal.Actual.plain
#print axioms KSFinal.Actual.unmarked
#print axioms KSFinal.Actual.plain_le
#print axioms KSFinal.Actual.preserves
#print axioms KSFinal.Actual.AxisInput
#print axioms KSFinal.Actual.table_self
#print axioms KSFinal.Actual.input_of_axis
#print axioms KSFinal.Actual.plus_input
#print axioms KSFinal.Actual.minus_input

-- KSFinalInvariantLine
#print axioms KSFinal.Actual.multiplicity_adjoint
#print axioms KSFinal.Actual.input_mask
#print axioms KSFinal.Actual.input_signal
#print axioms KSFinal.Actual.unmarked_preserves
#print axioms KSFinal.Actual.null_vanish
#print axioms KSFinal.Actual.no_cross

-- KSFinalFourCosts
#print axioms KSFinal.Actual.repeated_threshold
#print axioms KSFinal.Actual.plain_threshold
#print axioms KSFinal.Actual.plain_background
#print axioms KSFinal.Actual.four_costs
#print axioms KSFinal.Actual.strict_improvement

-- KSFinalScaling
#print axioms KSFinal.Energy.pairedScaling
#print axioms KSFinal.Energy.scale_zero
#print axioms KSFinal.Energy.Oblique.scaling_lower

-- KSFinalBoost
#print axioms KSFinal.Actual.D
#print axioms KSFinal.Actual.D_sq
#print axioms KSFinal.Actual.D_symm
#print axioms KSFinal.Actual.D_directions
#print axioms KSFinal.Actual.boost
#print axioms KSFinal.Actual.transport
#print axioms KSFinal.Actual.boost_symm
#print axioms KSFinal.Actual.boost_comp
#print axioms KSFinal.Actual.boost_inv
#print axioms KSFinal.Actual.transport_val
#print axioms KSFinal.Actual.transport_adj
#print axioms KSFinal.Actual.transport_directions

-- KSFinalNonlinear
#print axioms KSFinal.Actual.equivariant
#print axioms KSFinal.Actual.scaled_of_equivariant
#print axioms KSFinal.Actual.scaled_of_unmarked
#print axioms KSFinal.Actual.nonlinearError
#print axioms KSFinal.Actual.midpoint_equivariant
#print axioms KSFinal.Actual.nonlinear_threshold

-- KSFinalTransportLaw
#print axioms KSFinal.Actual.D_adj
#print axioms KSFinal.Actual.D_crossing
#print axioms KSFinal.Actual.D_central
#print axioms KSFinal.Actual.boost_adj
#print axioms KSFinal.Actual.transport_mul
#print axioms KSFinal.Actual.transport_trace
#print axioms KSFinal.Actual.transport_fixed
#print axioms KSFinal.Actual.transport_dual
#print axioms KSFinal.Actual.transport_H

-- KSFinalMixed
#print axioms KSFinal.Actual.atom
#print axioms KSFinal.Actual.polarTerm
#print axioms KSFinal.Actual.polarDiff
#print axioms KSFinal.Actual.polarScale
#print axioms KSFinal.Actual.transported_pair
#print axioms KSFinal.Actual.transport_atom
#print axioms KSFinal.Actual.response_sum
#print axioms KSFinal.Actual.transport_response
#print axioms KSFinal.Actual.transport_read

-- KSFinalEquivariance
#print axioms KSFinal.Actual.plain_central
#print axioms KSFinal.Actual.unmarked_equivariant
#print axioms KSFinal.Actual.full_barrier

-- KSFinalTwoPairs
#print axioms KSFinal.TwoPairs.recover
#print axioms KSFinal.TwoPairs.resolve

-- KSFinalFramePair
#print axioms KSFinal.TwoPairs.common_left
#print axioms KSFinal.TwoPairs.common_right
#print axioms KSFinal.TwoPairs.disjoint
#print axioms KSFinal.TwoPairs.two_frames

-- KSFinalSmallFrames
#print axioms KSFinal.Actual.negFirst
#print axioms KSFinal.Actual.negLast
#print axioms KSFinal.Actual.partner
#print axioms KSFinal.Actual.partner_eq
#print axioms KSFinal.Actual.weight3
#print axioms KSFinal.Actual.blend
#print axioms KSFinal.Actual.testX
#print axioms KSFinal.Actual.testY
#print axioms KSFinal.Actual.fourX
#print axioms KSFinal.Actual.fourY
#print axioms KSFinal.Actual.blend_norm
#print axioms KSFinal.Actual.four_normal

-- KSFinalPairProduct
#print axioms KSFinal.Actual.vecQ
#print axioms KSFinal.Actual.vecQ_axis
#print axioms KSFinal.Actual.vecQ_blend
#print axioms KSFinal.Actual.base_rat
#print axioms KSFinal.Actual.rational_vector
#print axioms KSFinal.Actual.rational_period
#print axioms KSFinal.Actual.fourPass
#print axioms KSFinal.Actual.says_first
#print axioms KSFinal.Actual.says_others

-- KSFinalPairExpansion
#print axioms KSFinal.Actual.sample_orthogonal
#print axioms KSFinal.Actual.sample_weights
#print axioms KSFinal.Actual.sample_pair
#print axioms KSFinal.Actual.test_index
#print axioms KSFinal.Actual.four_implies
#print axioms KSFinal.Actual.four_iff

-- KSFinalFrameKernel
#print axioms KSFinal.Actual.Vec8
#print axioms KSFinal.Actual.formQ
#print axioms KSFinal.Actual.constraints
#print axioms KSFinal.Actual.kernel_test
#print axioms KSFinal.Actual.fixed_vec
#print axioms KSFinal.Actual.mixed_anti
#print axioms KSFinal.Actual.kernel_intertwines

-- KSFinalSharpFour
#print axioms KSFinal.Actual.orthogonal_universal
#print axioms KSFinal.Actual.missing
#print axioms KSFinal.Actual.minimum_four

-- KSFinalCombined
#print axioms KSFinal.Actual.fourBackground
#print axioms KSFinal.Actual.four_background
#print axioms KSFinal.Actual.joint_cost
#print axioms KSFinal.Actual.probes_and_recovery
