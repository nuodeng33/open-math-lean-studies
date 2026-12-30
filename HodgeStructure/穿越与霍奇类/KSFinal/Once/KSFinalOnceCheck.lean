import KSFinalAmbientCheck
import KSFinalReadCost

-- KSFinalCasimir
#print axioms KSFinal.TraceFrame
#print axioms KSFinal.TraceFrame.swap
#print axioms KSFinal.TraceFrame.raw
#print axioms KSFinal.TraceFrame.raw_val
#print axioms KSFinal.TraceFrame.raw_mem
#print axioms KSFinal.TraceFrame.raw_left
#print axioms KSFinal.TraceFrame.raw_commutes
#print axioms KSFinal.TraceFrame.raw_trace

-- KSFinalDualBasis
#print axioms KSFinal.Family.hasFrame

-- KSFinalCenterScalar
#print axioms KSFinal.ScalarCenter
#print axioms KSFinal.Family.scalarCenter_even
#print axioms KSFinal.Family.matrix_nondegenerate
#print axioms KSFinal.Family.matrixFrame

-- KSFinalAverage
#print axioms KSFinal.TraceFrame.average
#print axioms KSFinal.TraceFrame.average_val
#print axioms KSFinal.TraceFrame.average_left
#print axioms KSFinal.TraceFrame.average_commutes
#print axioms KSFinal.TraceFrame.raw_identity
#print axioms KSFinal.TraceFrame.average_trace
#print axioms KSFinal.TraceFrame.average_scalar
#print axioms KSFinal.TraceFrame.average_fixes
#print axioms KSFinal.TraceFrame.average_iff
#print axioms KSFinal.TraceFrame.average_idempotent

-- KSFinalNineFrame
#print axioms KSFinal.Family.same_commutant
#print axioms KSFinal.Family.nine_center

-- KSFinalWordAverage
#print axioms KSFinal.Family.word_average

-- KSFinalMarker
#print axioms KSFinal.lineMask
#print axioms KSFinal.lineMask_val
#print axioms KSFinal.lineMask_homogeneous
#print axioms KSFinal.Family.line_conj
#print axioms KSFinal.Family.line_sign

-- KSFinalOneMode
#print axioms KSFinal.Forms.on_one_mode

-- KSFinalOneRead
#print axioms KSFinal.Forms.oneRead
#print axioms KSFinal.Forms.oneRead_val
#print axioms KSFinal.Forms.oneRead_homogeneous
#print axioms KSFinal.Forms.measure_mask
#print axioms KSFinal.Forms.one_read
#print axioms KSFinal.Forms.once_exists

-- KSFinalUniform
#print axioms KSFinal.Actual.multiplicity
#print axioms KSFinal.Actual.rank_mult
#print axioms KSFinal.Actual.mult_incl
#print axioms KSFinal.Actual.fixed_mult
#print axioms KSFinal.Actual.dual_exists
#print axioms KSFinal.Actual.once_rational
#print axioms KSFinal.Actual.simultaneous

-- KSFinalTranspose
#print axioms KSFinal.Forms.skew_half
#print axioms KSFinal.Forms.skew_con
#print axioms KSFinal.Forms.mask_transpose
#print axioms KSFinal.Forms.measure_transpose
#print axioms KSFinal.Forms.line_transpose

-- KSFinalOriginal
#print axioms KSFinal.Actual.source_skew
#print axioms KSFinal.Actual.halfPart
#print axioms KSFinal.Actual.ordinary
#print axioms KSFinal.Actual.average_transpose
#print axioms KSFinal.Actual.ordinary_eq
#print axioms KSFinal.Actual.ordinary_original

-- KSFinalOncePeriod
#print axioms KSFinal.Actual.mult_transpose
#print axioms KSFinal.Actual.mult_period
#print axioms KSFinal.Actual.every_period

-- KSFinalShared
#print axioms KSFinal.Family.product_criterion
#print axioms KSFinal.Family.shared
#print axioms KSFinal.Family.shared_fixed
#print axioms KSFinal.Family.shared_iff

-- KSFinalBlind
#print axioms KSFinal.Background.blind
#print axioms KSFinal.Background.left_mem
#print axioms KSFinal.Background.right_mem
#print axioms KSFinal.Background.adj_mem

-- KSFinalLanguage
#print axioms KSFinal.Family.coefficients
#print axioms KSFinal.Family.zeroReads
#print axioms KSFinal.Family.anti_vanish
#print axioms KSFinal.Family.trace_mem_blind
#print axioms KSFinal.Family.shared_commutes
#print axioms KSFinal.Family.zero_blind

-- KSFinalNoZero
#print axioms KSFinal.Family.commute_sublist
#print axioms KSFinal.Family.signs_union
#print axioms KSFinal.Family.four_pair
#print axioms KSFinal.Family.opposed
#print axioms KSFinal.Family.not_zero_reads

-- KSFinalOnceCost
#print axioms KSFinal.Family.oneUse
#print axioms KSFinal.Family.shared_Z
#print axioms KSFinal.Family.shared_axis
#print axioms KSFinal.Family.left_right
#print axioms KSFinal.Family.average_mem
#print axioms KSFinal.Family.line_mem
#print axioms KSFinal.Family.mask_mem
#print axioms KSFinal.Family.one_is_exact

-- KSFinalSeven
#print axioms KSFinal.Actual.Probe
#print axioms KSFinal.Actual.first
#print axioms KSFinal.Actual.seven
#print axioms KSFinal.Actual.hyperbola
#print axioms KSFinal.Actual.hyperbola_eq
#print axioms KSFinal.Actual.coefficients
#print axioms KSFinal.Actual.coefficient_nonzero
#print axioms KSFinal.Actual.axis
#print axioms KSFinal.Actual.test
#print axioms KSFinal.Actual.test_first
#print axioms KSFinal.Actual.probe_norm

-- KSFinalSevenTest
#print axioms KSFinal.Actual.base_injective
#print axioms KSFinal.Actual.expand_axis
#print axioms KSFinal.Actual.expand_test
#print axioms KSFinal.Actual.passes
#print axioms KSFinal.Actual.probe_pair
#print axioms KSFinal.Actual.tests_shared

-- KSFinalAllPeriods
#print axioms KSFinal.Actual.universal
#print axioms KSFinal.Actual.coefficientForm
#print axioms KSFinal.Actual.form_iff_shared
#print axioms KSFinal.Actual.form_intertwines
#print axioms KSFinal.Actual.seven_test
#print axioms KSFinal.Actual.shared_period_iff

-- KSFinalReadCost
#print axioms KSFinal.Actual.allLetters
#print axioms KSFinal.Actual.background
#print axioms KSFinal.Actual.background_eq
#print axioms KSFinal.Actual.exact_read
#print axioms KSFinal.Actual.exact_original
