import KSFinalHalfCheck
import KSFinalComplexTypes

-- KSFinalRadicals
#print axioms KSFinal.Quartic.s
#print axioms KSFinal.Quartic.t
#print axioms KSFinal.Quartic.s_sq
#print axioms KSFinal.Quartic.t_sq
#print axioms KSFinal.Quartic.nonSquare
#print axioms KSFinal.Quartic.independent_s
#print axioms KSFinal.Quartic.independent_t
#print axioms KSFinal.Quartic.independent

-- KSFinalQuarticField
#print axioms KSFinal.Quartic.encode
#print axioms KSFinal.Quartic.encode_val
#print axioms KSFinal.Quartic.encode_inj
#print axioms KSFinal.Quartic.times_s
#print axioms KSFinal.Quartic.times_t
#print axioms KSFinal.Quartic.rat_mem
#print axioms KSFinal.Quartic.fieldAlgebra
#print axioms KSFinal.Quartic.rank_four
#print axioms KSFinal.Quartic.inv_closed
#print axioms KSFinal.Quartic.field4
#print axioms KSFinal.Quartic.field_degree
#print axioms KSFinal.Quartic.s_mem
#print axioms KSFinal.Quartic.t_mem

-- KSFinalParameters
#print axioms KSFinal.Quartic.Parameters
#print axioms KSFinal.Quartic.step
#print axioms KSFinal.Quartic.small_step
#print axioms KSFinal.Quartic.unit_pair
#print axioms KSFinal.Quartic.canonical
#print axioms KSFinal.Quartic.parameters_exist

-- KSFinalDominance
#print axioms KSFinal.Quartic.br
#print axioms KSFinal.Quartic.br_add
#print axioms KSFinal.Quartic.br_scale
#print axioms KSFinal.Quartic.br_eq
#print axioms KSFinal.Quartic.sq_diff
#print axioms KSFinal.Quartic.sq_plus
#print axioms KSFinal.Quartic.sq_three
#print axioms KSFinal.Quartic.hasScale
#print axioms KSFinal.Quartic.br_bound
#print axioms KSFinal.Quartic.br_small
#print axioms KSFinal.Quartic.dominant

-- KSFinalQuarticFrame
#print axioms KSFinal.Quartic.X
#print axioms KSFinal.Quartic.Y
#print axioms KSFinal.Quartic.coordinates
#print axioms KSFinal.Quartic.frame_norm
#print axioms KSFinal.Quartic.posA
#print axioms KSFinal.Quartic.posB
#print axioms KSFinal.Quartic.U
#print axioms KSFinal.Quartic.V
#print axioms KSFinal.Quartic.P
#print axioms KSFinal.Quartic.firstPart
#print axioms KSFinal.Quartic.first_expand
#print axioms KSFinal.Quartic.second_expand

-- KSFinalQuarticExpand
#print axioms KSFinal.Quartic.join
#print axioms KSFinal.Quartic.join_times
#print axioms KSFinal.Quartic.first_join
#print axioms KSFinal.Quartic.smallPart
#print axioms KSFinal.Quartic.constantPart
#print axioms KSFinal.Quartic.moving
#print axioms KSFinal.Quartic.sidePart
#print axioms KSFinal.Quartic.C1
#print axioms KSFinal.Quartic.C2
#print axioms KSFinal.Quartic.C3
#print axioms KSFinal.Quartic.frame_expand

-- KSFinalQuarticCoefficients
#print axioms KSFinal.Quartic.join_zero
#print axioms KSFinal.Quartic.join_commutes
#print axioms KSFinal.Quartic.parts
#print axioms KSFinal.Quartic.bracket_fixed
#print axioms KSFinal.Quartic.constant_fixed
#print axioms KSFinal.Quartic.P_sq

-- KSFinalQuarticDominant
#print axioms KSFinal.Quartic.hasScale_mul
#print axioms KSFinal.Quartic.scale_all
#print axioms KSFinal.Quartic.main_axis

-- KSFinalQuarticSignals
#print axioms KSFinal.Quartic.diagonal_split
#print axioms KSFinal.Quartic.get_pair
#print axioms KSFinal.Quartic.moving_odd
#print axioms KSFinal.Quartic.side_even

-- KSFinalQuarticRecovery
#print axioms KSFinal.Quartic.all_moving
#print axioms KSFinal.Quartic.recover_others
#print axioms KSFinal.Quartic.shared_of_quartic
#print axioms KSFinal.Quartic.complete
#print axioms KSFinal.Quartic.one_period

-- KSFinalQuarticRank
#print axioms KSFinal.Quartic.cast8
#print axioms KSFinal.Quartic.real_vector
#print axioms KSFinal.Quartic.transverse
#print axioms KSFinal.Quartic.dotS
#print axioms KSFinal.Quartic.dotS_val
#print axioms KSFinal.Quartic.dependent
#print axioms KSFinal.Quartic.rank_obstruction

-- KSFinalQuarticResult
#print axioms KSFinal.Quartic.periodLetters
#print axioms KSFinal.Quartic.periodMaps
#print axioms KSFinal.Quartic.maps_eq
#print axioms KSFinal.Quartic.degree_obstruction
#print axioms KSFinal.Quartic.degree_four
#print axioms KSFinal.Quartic.individual_risk

-- KSFinalDivisors
#print axioms KSFinal.Quartic.typeTwo
#print axioms KSFinal.Quartic.chi_type
#print axioms KSFinal.Quartic.split_two
#print axioms KSFinal.Quartic.two_add
#print axioms KSFinal.Quartic.squares
#print axioms KSFinal.Quartic.product
#print axioms KSFinal.Quartic.generatedByTwo
#print axioms KSFinal.Quartic.square_mem
#print axioms KSFinal.Quartic.product_mem
#print axioms KSFinal.Quartic.products_eq

-- KSFinalDivisorRead
#print axioms KSFinal.Quartic.Packet
#print axioms KSFinal.Quartic.read
#print axioms KSFinal.Quartic.read_linear
#print axioms KSFinal.Quartic.readMap
#print axioms KSFinal.Quartic.read_divisor
#print axioms KSFinal.Quartic.read_products

-- KSFinalDefect
#print axioms KSFinal.Quartic.defect
#print axioms KSFinal.Quartic.testUnit
#print axioms KSFinal.Quartic.testUnit_val
#print axioms KSFinal.Quartic.certificate
#print axioms KSFinal.Quartic.defect_val
#print axioms KSFinal.Quartic.certificate_val
#print axioms KSFinal.Quartic.defect_zero
#print axioms KSFinal.Quartic.certificate_zero
#print axioms KSFinal.Quartic.table_signal

-- KSFinalDefectValue
#print axioms KSFinal.Quartic.observed_signals
#print axioms KSFinal.Quartic.defect_observed
#print axioms KSFinal.Quartic.certificate_observed
#print axioms KSFinal.Quartic.not_products

-- KSFinalComplexFrame
#print axioms KSFinal.Quartic.cx
#print axioms KSFinal.Quartic.Jc
#print axioms KSFinal.Quartic.complexMat
#print axioms KSFinal.Quartic.cx_dot
#print axioms KSFinal.Quartic.cx_basis
#print axioms KSFinal.Quartic.cx_scale
#print axioms KSFinal.Quartic.cx_period
#print axioms KSFinal.Quartic.complex_weights

-- KSFinalQuarticRaw
#print axioms KSFinal.Quartic.raw_entry
#print axioms KSFinal.Quartic.certificate_chi
#print axioms KSFinal.Quartic.certificate_raw
#print axioms KSFinal.Quartic.raw_not_products
#print axioms KSFinal.Quartic.real_entry
#print axioms KSFinal.Quartic.real_observed
#print axioms KSFinal.Quartic.separates_period
#print axioms KSFinal.Quartic.exists_separation

-- KSFinalSplitFixed
#print axioms KSFinal.Quartic.split_unique
#print axioms KSFinal.Quartic.shared_selfadjoint
#print axioms KSFinal.Quartic.rational_divisors

-- KSFinalTypes
#print axioms KSFinal.Quartic.type_scale
#print axioms KSFinal.Quartic.marked_type
#print axioms KSFinal.Quartic.type_iff
#print axioms KSFinal.Quartic.marked_independent

-- KSFinalFrequency
#print axioms KSFinal.Quartic.Frequency.offset
#print axioms KSFinal.Quartic.Frequency.offset_val
#print axioms KSFinal.Quartic.Frequency.separate

-- KSFinalAdSquare
#print axioms KSFinal.Quartic.byAd
#print axioms KSFinal.Quartic.oscillate
#print axioms KSFinal.Quartic.osc_val
#print axioms KSFinal.Quartic.ad_pull
#print axioms KSFinal.Quartic.osc_pull
#print axioms KSFinal.Quartic.osc_block
#print axioms KSFinal.Quartic.osc_pair

-- KSFinalDiagonals
#print axioms KSFinal.Quartic.ia
#print axioms KSFinal.Quartic.ib
#print axioms KSFinal.Quartic.col
#print axioms KSFinal.Quartic.ia_ne_ib
#print axioms KSFinal.Quartic.ia_ne
#print axioms KSFinal.Quartic.ib_ne
#print axioms KSFinal.Quartic.col_separate
#print axioms KSFinal.Quartic.col_diagonal
#print axioms KSFinal.Quartic.fst_equal
#print axioms KSFinal.Quartic.snd_equal
#print axioms KSFinal.Quartic.col_first
#print axioms KSFinal.Quartic.col_last
#print axioms KSFinal.Quartic.size
#print axioms KSFinal.Quartic.col_square
#print axioms KSFinal.Quartic.first_size
#print axioms KSFinal.Quartic.next_size

-- KSFinalRates
#print axioms KSFinal.Quartic.mass
#print axioms KSFinal.Quartic.rate
#print axioms KSFinal.Quartic.block
#print axioms KSFinal.Quartic.rate_zero
#print axioms KSFinal.Quartic.rate_bound
#print axioms KSFinal.Quartic.mass_ne
#print axioms KSFinal.Quartic.rate_pos
#print axioms KSFinal.Quartic.block_square
#print axioms KSFinal.Quartic.total
#print axioms KSFinal.Quartic.block_commute
#print axioms KSFinal.Quartic.total_commute

-- KSFinalModePair
#print axioms KSFinal.Quartic.br_slot
#print axioms KSFinal.Quartic.mixed
#print axioms KSFinal.Quartic.br_mixed
#print axioms KSFinal.Quartic.fAd
#print axioms KSFinal.Quartic.mean
#print axioms KSFinal.Quartic.spread
#print axioms KSFinal.Quartic.mixed_frequencies

-- KSFinalLieSplit
#print axioms KSFinal.Quartic.closed
#print axioms KSFinal.Quartic.containsParts
#print axioms KSFinal.Quartic.numerical_gap
#print axioms KSFinal.Quartic.isolate
#print axioms KSFinal.Quartic.all_high

-- KSFinalLieAxes
#print axioms KSFinal.Quartic.undo_scale
#print axioms KSFinal.Quartic.solve_pair
#print axioms KSFinal.Quartic.leftAxis
#print axioms KSFinal.Quartic.rightAxis
#print axioms KSFinal.Quartic.left_sq
#print axioms KSFinal.Quartic.axes_mixed
#print axioms KSFinal.Quartic.axis_members

-- KSFinalLieCenter
#print axioms KSFinal.Quartic.double_bracket
#print axioms KSFinal.Quartic.sum_blocks
#print axioms KSFinal.Quartic.first_block

-- KSFinalLieClosure
#print axioms KSFinal.Quartic.complete_star
#print axioms KSFinal.Quartic.star_all
#print axioms KSFinal.Quartic.lie_generation

-- KSFinalTensorSlots
#print axioms KSFinal.Quartic.ArrayT
#print axioms KSFinal.Quartic.inSlot
#print axioms KSFinal.Quartic.action
#print axioms KSFinal.Quartic.slot_add
#print axioms KSFinal.Quartic.slot_scale
#print axioms KSFinal.Quartic.slot_same
#print axioms KSFinal.Quartic.slot_other
#print axioms KSFinal.Quartic.linearAction
#print axioms KSFinal.Quartic.linearTensor

-- KSFinalTensorAction
#print axioms KSFinal.Quartic.twice_action
#print axioms KSFinal.Quartic.action_commutator
#print axioms KSFinal.Quartic.stabilizer_closed
#print axioms KSFinal.Quartic.liftArray
#print axioms KSFinal.Quartic.action_cast
#print axioms KSFinal.Quartic.quit_rational

-- KSFinalEveryTensor
#print axioms KSFinal.Quartic.dot_actual
#print axioms KSFinal.Quartic.all_actions
#print axioms KSFinal.Quartic.universal_tensor

-- KSFinalPolarPacket
#print axioms KSFinal.Quartic.polarized_certificates

-- KSFinalTensorPair
#print axioms KSFinal.Quartic.asArray
#print axioms KSFinal.Quartic.tensor_two
#print axioms KSFinal.Quartic.tensor_two_iff
#print axioms KSFinal.Quartic.pair_intertwines
#print axioms KSFinal.Quartic.detectsAll
#print axioms KSFinal.Quartic.complete_of_all

-- KSFinalQuarticPeriod
#print axioms KSFinal.Quartic.optimal_field
#print axioms KSFinal.Quartic.single_period

-- KSFinalComplexTypes
#print axioms KSFinal.Quartic.complex_base_inj
#print axioms KSFinal.Quartic.complex_transpose
#print axioms KSFinal.Quartic.complex_type
#print axioms KSFinal.Quartic.cx_observation
#print axioms KSFinal.Quartic.cx_raw
#print axioms KSFinal.Quartic.typed_separation
