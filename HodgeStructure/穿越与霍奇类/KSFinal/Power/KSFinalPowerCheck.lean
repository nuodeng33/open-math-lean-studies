import KSFinalCheck
import KSFinalRigidity
import KSFinalOdd
import KSFinalGram
import KSFinalFour
import KSFinalInternal

-- KSFinalRigidity
#print axioms KSFinal.no_shift
#print axioms KSFinal.generator_rigid

-- KSFinalOdd
#print axioms KSFinal.Family.pair_product
#print axioms KSFinal.Family.pairs
#print axioms KSFinal.Family.Z_pair
#print axioms KSFinal.Family.pairs_words
#print axioms KSFinal.Family.resolve_odd

-- KSFinalGram
#print axioms KSFinal.Family.trace_same_degree
#print axioms KSFinal.Family.trace_extract_same_degree
#print axioms KSFinal.Family.grade_projection

-- KSFinalFour
#print axioms KSFinal.Four.M
#print axioms KSFinal.Four.C
#print axioms KSFinal.Four.X
#print axioms KSFinal.Four.Y
#print axioms KSFinal.Four.Z
#print axioms KSFinal.Four.H
#print axioms KSFinal.Four.A
#print axioms KSFinal.Four.B
#print axioms KSFinal.Four.D
#print axioms KSFinal.Four.valid
#print axioms KSFinal.Four.symmetry
#print axioms KSFinal.Four.cup
#print axioms KSFinal.Four.omega
#print axioms KSFinal.Four.same_tensor
#print axioms KSFinal.Four.distinct
#print axioms KSFinal.Four.no_recovery

-- KSFinalAction
#print axioms KSFinal.act
#print axioms KSFinal.act_val
#print axioms KSFinal.act_product
#print axioms KSFinal.act_square
#print axioms KSFinal.act_anti
#print axioms KSFinal.Frame.family
#print axioms KSFinal.act_word
#print axioms KSFinal.right_power

-- KSFinalActAlt
#print axioms KSFinal.actProduct
#print axioms KSFinal.actProduct_word
#print axioms KSFinal.actProduct_val
#print axioms KSFinal.evaluate
#print axioms KSFinal.evaluate_val
#print axioms KSFinal.actProduct_alt

-- KSFinalEvenBasis
#print axioms KSFinal.Frame.tests
#print axioms KSFinal.Frame.basisList
#print axioms KSFinal.Frame.basic
#print axioms KSFinal.Frame.list_cons
#print axioms KSFinal.Frame.basic_unit
#print axioms KSFinal.Frame.tests_head
#print axioms KSFinal.Frame.tests_pair
#print axioms KSFinal.Frame.tests_list
#print axioms KSFinal.Frame.tests_basic
#print axioms KSFinal.Frame.combine
#print axioms KSFinal.Frame.combine_injective
#print axioms KSFinal.Frame.combine_bijective

-- KSFinalEvenTrace
#print axioms KSFinal.regularTrace
#print axioms KSFinal.regularTrace_cyclic
#print axioms KSFinal.regularTrace_one
#print axioms KSFinal.Frame.trace_nonempty_basic
#print axioms KSFinal.Frame.trace_reverse

-- KSFinalNondeg
#print axioms KSFinal.Frame.dual_exists
#print axioms KSFinal.Frame.trace_pair_zero
#print axioms KSFinal.Frame.trace_nondegenerate

-- KSFinalFilter
#print axioms KSFinal.filterRun
#print axioms KSFinal.filterValue
#print axioms KSFinal.filter_eigen
#print axioms KSFinal.filter_mem
#print axioms KSFinal.filter_zero
#print axioms KSFinal.filter_ne
#print axioms KSFinal.isolate
#print axioms KSFinal.recover_by_filter

-- KSFinalSpectrum
#print axioms KSFinal.signLevel
#print axioms KSFinal.signSpectrum
#print axioms KSFinal.signal
#print axioms KSFinal.signal_separated
#print axioms KSFinal.sum_signs
#print axioms KSFinal.signal_formula

-- KSFinalProjector
#print axioms KSFinal.Family.trace_move
#print axioms KSFinal.Family.trace_axes
#print axioms KSFinal.Family.proj
#print axioms KSFinal.Family.proj_val
#print axioms KSFinal.Family.proj_commute
#print axioms KSFinal.Family.proj_letter
#print axioms KSFinal.Family.proj_idem
#print axioms KSFinal.Family.sum_axes
#print axioms KSFinal.Family.sum_on_proj
#print axioms KSFinal.Family.recover_projector

-- KSFinalMask
#print axioms KSFinal.filter_mask
#print axioms KSFinal.recover_mask

-- KSFinalAdjoint
#print axioms KSFinal.Adjoint
#print axioms KSFinal.Adjoint.mask
#print axioms KSFinal.Adjoint.mask_val
#print axioms KSFinal.Adjoint.mask_fixed
#print axioms KSFinal.Adjoint.mask_image
#print axioms KSFinal.Adjoint.mask_idem
#print axioms KSFinal.Family.τ_adjoint
#print axioms KSFinal.Family.proj_adjoint
#print axioms KSFinal.Family.proj_mask

-- KSFinalResponse
#print axioms KSFinal.Family.response
#print axioms KSFinal.Family.response_val
#print axioms KSFinal.Family.response_raw
#print axioms KSFinal.Family.response_mask
#print axioms KSFinal.Family.single_recovery

-- KSFinalCup
#print axioms KSFinal.Forms.Square
#print axioms KSFinal.Forms.Fourth
#print axioms KSFinal.Forms.halfWedge
#print axioms KSFinal.Forms.contraction
#print axioms KSFinal.Forms.flip
#print axioms KSFinal.Forms.by_trace
#print axioms KSFinal.Forms.side
#print axioms KSFinal.Forms.side'
#print axioms KSFinal.Forms.halfWedge_contract

-- KSFinalForm
#print axioms KSFinal.Forms.inv_skew
#print axioms KSFinal.Forms.adjoint
#print axioms KSFinal.Forms.adjoint_val
#print axioms KSFinal.Forms.adjoint_fixed
#print axioms KSFinal.Forms.adjoint_trace
#print axioms KSFinal.Forms.skew_input
#print axioms KSFinal.Forms.skew_axis
#print axioms KSFinal.Forms.contracted_axis

-- KSFinalOmega
#print axioms KSFinal.Forms.packet
#print axioms KSFinal.Forms.packet_contract
#print axioms KSFinal.Forms.measure
#print axioms KSFinal.Forms.measure_val
#print axioms KSFinal.Forms.tr
#print axioms KSFinal.Forms.observe_packet
#print axioms KSFinal.Forms.recover
#print axioms KSFinal.Forms.generated

-- KSFinalDetect
#print axioms KSFinal.filter_on_mask
#print axioms KSFinal.signal_separated_above
#print axioms KSFinal.signal_injective
#print axioms KSFinal.detect_level

-- KSFinalRead
#print axioms KSFinal.Family.proj_range
#print axioms KSFinal.Family.response_gain
#print axioms KSFinal.Family.response_eigen
#print axioms KSFinal.Family.isolate_axes
#print axioms KSFinal.Family.no_larger_level
#print axioms KSFinal.Family.read_axes

-- KSFinalIdentify
#print axioms KSFinal.Family.size_bound
#print axioms KSFinal.Family.identify
#print axioms KSFinal.Forms.identifiable

-- KSFinalSkew
#print axioms KSFinal.pairing
#print axioms KSFinal.pairing_val
#print axioms KSFinal.pairing_spin
#print axioms KSFinal.rev_even
#print axioms KSFinal.pairing_skew
#print axioms KSFinal.pairing_alt
#print axioms KSFinal.pairing_nondegenerate
#print axioms KSFinal.pairing_selfadjoint

-- KSFinalModel
#print axioms KSFinal.Frame.matrices
#print axioms KSFinal.Frame.vector_matrix
#print axioms KSFinal.Frame.pairing_unit
#print axioms KSFinal.Frame.pairing_transpose
#print axioms KSFinal.Frame.matrix_selfadjoint

-- KSFinalRegular
#print axioms KSFinal.Frame.pair_spin_matrix
#print axioms KSFinal.Frame.twist_exists
#print axioms KSFinal.Frame.matrix_size
#print axioms KSFinal.Frame.regular_recovery

-- KSFinalInverse
#print axioms KSFinal.Frame.sharp
#print axioms KSFinal.Frame.sharp_val
#print axioms KSFinal.Frame.sharp_sym
#print axioms KSFinal.Frame.sharp_unique
#print axioms KSFinal.Frame.sharp_invariant
#print axioms KSFinal.Frame.sharp_transport
#print axioms KSFinal.Frame.inverse
#print axioms KSFinal.Frame.inverse_sum
#print axioms KSFinal.Frame.inverse_natural

-- KSFinalInvariant
#print axioms KSFinal.spin_inv
#print axioms KSFinal.spin_onto
#print axioms KSFinal.act_spin
#print axioms KSFinal.coefficient
#print axioms KSFinal.coefficient_val
#print axioms KSFinal.coefficient_natural
#print axioms KSFinal.Frame.contracted
#print axioms KSFinal.Frame.fourForm
#print axioms KSFinal.Frame.contracted_invariant
#print axioms KSFinal.Frame.four_invariant
#print axioms KSFinal.Frame.four_independent

-- KSFinalCoordinates
#print axioms KSFinal.Frame.coordinate
#print axioms KSFinal.Frame.four_coordinates
#print axioms KSFinal.Frame.common_packet

-- KSFinalAlternating
#print axioms KSFinal.halfCup
#print axioms KSFinal.halfCup_val
#print axioms KSFinal.vanishing_cup
#print axioms KSFinal.squareAlternating

-- KSFinalFourForm
#print axioms KSFinal.Frame.form_skew
#print axioms KSFinal.Frame.alternating
#print axioms KSFinal.Frame.alternating_val
#print axioms KSFinal.Frame.alternating_spin
#print axioms KSFinal.Frame.alternating_independent

-- KSFinalCircle
#print axioms KSFinal.pin_pair
#print axioms KSFinal.pencil_unit
#print axioms KSFinal.spin_circle

-- KSFinalVisible
#print axioms KSFinal.Forms.measure_zero
#print axioms KSFinal.Forms.packet_nonzero

-- KSFinalInternal
#print axioms KSFinal.slots
#print axioms KSFinal.Frame.regular_packet
