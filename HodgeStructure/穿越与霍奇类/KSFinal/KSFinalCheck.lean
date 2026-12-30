import KSFinalTransfer
import KSFinalThirtyTwo

-- KSFinalExterior
#print axioms KSFinal.contract_natural
#print axioms KSFinal.pullAssociated
#print axioms KSFinal.change_natural
#print axioms KSFinal.exterior_natural
#print axioms KSFinal.injective_map
#print axioms KSFinal.injective_ι

-- KSFinalScale
#print axioms KSFinal.scaleEven
#print axioms KSFinal.scaleEven_pair
#print axioms KSFinal.scaleEven_comp
#print axioms KSFinal.scaleEquiv
#print axioms KSFinal.subEven
#print axioms KSFinal.subEven_pair
#print axioms KSFinal.subEven_val
#print axioms KSFinal.subEven_injective

-- KSFinalPeriod
#print axioms KSFinal.similarity
#print axioms KSFinal.similarity_pair
#print axioms KSFinal.similarity_injective
#print axioms KSFinal.period
#print axioms KSFinal.period_sq
#print axioms KSFinal.period_transport
#print axioms KSFinal.intertwine_period

-- KSFinalParity
#print axioms KSFinal.antipodal
#print axioms KSFinal.map_antipodal
#print axioms KSFinal.exterior_antipodal
#print axioms KSFinal.involute_exterior
#print axioms KSFinal.exterior_inv_involute
#print axioms KSFinal.involute_fixed_even
#print axioms KSFinal.wedge_degree
#print axioms KSFinal.rightLetter
#print axioms KSFinal.rightLetter_inj
#print axioms KSFinal.embedAlt
#print axioms KSFinal.even_output

-- KSFinalSpin
#print axioms KSFinal.conjugate_in
#print axioms KSFinal.rho
#print axioms KSFinal.rho_ι
#print axioms KSFinal.reduce_conj
#print axioms KSFinal.rho_norm
#print axioms KSFinal.spinAction
#print axioms KSFinal.map_spinAction
#print axioms KSFinal.alt_spinAction

-- KSFinalObserve
#print axioms KSFinal.leftAction
#print axioms KSFinal.leftAction_apply
#print axioms KSFinal.observe
#print axioms KSFinal.observe_val
#print axioms KSFinal.observe_eval
#print axioms KSFinal.observe_injective
#print axioms KSFinal.observe_transport
#print axioms KSFinal.leftAction_inv
#print axioms KSFinal.fixed_iff_commutes
#print axioms KSFinal.all_fixed_iff

-- KSFinalWords
#print axioms KSFinal.contract_zero
#print axioms KSFinal.word
#print axioms KSFinal.word_val
#print axioms KSFinal.altWord
#print axioms KSFinal.word_exterior
#print axioms KSFinal.word_orthogonal
#print axioms KSFinal.alternate_word

-- KSFinalFormula
#print axioms KSFinal.embed_ιMulti
#print axioms KSFinal.alternating_formula
#print axioms KSFinal.normalized_formula
#print axioms KSFinal.observe_formula
#print axioms KSFinal.degree_one

-- KSFinalDimension
#print axioms KSFinal.letter_unit
#print axioms KSFinal.swapParity
#print axioms KSFinal.swapParity_injective
#print axioms KSFinal.finite_clifford
#print axioms KSFinal.finite_even
#print axioms KSFinal.rank_clifford
#print axioms KSFinal.rank_even
#print axioms KSFinal.rank_coefficients

-- KSFinalSeparation
#print axioms KSFinal.vanishes
#print axioms KSFinal.separate_one
#print axioms KSFinal.separate_all

-- KSFinalFrame
#print axioms KSFinal.Frame
#print axioms KSFinal.Frame.exists_frame
#print axioms KSFinal.Frame.test
#print axioms KSFinal.Frame.letters
#print axioms KSFinal.Frame.tailWord
#print axioms KSFinal.Frame.frontWord
#print axioms KSFinal.Frame.test_unit
#print axioms KSFinal.Frame.front_unit
#print axioms KSFinal.Frame.letters_nil
#print axioms KSFinal.Frame.letters_cons
#print axioms KSFinal.Frame.letters_unit
#print axioms KSFinal.Frame.tail_unit
#print axioms KSFinal.Frame.test_letter
#print axioms KSFinal.Frame.test_letters
#print axioms KSFinal.Frame.tail_sign
#print axioms KSFinal.Frame.separate

-- KSFinalAssemble
#print axioms KSFinal.Frame.wrap_even
#print axioms KSFinal.Frame.letters_even
#print axioms KSFinal.Frame.single_even
#print axioms KSFinal.Frame.assemble
#print axioms KSFinal.Frame.assemble_val
#print axioms KSFinal.Frame.assemble_injective
#print axioms KSFinal.Frame.assemble_bijective
#print axioms KSFinal.Frame.expansion
#print axioms KSFinal.Frame.coeff
#print axioms KSFinal.Frame.coeff_val
#print axioms KSFinal.Frame.reconstruct

-- KSFinalDecode
#print axioms KSFinal.spinConj
#print axioms KSFinal.spinConj_val
#print axioms KSFinal.spinAlt
#print axioms KSFinal.spinAlt_image
#print axioms KSFinal.Frame.coeff_unique
#print axioms KSFinal.Frame.coeff_transport
#print axioms KSFinal.Frame.decode
#print axioms KSFinal.Frame.decode_val
#print axioms KSFinal.Frame.decode_transport
#print axioms KSFinal.Frame.decode_injective
#print axioms KSFinal.Frame.fixed_iff

-- KSFinalEncode
#print axioms KSFinal.evenPart
#print axioms KSFinal.evenPart_val
#print axioms KSFinal.evenPart_fixed
#print axioms KSFinal.evenPart_mul_left
#print axioms KSFinal.spinAlt_preimage
#print axioms KSFinal.Frame.encode
#print axioms KSFinal.Frame.encode_val
#print axioms KSFinal.Frame.encode_decode
#print axioms KSFinal.Frame.encode_transport
#print axioms KSFinal.Frame.split_end

-- KSFinalProjection
#print axioms KSFinal.project_natural
#print axioms KSFinal.observe_conj
#print axioms KSFinal.Frame.piece
#print axioms KSFinal.Frame.piece_val
#print axioms KSFinal.Frame.piece_transport
#print axioms KSFinal.Frame.parityIndex
#print axioms KSFinal.Frame.tail_parity
#print axioms KSFinal.Frame.coeff_observe
#print axioms KSFinal.Frame.piece_observe

-- KSFinalRetraction
#print axioms KSFinal.switchFactor
#print axioms KSFinal.switch_letter
#print axioms KSFinal.switchRight
#print axioms KSFinal.switchRight_val
#print axioms KSFinal.switchRight_transport
#print axioms KSFinal.switchRight_observe
#print axioms KSFinal.Frame.retract
#print axioms KSFinal.Frame.retract_observe
#print axioms KSFinal.Frame.retract_transport
#print axioms KSFinal.split_observe

-- KSFinalTensor
#print axioms KSFinal.onPower
#print axioms KSFinal.onPower_tprod
#print axioms KSFinal.wedgeQuotient
#print axioms KSFinal.wedge_tprod
#print axioms KSFinal.wedge_natural
#print axioms KSFinal.toTensor_natural
#print axioms KSFinal.wedge_factorial
#print axioms KSFinal.altSection
#print axioms KSFinal.wedge_altSection
#print axioms KSFinal.altSection_natural

-- KSFinalComponents
#print axioms KSFinal.exterior_finite
#print axioms KSFinal.Frame.Index
#print axioms KSFinal.Frame.down
#print axioms KSFinal.Frame.up
#print axioms KSFinal.Frame.down_transport
#print axioms KSFinal.Frame.up_transport
#print axioms KSFinal.Frame.up_down
#print axioms KSFinal.Frame.sum_up_down
#print axioms KSFinal.Frame.all_blocks

-- KSFinalPowers
#print axioms KSFinal.resolve_tensor
#print axioms KSFinal.tensor_intertwine
#print axioms KSFinal.tensor_intertwine_back

-- KSFinalTransfer
#print axioms KSFinal.Frame.Tensors
#print axioms KSFinal.Frame.takeBlocks
#print axioms KSFinal.Frame.joinBlocks
#print axioms KSFinal.Frame.actBlocks
#print axioms KSFinal.Frame.take_transport
#print axioms KSFinal.Frame.join_transport
#print axioms KSFinal.Frame.recover
#print axioms KSFinal.Frame.fixed_tensor_iff
#print axioms KSFinal.Frame.transfer

-- KSFinalBands
#print axioms KSFinal.signs_span
#print axioms KSFinal.signs_independent

-- KSFinalFamily
#print axioms KSFinal.Family
#print axioms KSFinal.Family.unit
#print axioms KSFinal.Family.isUnit
#print axioms KSFinal.Family.τ
#print axioms KSFinal.Family.shift
#print axioms KSFinal.Family.τ_mul
#print axioms KSFinal.Family.τ_one
#print axioms KSFinal.Family.τ_involution
#print axioms KSFinal.Family.τ_commute
#print axioms KSFinal.Family.τ_fixed
#print axioms KSFinal.Family.τ_letter

-- KSFinalSigns
#print axioms KSFinal.Family.label
#print axioms KSFinal.Family.label_involutive
#print axioms KSFinal.Family.labelEquiv
#print axioms KSFinal.Family.letters
#print axioms KSFinal.Family.word
#print axioms KSFinal.Family.letters_nil
#print axioms KSFinal.Family.letters_cons
#print axioms KSFinal.Family.letters_sign
#print axioms KSFinal.Family.word_sign

-- KSFinalCentralizer
#print axioms KSFinal.Family.Z
#print axioms KSFinal.Family.mem_Z
#print axioms KSFinal.Family.translate_sign
#print axioms KSFinal.Family.strip
#print axioms KSFinal.Family.synthesize
#print axioms KSFinal.Family.synthesize_val
#print axioms KSFinal.Family.synthesize_single
#print axioms KSFinal.Family.synthesize_surjective
#print axioms KSFinal.Family.synthesize_injective
#print axioms KSFinal.Family.centralExpansion
#print axioms KSFinal.Family.resolve
#print axioms KSFinal.Family.rank_central
#print axioms KSFinal.Family.rank_eight

-- KSFinalTrace
#print axioms KSFinal.Family.trace_invariant
#print axioms KSFinal.Family.trace_odd
#print axioms KSFinal.Family.trace_cross
#print axioms KSFinal.Family.trace_coefficient
#print axioms KSFinal.Family.trace_nonempty
#print axioms KSFinal.Family.central_nondegenerate

-- KSFinalExtract
#print axioms KSFinal.Family.centralTrace
#print axioms KSFinal.Family.centralTrace_bijective
#print axioms KSFinal.Family.dual_tests
#print axioms KSFinal.Family.trace_recovery
#print axioms KSFinal.Family.matrix_recovery

-- KSFinalNorm
#print axioms KSFinal.Family.factor
#print axioms KSFinal.Family.factor_cons
#print axioms KSFinal.Family.letters_swap
#print axioms KSFinal.Family.letters_square
#print axioms KSFinal.Family.factor_ne
#print axioms KSFinal.Family.inverse_word
#print axioms KSFinal.Family.factor_val

-- KSFinalThirtyTwo
#print axioms KSFinal.Family.Mat32
#print axioms KSFinal.Family.thirty_two
