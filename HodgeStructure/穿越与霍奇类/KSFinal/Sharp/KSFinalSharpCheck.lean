import KSFinalPowerCheck
import KSFinalExact

-- KSFinalTriple
#print axioms KSFinal.Triple.Block
#print axioms KSFinal.Triple.trace
#print axioms KSFinal.Triple.trace_val
#print axioms KSFinal.Triple.trace_cyclic
#print axioms KSFinal.Triple.trace_one
#print axioms KSFinal.Triple.adj
#print axioms KSFinal.Triple.adj_entry
#print axioms KSFinal.Triple.adj_trace
#print axioms KSFinal.Triple.flipLast
#print axioms KSFinal.Triple.flipped_sq
#print axioms KSFinal.Triple.amplify
#print axioms KSFinal.Triple.adj_fixed

-- KSFinalDegree
#print axioms KSFinal.filterPoly
#print axioms KSFinal.run_as_polynomial
#print axioms KSFinal.filter_degree
#print axioms KSFinal.degree_lower
#print axioms KSFinal.signLevel_injective

-- KSFinalWitness
#print axioms KSFinal.Triple.lane
#print axioms KSFinal.Triple.lane_ne
#print axioms KSFinal.Triple.test
#print axioms KSFinal.Triple.test_shift
#print axioms KSFinal.Triple.off_diag
#print axioms KSFinal.Triple.test_visible
#print axioms KSFinal.Triple.masked_sign
#print axioms KSFinal.Triple.masked_zero

-- KSFinalAmplified
#print axioms KSFinal.Triple.read
#print axioms KSFinal.Triple.all_levels
#print axioms KSFinal.Triple.sharp_degree

-- KSFinalCost
#print axioms KSFinal.Family.restrict
#print axioms KSFinal.Family.size_power
#print axioms KSFinal.Family.size_log
#print axioms KSFinal.Family.trace_letter_zero
#print axioms KSFinal.Family.proj_one
#print axioms KSFinal.Family.read_count

-- KSFinalMeasured
#print axioms KSFinal.Forms.axis_count
#print axioms KSFinal.Forms.measured_degree

-- KSFinalTransport
#print axioms KSFinal.Family.transport
#print axioms KSFinal.Family.transport_τ
#print axioms KSFinal.Family.transport_projection
#print axioms KSFinal.Family.transport_response

-- KSFinalFlatten
#print axioms KSFinal.Triple.flatten
#print axioms KSFinal.Triple.enlarged
#print axioms KSFinal.Triple.trace_flatten
#print axioms KSFinal.Triple.formBlock
#print axioms KSFinal.Triple.formBlock_inv
#print axioms KSFinal.Triple.form
#print axioms KSFinal.Triple.form_skew
#print axioms KSFinal.Triple.adj_flatten
#print axioms KSFinal.Triple.enlarged_axes
#print axioms KSFinal.Triple.mask_flatten

-- KSFinalSharp
#print axioms KSFinal.Triple.response_flatten
#print axioms KSFinal.Triple.measured_levels
#print axioms KSFinal.Triple.sharp_packet

-- KSFinalCompanion
#print axioms KSFinal.Family.Companion
#print axioms KSFinal.Family.commute_letters
#print axioms KSFinal.Family.axis_move
#print axioms KSFinal.Family.common_word
#print axioms KSFinal.Family.mask_visible

-- KSFinalResidual
#print axioms KSFinal.Family.oddLane
#print axioms KSFinal.Family.signed_tail
#print axioms KSFinal.Family.point_zero
#print axioms KSFinal.Family.residual

-- KSFinalCostLaw
#print axioms KSFinal.Family.spectrum_full
#print axioms KSFinal.Family.degree_barrier

-- KSFinalRight
#print axioms KSFinal.rightMatrix
#print axioms KSFinal.right_multiply
#print axioms KSFinal.right_one
#print axioms KSFinal.right_neg
#print axioms KSFinal.right_anti
#print axioms KSFinal.right_unit
#print axioms KSFinal.right_commute
#print axioms KSFinal.right_anticommute
#print axioms KSFinal.right_adjoint_pair
#print axioms KSFinal.right_transpose

-- KSFinalBivector
#print axioms KSFinal.Frame.biv
#print axioms KSFinal.Frame.biv_val
#print axioms KSFinal.Frame.biv_unit
#print axioms KSFinal.Frame.biv_reverse
#print axioms KSFinal.Frame.biv_commute
#print axioms KSFinal.Frame.biv_anti_left
#print axioms KSFinal.Frame.biv_anti_right
#print axioms KSFinal.Frame.two_commute
#print axioms KSFinal.Frame.share_first
#print axioms KSFinal.Frame.share_last
#print axioms KSFinal.Frame.share_middle

-- KSFinalSupply
#print axioms KSFinal.Frame.right_dual
#print axioms KSFinal.Frame.right_companion

-- KSFinalFourSigns
#print axioms KSFinal.Frame.four_signs

-- KSFinalExact
#print axioms KSFinal.Frame.exact_regular
