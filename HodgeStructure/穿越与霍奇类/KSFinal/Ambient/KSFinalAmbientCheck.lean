import KSFinalSharpCheck
import KSFinalRationalSwitch

-- KSFinalAdjTrace
#print axioms KSFinal.Forms.matrix_trace
#print axioms KSFinal.Forms.skew_trace

-- KSFinalReverse
#print axioms KSFinal.Family.revSign
#print axioms KSFinal.Family.revSign_sq
#print axioms KSFinal.Family.word_rev
#print axioms KSFinal.Family.reverse_word
#print axioms KSFinal.Family.reverse_commutes
#print axioms KSFinal.Family.centerAdj
#print axioms KSFinal.Family.center_adj_word

-- KSFinalCenterTrace
#print axioms KSFinal.Family.putWord
#print axioms KSFinal.Family.takeWord
#print axioms KSFinal.Family.word_retract
#print axioms KSFinal.Family.put_resolve
#print axioms KSFinal.Family.adj_word_retract
#print axioms KSFinal.Family.full_trace

-- KSFinalMultiplicity
#print axioms KSFinal.Family.sum_reverse_eight
#print axioms KSFinal.Family.center_rank
#print axioms KSFinal.Family.center_trace
#print axioms KSFinal.Family.center_fixed_rank
#print axioms KSFinal.Family.scalar_fixed
#print axioms KSFinal.Family.skew_center

-- KSFinalAxisSigns
#print axioms KSFinal.Family.signs
#print axioms KSFinal.Family.move_letters
#print axioms KSFinal.Family.move_full
#print axioms KSFinal.Family.axis_sign
#print axioms KSFinal.Family.proj_residual

-- KSFinalAxisFixed
#print axioms KSFinal.Family.axis_scalar
#print axioms KSFinal.Family.missing_one
#print axioms KSFinal.Family.nine_odd

-- KSFinalCommonCenter
#print axioms KSFinal.Family.common_scalar
#print axioms KSFinal.Family.common_skew

-- KSFinalWitness32
#print axioms KSFinal.Family.signed_word
#print axioms KSFinal.Family.selfadjoint_signs

-- KSFinalAllowed
#print axioms KSFinal.allowed
#print axioms KSFinal.allowed_iff
#print axioms KSFinal.allowed_eight
#print axioms KSFinal.allowed_nine
#print axioms KSFinal.count_eight
#print axioms KSFinal.count_nine
#print axioms KSFinal.residuals
#print axioms KSFinal.residual_mem
#print axioms KSFinal.allowed_injective
#print axioms KSFinal.separates_residuals
#print axioms KSFinal.Family.signs_mask
#print axioms KSFinal.Family.residual_eigen

-- KSFinalFilter32
#print axioms KSFinal.Family.filter_sign_fixed
#print axioms KSFinal.Family.filter_thirty_two

-- KSFinalDegree32
#print axioms KSFinal.Family.all_allowed
#print axioms KSFinal.Family.degree_thirty_two

-- KSFinalPacket32
#print axioms KSFinal.Forms.exactCost
#print axioms KSFinal.Forms.cost_thirty_two
#print axioms KSFinal.Forms.cost_eight
#print axioms KSFinal.Forms.cost_nine

-- KSFinalAmbient
#print axioms KSFinal.Forms.eraseAxis
#print axioms KSFinal.Forms.marked
#print axioms KSFinal.Forms.axisLine
#print axioms KSFinal.Forms.axisLine_apply
#print axioms KSFinal.Forms.packet_restore
#print axioms KSFinal.Forms.line_restore
#print axioms KSFinal.Forms.ambient_gain

-- KSFinalWeighted
#print axioms KSFinal.Forms.weighted
#print axioms KSFinal.Forms.readWeight
#print axioms KSFinal.Forms.solves
#print axioms KSFinal.Forms.measure_linear
#print axioms KSFinal.Forms.marked_contract
#print axioms KSFinal.Forms.marked_val
#print axioms KSFinal.Forms.weighted_formula

-- KSFinalModes
#print axioms KSFinal.Forms.line_value
#print axioms KSFinal.Forms.full_value
#print axioms KSFinal.Forms.target_value
#print axioms KSFinal.Forms.full_signal

-- KSFinalModeList
#print axioms KSFinal.Forms.present
#print axioms KSFinal.Forms.weightEigenvalue
#print axioms KSFinal.Forms.demand
#print axioms KSFinal.Forms.choose_mode
#print axioms KSFinal.Forms.response_value
#print axioms KSFinal.Forms.projection_value

-- KSFinalCriterion
#print axioms KSFinal.Forms.mode_criterion

-- KSFinalRoots
#print axioms KSFinal.Forms.evenRoots
#print axioms KSFinal.Forms.rootsFor
#print axioms KSFinal.Forms.interpolation

-- KSFinalInterpolation
#print axioms KSFinal.Forms.eval_filter
#print axioms KSFinal.Forms.interpolation_upper
#print axioms KSFinal.Forms.interpolation_lower
#print axioms KSFinal.Forms.collisions

-- KSFinalUniqueWeight
#print axioms KSFinal.Forms.even_card
#print axioms KSFinal.Forms.roots_at_negative
#print axioms KSFinal.Forms.shifted
#print axioms KSFinal.Forms.base_subset
#print axioms KSFinal.Forms.few_roots

-- KSFinalSwitch
#print axioms KSFinal.Forms.weight_law
#print axioms KSFinal.Forms.degree_four_iff
#print axioms KSFinal.Forms.unique_switch

-- KSFinalTable
#print axioms KSFinal.Forms.offsets
#print axioms KSFinal.Forms.exceptional
#print axioms KSFinal.Forms.bill
#print axioms KSFinal.Forms.all_intersections
#print axioms KSFinal.Forms.exceptional_count
#print axioms KSFinal.Forms.rowValue
#print axioms KSFinal.Forms.row_list
#print axioms KSFinal.Forms.generic_injective
#print axioms KSFinal.Forms.generic_count
#print axioms KSFinal.Forms.special_count

-- KSFinalDiagram
#print axioms KSFinal.Forms.reversing
#print axioms KSFinal.Forms.signed_formula
#print axioms KSFinal.Forms.phase_diagram

-- KSFinalApplied
#print axioms KSFinal.Actual.χ
#print axioms KSFinal.Actual.skew
#print axioms KSFinal.Actual.axes
#print axioms KSFinal.Actual.weight
#print axioms KSFinal.Actual.axis_fixed
#print axioms KSFinal.Actual.weight_ne
#print axioms KSFinal.Actual.orthogonal
#print axioms KSFinal.Actual.axis_square
#print axioms KSFinal.Actual.anti
#print axioms KSFinal.Actual.system
#print axioms KSFinal.Actual.good_of_projected
#print axioms KSFinal.Actual.compatible

-- KSFinalReadout
#print axioms KSFinal.Actual.covariant
#print axioms KSFinal.Actual.marked_eq
#print axioms KSFinal.Actual.mix
#print axioms KSFinal.Actual.rotation
#print axioms KSFinal.Actual.axis_sum
#print axioms KSFinal.Actual.packet_measured

-- KSFinalEightTarget
#print axioms KSFinal.Actual.wanted
#print axioms KSFinal.Actual.line_val
#print axioms KSFinal.Actual.plane_val
#print axioms KSFinal.Actual.target
#print axioms KSFinal.Actual.source
#print axioms KSFinal.Actual.source_eq

-- KSFinalRationalSwitch
#print axioms KSFinal.Actual.extracts
#print axioms KSFinal.Actual.agrees
#print axioms KSFinal.Actual.actual_law
#print axioms KSFinal.Actual.rational_switch
#print axioms KSFinal.Actual.recover_omit
