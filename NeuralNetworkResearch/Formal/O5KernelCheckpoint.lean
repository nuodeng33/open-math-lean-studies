import MAISSelectionCutoff
import MAISSelectionFace
import MAISSelectionFiniteDescent
import MAISSelectionLaw
import MAISSelectionNonzeroLimit
import MAISSelectionRelativeFlow
import MAISSelectionSlowTime
import MAISSelectionVariance

/-! Run using `lake env lean --trust=0 O5KernelCheckpoint.lean` after `lake build`.
This audits the listed components rather than the full trajectory theorem. -/

#print axioms MAIS.SelectionCutoff.widthOne_empty_keySet
#print axioms MAIS.SelectionFace.clarke_apply_tangent
#print axioms MAIS.SelectionFiniteDescent.endpoint_of_certified_extraction
#print axioms MAIS.SelectionLaw.exists_countable_threshold_exception
#print axioms MAIS.SelectionNonzeroLimit.tendsto_spectralWeight_of_nonzero_critical
#print axioms MAIS.SelectionRadial.clarke_apply_radial
#print axioms MAIS.SelectionRadial.centeredLogits_nonzero_of_critical
#print axioms MAIS.SelectionRelativeFlow.ae_eventually_flat_of_piecewise_linear_flow
#print axioms MAIS.SelectionSlowTime.slowClock_of_integral_radius
#print axioms MAIS.SelectionVariance.lossQuotient_deriv_nonneg
