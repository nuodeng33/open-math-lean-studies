import SevenPhysicalPrefixEvent
import SevenSuccessMeasurable
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] actualPrefixShift roundedPrefixRadius descPrefixGood extra descEquiv actualFinPrefixGood

/-- Lift the original measured prefix from its nested readout to the
ordinary 36-coordinate space, by an actual measurable equivalence. -/
def actualFinPrefixJoint (n k:ℕ) : Set ((ℝ×ℝ×ℝ)×(Fin 36→ℝ)) :=
  if extra n k then
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ×ℝ×ℝ)) (descEquiv 36).symm) ⁻¹'
      {p:(ℝ×ℝ×ℝ)×DescPrefix 36 | p.2∈descPrefixGood
       (actualPrefixShift p.1.1 p.1.2.1 p.1.2.2) (roundedPrefixRadius n k) 36}
  else ∅

theorem actualFinPrefixJoint_measurable (n k:ℕ) : MeasurableSet (actualFinPrefixJoint n k) := by
  unfold actualFinPrefixJoint
  split
  · exact (actualPrefixGood_joint_measurable n k 36).preimage
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ×ℝ×ℝ)) (descEquiv 36).symm).measurable
  · exact MeasurableSet.empty

#print axioms actualFinPrefixJoint_measurable

/-- Literal membership is the already verified actual physical event
at the selected parameter tuple; no probability assertion is added. -/
theorem actualFinPrefixJoint_mem (n k:ℕ) (p:(ℝ×ℝ×ℝ)×(Fin 36→ℝ)) :
    p∈actualFinPrefixJoint n k ↔ p.2∈actualFinPrefixGood n k p.1.1 p.1.2.1 p.1.2.2 := by
  unfold actualFinPrefixJoint actualFinPrefixGood
  by_cases h:extra n k=true
  · simp only [h,ite_true,mem_preimage,mem_ofPred_eq]
    rfl
  · have h':extra n k=false:=Bool.eq_false_of_not_eq_true h
    simp only [h',Bool.false_eq_true,ite_false,mem_empty_iff_false]

#print axioms actualFinPrefixJoint_mem
end
end ChapterSixVolume
