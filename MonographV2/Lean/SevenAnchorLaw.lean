import SevenRounding
open Set MeasureTheory
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def signLaw : Measure ℝ := (1/2:ℝ≥0∞) • (Measure.dirac 1+Measure.dirac (-1))

/-- Fair sign measure exactly matches the anchor probability in the paper. -/
theorem signLaw_test (d r : ℝ) :
    signLaw (test d r) =
      (1/2:ℝ≥0∞) * ((if (1:ℝ)∈test d r then 1 else 0) +
      (if (-1:ℝ)∈test d r then 1 else 0)) := by
  classical
  unfold signLaw
  rw [smul_apply,add_apply,smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_test _ _),Measure.dirac_apply' _ (measurableSet_test _ _)]
  by_cases h1 : (1:ℝ)∈test d r <;> by_cases h2 : (-1:ℝ)∈test d r <;> simp [h1,h2]

theorem anchorLower_bound {r s d : ℝ} (hd : |d|≤s) :
    ENNReal.ofReal (anchorLower r s) ≤ signLaw (test d r) := by
  classical
  have hhalf : ENNReal.ofReal (1/2:ℝ) = (2:ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [div_eq_mul_inv]
  have htwo : (2:ℝ≥0∞)⁻¹*2=1 := ENNReal.inv_mul_cancel (by norm_num) (by simp)
  unfold anchorLower
  by_cases h : 1+s≤r
  · rw [ite_eq_left h,signLaw_test]
    obtain ⟨h1,h2⟩ := both_signs_succeed h hd
    simp [h1,h2,show (1+1:ℝ≥0∞)=2 from by norm_num,htwo]
  · rw [ite_eq_right h]
    by_cases h' : 1≤r ∧ s≤1+r
    · rw [ite_eq_left h',hhalf,signLaw_test]
      rcases one_sign_succeeds h'.1 h'.2 hd with h1|h2
      · by_cases h2 : (-1:ℝ)∈test d r
        · simp [h1,h2,show (1+1:ℝ≥0∞)=2 from by norm_num,htwo]
        · simp [h1,h2]
      · by_cases h1 : (1:ℝ)∈test d r
        · simp [h1,h2,show (1+1:ℝ≥0∞)=2 from by norm_num,htwo]
        · simp [h1,h2]
    · simp [h']

#print axioms anchorLower_bound
end
end ChapterSixVolume
