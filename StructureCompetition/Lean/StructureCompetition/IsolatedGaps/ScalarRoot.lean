module

public import StructureCompetition.IsolatedGaps.ScaleChoice

/-! Choosing both signs before the scalar intermediate value argument. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set
open scoped Polynomial
noncomputable section

variable {u v w α μ ν r s : ℝ}

lemma signed_value (u : ℝ) : ∃ ν, Signed ν ∧ ν*u = |u| := by
  rcases le_total 0 u with h|h
  · exact ⟨1,.inl rfl,by rw [one_mul,abs_of_nonneg h]⟩
  exact ⟨-1,.inr rfl,by rw [neg_one_mul,abs_of_nonpos h]⟩

theorem choose_signs (u v w α s : ℝ) :
    ∃ μ ν, Signed μ ∧ Signed ν ∧ ν * nominal u v w α μ s = amplitude u v w α s := by
  obtain ⟨ν,hν,he⟩ := signed_value (u-α*s*v)
  obtain ⟨γ,hγ,hg⟩ := signed_value w
  refine ⟨-ν*γ,ν,?_,hν,?_⟩
  · rcases hν with rfl|rfl <;> rcases hγ with rfl|rfl <;> norm_num [Signed]
  rw [nominal,amplitude,← he,← hg]
  linear_combination γ*s^2*w*hν.square

lemma large_sign (ha : Signed α) (hm : Signed μ) (hv : Signed ν) (hr : Magnitude r)
    (hs : 1 ≤ s) (ht : |u|+|v|+|w| < s) :
    ν * defect u v w α μ (ν*r) s < 0 := by
  have hpos : 0 < s := by linarith
  have h₁ : ν * nominal u v w α μ s ≤ |u| + s*|v| + s^2*|w| := by
    apply (le_abs_self _).trans
    rw [abs_mul,hv.abs,one_mul,nominal]
    have he := (abs_sub (u-α*s*v) (μ*s^2*w)).trans
      (add_le_add_left (abs_sub u (α*s*v)) _)
    simpa only [abs_mul,ha.abs,hm.abs,abs_of_pos hpos,abs_pow,one_mul] using he
  have h₂ : |u| + s*|v| + s^2*|w| ≤ s^2*(|u|+|v|+|w|) := by
    rw [mul_add,mul_add]
    have he : s ≤ s^2 := by nlinarith
    exact add_le_add (add_le_add (le_mul_of_one_le_left (abs_nonneg _) (hs.trans he))
      (mul_le_mul_of_nonneg_right he (abs_nonneg _))) le_rfl
  have h₃ : s^2*(|u|+|v|+|w|) < s^53 := by
    apply (mul_lt_mul_of_pos_left ht (sq_pos_of_pos hpos)).trans_le
    rw [← pow_succ]
    exact pow_le_pow_right₀ hs (by decide)
  have h₄ := (h₁.trans h₂).trans_lt h₃
  have he : ν * defect u v w α μ (ν*r) s = ν * nominal u v w α μ s - r*s^53 := by
    rw [defect]
    linear_combination -r*s^53*hv.square
  rw [he,sub_neg]
  exact h₄.trans_le (le_mul_of_one_le_left (by positivity) hr.lower)

theorem find_root (ha : Signed α) (hm : Signed μ) (hv : Signed ν)
    (hs : 0 < s) (hu : 3*s^53 < ν * nominal u v w α μ s) (hr : Magnitude r) :
    ∃ t ≥ s, defect u v w α μ (ν*r) t = 0 := by
  let b := s + (|u|+|v|+|w|) + 1
  have h₁ : s ≤ b := by dsimp [b];linarith [abs_nonneg u,abs_nonneg v,abs_nonneg w]
  have h₂ : 1 ≤ b := by dsimp [b];linarith [abs_nonneg u,abs_nonneg v,abs_nonneg w]
  have h₃ : |u|+|v|+|w| < b := by dsimp [b];linarith
  have he : 0 < ν * defect u v w α μ (ν*r) s := by
    have ht := mul_le_mul_of_nonneg_right hr.upper (show 0 ≤ s^53 by positivity)
    rw [defect]
    have hu' := ht.trans_lt hu
    linear_combination hu' + r*s^53*hv.square
  let f (x : ℝ) := ν * defect u v w α μ (ν*r) x
  have hc : Continuous f := by unfold f defect nominal;fun_prop
  obtain ⟨t,hb,ht⟩ := intermediate_value_Icc' h₁ hc.continuousOn
    (show (0:ℝ) ∈ Icc (f b) (f s) from ⟨(large_sign ha hm hv hr h₂ h₃).le,he.le⟩)
  exact ⟨t,hb.1,(mul_eq_zero.mp ht).resolve_left hv.ne_zero⟩

end

end StructureCompetition.IsolatedGaps
