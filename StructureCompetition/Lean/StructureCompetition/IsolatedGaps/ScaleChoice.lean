module

public import StructureCompetition.IsolatedGaps.Moving

/-! The two test scales for signed variable slopes. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def amplitude (u v w α s : ℝ) := |u-α*s*v| + s^2*|w|

variable {u v w α s R : ℝ}

lemma failed_scale (ha : Signed α) (hs : 0 < s)
    (h₁ : amplitude u v w α s ≤ 3*s^53)
    (h₂ : amplitude u v w α (2*s) ≤ 3*(2*s)^53) :
    |u| < (4*s)^53 ∧ |v| ≤ (24/2^53)*(4*s)^52 ∧ |w| < (4*s)^51 := by
  unfold amplitude at h₁ h₂
  have hu : |u-α*s*v| ≤ 3*s^53 :=
    (le_add_of_nonneg_right (by positivity)).trans h₁
  have ht : |u-α*(2*s)*v| ≤ 3*(2*s)^53 :=
    (le_add_of_nonneg_right (by positivity)).trans h₂
  have hv : s*|v| ≤ 3*s^53+3*(2*s)^53 := by
    have he : α*s*v = (u-α*s*v)-(u-α*(2*s)*v) := by ring
    have h := (abs_sub (u-α*s*v) (u-α*(2*s)*v)).trans (add_le_add hu ht)
    rwa [← he,abs_mul,abs_mul,ha.abs,one_mul,abs_of_pos hs] at h
  have hq : 0 < s^53 := by positivity
  have hw : s^2 * |w| ≤ 3*s^53 := (le_add_of_nonneg_left (abs_nonneg _)).trans h₁
  refine ⟨?_,?_,?_⟩
  · have h := abs_add_le (u-α*s*v) (α*s*v)
    rw [sub_add_cancel,abs_mul,abs_mul,ha.abs,one_mul,abs_of_pos hs] at h
    rw [mul_pow] at hv ⊢
    linarith only [hq,h,hu,hv]
  · apply le_of_mul_le_mul_left _ hs
    rw [mul_pow] at hv ⊢
    linarith only [hq,hv]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
  rw [mul_pow]
  linarith only [hq,hw]

theorem good_scale (ha : Signed α) (hr : 0 < R)
    (h : R^53 ≤ |u| ∨ R^52 ≤ |v| ∨ R^51 ≤ |w|) :
    ∃ s : ℝ, (s = R/4 ∨ s = R/2) ∧ 3*s^53 < amplitude u v w α s := by
  by_contra! hh
  have h₁ := hh (R/4) (Or.inl rfl)
  have h₂ := hh (R/2) (Or.inr rfl)
  rw [show R/2 = 2*(R/4) by ring] at h₂
  obtain ⟨hu,hv,hw⟩ := failed_scale ha (by positivity) h₁ h₂
  rw [show 4*(R/4) = R by ring] at hu hv hw
  have ht : |v| < R^52 := hv.trans_lt (mul_lt_of_lt_one_left (by positivity) (by norm_num))
  rcases h with h|h|h
  · exact hu.not_ge h
  · exact ht.not_ge h
  exact hw.not_ge h

end

end StructureCompetition.IsolatedGaps
