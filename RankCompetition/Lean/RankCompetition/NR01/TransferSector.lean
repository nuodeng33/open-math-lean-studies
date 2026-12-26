module

public import RankCompetition.NR01.TransferMidAngles

/-! Rigidity of the two height inequalities on one angular sector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real

namespace RankCompetition.NR01.Transfer.Feedback
open RankCompetition.NR01.Odd Odd.Gon

variable {n : ℕ} {t h ρ : ℝ}

lemma saturate {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : x ≤ z) (h₂ : y ≤ w) (h : z*w ≤ x*y) : x = z ∧ y = w := by
  constructor
  · by_contra e
    have hlt := mul_lt_mul_of_pos_right (lt_of_le_of_ne h₁ e) hy
    exact h.not_gt (hlt.trans_le (mul_le_mul_of_nonneg_left h₂ (hx.le.trans h₁)))
  by_contra e
  have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne h₂ e) hx
  exact h.not_gt (hlt.trans_le (mul_le_mul_of_nonneg_right h₁ (hy.le.trans h₂)))

lemma sector (hn : 3 ≤ n) (hp : 0 < ρ) (he : h^2 + ρ^2 = 1)
    (ht : 0 ≤ t) (ht' : t ≤ theta n)
    (hv : ρ*cos t ≤ 1+h)
    (hs : ρ*cos (theta n-t) ≤ cos (theta n)*(1-h)) :
    (t = 0 ∧ h = 0 ∧ ρ = 1) ∨
    (t = theta n ∧ h = (cos (theta n)^2-1)/(cos (theta n)^2+1) ∧
      ρ = 2*cos (theta n)/(cos (theta n)^2+1)) := by
  have hl := theta_lt hn
  have hc (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ theta n) : 0 < cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have hsin (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ theta n) : 0 ≤ sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [pi_pos])
  have hu : (1+h) * (cos (theta n)*(1-h)) ≤ (ρ*cos t) * (ρ*cos (theta n-t)) := by
    have hcos : cos (theta n) =
        cos t * cos (theta n-t) - sin t * sin (theta n-t) := by
      rw [← cos_add,add_sub_cancel]
    have hv₀ := mul_nonneg (sq_nonneg ρ)
      (mul_nonneg (hsin t ht ht') (hsin _ (sub_nonneg.mpr ht') (by linarith)))
    linear_combination hv₀ - cos (theta n) * he + ρ^2 * hcos
  obtain ⟨h₁,h₂⟩ := saturate (mul_pos hp (hc t ht ht'))
    (mul_pos hp (hc _ (sub_nonneg.mpr ht') (by linarith))) hv hs hu
  have ht₀ : t = 0 ∨ t = theta n := by
    by_contra! hbad
    have hp₀ := Real.sin_pos_of_pos_of_lt_pi (ht.lt_of_ne (Ne.symm hbad.1))
      (by linarith [pi_pos])
    have hp₁ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (ht'.lt_of_ne hbad.2))
      (by linarith [pi_pos])
    have hcos : cos (theta n) =
        cos t * cos (theta n-t) - sin t * sin (theta n-t) := by
      rw [← cos_add,add_sub_cancel]
    have heq : ρ^2 * (sin t * sin (theta n-t)) = 0 := by
      linear_combination (ρ*cos (theta n-t))*h₁ + (1+h)*h₂ -
        cos (theta n)*he + ρ^2*hcos
    exact (mul_pos (sq_pos_of_pos hp) (mul_pos hp₀ hp₁)).ne' heq
  rcases ht₀ with rfl|rfl
  · left
    rw [cos_zero,mul_one] at h₁
    rw [sub_zero,mul_comm ρ] at h₂
    have hh := mul_left_cancel₀ (Gon.cos_pos hn).ne' h₂
    exact ⟨rfl,by linarith,by linarith⟩
  right
  rw [sub_self,cos_zero,mul_one] at h₂
  refine ⟨rfl,(eq_div_iff (by positivity)).mpr ?_,(eq_div_iff (by positivity)).mpr ?_⟩
  · linear_combination -h₁ + cos (theta n)*h₂
  linear_combination cos (theta n)*h₁ + h₂

end RankCompetition.NR01.Transfer.Feedback
