module

public import Mathlib.Tactic

/-! PAIR-CHARTS. An exact shear controls the mixed term without any derivative estimate on an inverse. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set Polynomial
noncomputable section

variable {A B C₀ D E₀ δ : ℝ}

lemma solve_linear (hd : 0 < δ) (hc : |C₀| ≤ δ^2) (hb : δ ≤ |B|) :
    |-C₀/B| ≤ δ ∧ C₀+B*(-C₀/B) = 0 := by
  have hn := hd.trans_le hb
  have he := abs_pos.mp hn
  constructor
  · rw [abs_div,abs_neg,div_le_iff₀ hn]
    exact hc.trans (by rw [sq];exact mul_le_mul_of_nonneg_left hb hd.le)
  rw [mul_div_cancel₀ _ he,add_neg_cancel]

lemma choose_sign (D : ℝ) (hd : 0 < δ) (he : 1/2 ≤ |E₀|) :
    ∃ s : ℝ, |s| = δ ∧ δ/2 ≤ |D+E₀*s| := by
  have hb : δ ≤ 2*|E₀*δ| := by
    rw [abs_mul,abs_of_pos hd]
    nlinarith only [mul_le_mul_of_nonneg_right he hd.le]
  have hh : 2*|E₀*δ| ≤ |D+E₀*δ| + |D+E₀*(-δ)| := by
    have hh' := abs_sub (D+E₀*δ) (D+E₀*(-δ))
    rw [show D+E₀*δ-(D+E₀*(-δ)) = 2*(E₀*δ) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at hh'
    exact hh'
  by_cases h : δ/2 ≤ |D+E₀*δ|
  · exact ⟨δ,abs_of_pos hd,h⟩
  exact ⟨-δ,by rw [abs_neg,abs_of_pos hd],by linarith⟩

theorem bilinear_zero (hd : 0 < δ) (hc : |C₀| ≤ δ^2) (he : 1/2 ≤ |E₀|) (B D : ℝ) :
    ∃ s u : ℝ, |s| ≤ δ ∧ |u| ≤ 4*δ ∧ C₀+B*s+D*u+E₀*s*u = 0 := by
  by_cases hb : δ ≤ |B|
  · obtain ⟨h₁,h₂⟩ := solve_linear hd hc hb
    exact ⟨_,0,h₁,by rw [abs_zero];linarith,by rw [h₂,mul_zero,mul_zero,add_zero,add_zero]⟩
  obtain ⟨s,hs,hh⟩ := choose_sign D hd he
  have hp : 0 < |D+E₀*s| := by linarith
  have h : |C₀+B*s| ≤ 2*δ^2 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,hs]
    nlinarith only [hc,mul_le_mul_of_nonneg_right (le_of_not_ge hb) hd.le]
  refine ⟨s,-(C₀+B*s)/(D+E₀*s),hs.le,?_,?_⟩
  · rw [abs_div,abs_neg,div_le_iff₀ hp]
    nlinarith only [h,mul_le_mul_of_nonneg_left hh hd.le]
  rw [add_assoc,←add_mul,mul_div_cancel₀ _ (abs_pos.mp hp),add_neg_cancel]

theorem shear_zero (hd : 0 < δ) (hc : |C₀| ≤ δ^2) (he : 1/2 ≤ |E₀|) (A B D : ℝ) :
    ∃ s t : ℝ, |s| ≤ δ ∧ |t| ≤ (4+2*|A|)*δ ∧
      C₀+B*s+A*s^2+D*t+E₀*s*t = 0 := by
  obtain ⟨s,u,hs,hu,h⟩ := bilinear_zero hd hc he (B-D*(A/E₀)) D
  have hp : 0 < |E₀| := by linarith
  have hk : |A/E₀| ≤ 2*|A| := by
    rw [abs_div,div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left he (abs_nonneg A)]
  refine ⟨s,u-(A/E₀)*s,hs,?_,?_⟩
  · refine (abs_sub ..).trans ?_
    rw [abs_mul]
    nlinarith only [hu,mul_le_mul hk hs (abs_nonneg _) (by positivity)]
  have he' : E₀*(A/E₀) = A := mul_div_cancel₀ _ (abs_pos.mp hp)
  linear_combination h - s^2*he'

end
end MultiplicationBudget.PairBBound
