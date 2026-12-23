module

public import StructureCompetition.IsolatedGaps.ActiveRows

/-! A cubic upper bound on a real line against a quadratic lower bound forces bounded dilation. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

lemma cubic_bound {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : x^3 ≤ a*x^2 + b) : x ≤ a+b+1 := by
  by_cases hl : x ≤ 1
  · linarith
  have hq : 1 ≤ x^2 := by nlinarith
  have hu : b ≤ b*x^2 := le_mul_of_one_le_right hb hq
  have hp : 0 < x^2 := by linarith
  apply le_of_mul_le_mul_right _ hp
  linarith only [hp,h,hu]

lemma line_root_bound (z₀ z₁ b₀ b₁ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      2*root3 (b₀+t*b₁)^2 < z₀+t*z₁ → z₀+t*z₁ < 4*root3 (b₀+t*b₁)^2 →
      |root3 (b₀+t*b₁)| ≤ K := by
  by_cases h : z₁ = 0
  · refine ⟨Real.sqrt (|z₀|+1),by positivity,?_⟩
    intro t h₁ _
    rw [h,mul_zero,add_zero] at h₁
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [le_abs_self z₀])
  let a := b₁/z₁
  let b := b₀-a*z₀
  refine ⟨4*|a|+|b|+1,by positivity,?_⟩
  intro t h₁ h₂
  have he : b₀+t*b₁ = a*(z₀+t*z₁)+b := by
    dsimp only [b,a]
    field_simp
    ring
  have hz : 0 < z₀+t*z₁ := lt_of_le_of_lt (by positivity) h₁
  apply cubic_bound (by positivity) (abs_nonneg _) (abs_nonneg _)
  rw [← abs_pow,cube_root3,sq_abs]
  have hu := abs_add_le (a*(z₀+t*z₁)) b
  rw [← he,abs_mul,abs_of_pos hz] at hu
  exact hu.trans (add_le_add_left (by
    rw [mul_comm 4 |a|,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂.le (abs_nonneg a)) _)

lemma parameter_bound {u v t K : ℝ} (hv : v ≠ 0) (h : |u+t*v| ≤ K) :
    |t| ≤ (K+|u|)/|v| := by
  rw [le_div_iff₀ (abs_pos.mpr hv),← abs_mul]
  have hh := abs_sub (u+t*v) u
  rw [add_sub_cancel_left] at hh
  exact hh.trans (add_le_add_left h _)

end

end StructureCompetition.IsolatedGaps
