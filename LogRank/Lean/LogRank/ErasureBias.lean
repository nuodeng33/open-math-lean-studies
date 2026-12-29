module

public import LogRank.ErasurePressure

/-! A variable advantage requires only a quadratic cost and a logarithm of the inverse advantage. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

open Real

theorem crude_log {x : ℝ} (hx : 0 < x) :
    x/(1+x) ≤ log (1+x) := by
  have hh := log_le_sub_one_of_pos (show (0:ℝ)<(1+x)⁻¹ by positivity)
  rw [log_inv] at hh
  have he : x/(1+x) = 1-(1+x)⁻¹ := by field_simp; ring
  linarith

theorem log_step {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    x^2/6 ≤ log (1+x)*(1/2+x)-log ((1+exp (log (1+x)))/2)-log (1+x^2/6) := by
  rw [exp_log (by positivity)]
  have ht : x^2/3 + x/2 ≤ x/(1+x)*(1/2+x) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]
  have h₁ := ht.trans (mul_le_mul_of_nonneg_right (crude_log hx) (by positivity))
  have h₂ := log_le_sub_one_of_pos (show (0:ℝ)<(1+(1+x))/2 by positivity)
  have h₃ := log_le_sub_one_of_pos (show (0:ℝ)<1+x^2/6 by positivity)
  linarith only [h₁,h₂,h₃]

theorem bias_bound [Fintype Y] {g : X → Y → Bool} (hg : Small g 0 d)
    (l : Fin n ↪ X) (y : (Fin n → Bool) ↪ Y) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2)
    (hs : 2^n*n*(1/2+x) ≤ gain g l y) :
    (n:ℝ)*(x^2/6) ≤ d*log (6/x^2) := by
  have hf := score_bound hg l y hs (show 0<x^2/6 by positivity) (by nlinarith)
    (log_nonneg (show 1 ≤ 1+x by linarith))
  rw [← log_inv,inv_div] at hf
  exact (mul_le_mul_of_nonneg_left (log_step hx hx') (Nat.cast_nonneg _)).trans hf

end LogRank.Erasure
