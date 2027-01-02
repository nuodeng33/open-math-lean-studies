module

public import LogRank.ScoriaBare

/-! The fourth energy with a slope cap controls every unheated input energy needed for critical-scale recovery. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scoria

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica Set Kelvin
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u f : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ X c e : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j} {φ : ℝ → ℝ}

variable {β : I → ℕ} {q : ℝ → FieldOf I} {r : ℝ}

def rated (d : ℕ) (β : I → ℕ) (c : ℝ) (q : ℝ → FieldOf I) (φ : ℝ → ℝ) (t : ℝ) :=
  discount φ t * fourth d β c q t

theorem rated_nn (d : ℕ) (β : I → ℕ) (c : ℝ) (q : ℝ → FieldOf I) (φ : ℝ → ℝ) (t : ℝ) :
    0 ≤ rated d β c q φ t := mul_nonneg (exp_pos _).le (sqMean_nn _)

theorem cancel_discount (hr : discount φ t * r ≤ X) :
    r ≤ exp (2 * φ t) * X := by
  rw [discount,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hr
  exact hr

theorem rated_le (hc : 0 ≤ c) (hf : Within h (q t))
    (he : rated h β c q φ t ≤ X^4) :
    sqMean h (q t) ≤ exp (φ t) * X^2 := by
  have hl : sqMean h (q t) ≤ sqMean h (warm β c t (q t)) :=
    Celsius.tint_gain hf le_rfl (fun _ => one_le_exp (mul_nonneg hc (g_pos _ _).le))
  apply hl.trans
  apply le_of_sq_le_sq _ (by positivity)
  apply (sqMean_square _ _).trans
  rw [mul_pow,← Real.exp_natCast_mul,← pow_mul]
  norm_num
  exact cancel_discount he

theorem critical (hc : 0 ≤ c) (hf : Within h (q (bandTime j)))
    (hφ : φ (bandTime j) ≤ 2 * bandTime j)
    (he : rated h β c q φ (bandTime j) ≤ X^4) :
    sqMean h (q (bandTime j)) ≤ ((16:ℝ)^j * X)^2 := by
  apply (rated_le hc hf he).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← exp_bandTime,← Real.exp_natCast_mul]
  simpa only [Nat.cast_ofNat,Real.exp_le_exp] using exp_le_exp.mpr hφ

end LogRank.Scoria
