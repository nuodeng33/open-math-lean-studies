module

public import LogRank.BrookEmit

/-! Cauchy estimates for several polynomial columns and invariance under enlarged quadrature. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

private theorem scalar_pair {a b z : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 2*t*z ≤ t^2*a+b) : z^2 ≤ a*b := by
  rcases ha.eq_or_lt with he|hp
  · subst a
    by_cases hz : z = 0
    · simp [hz]
    have hu := h ((b+1)/(2*z))
    rw [mul_assoc 2,mul_comm _ z,← mul_assoc,mul_div_cancel₀ _ (by positivity : 2*z ≠ 0),
      mul_zero,zero_add] at hu
    linarith only [hu]
  have hu := h (z/a)
  field_simp at hu
  linarith only [hu]

theorem sum_bracket_bound (d : ℕ) (X Y : J → FieldOf I) :
    |∑ j, bracket d (X j) (Y j)| ≤ √(vsq d X) * √(vsq d Y) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (vsq_nn _),Real.sq_sqrt (vsq_nn _)]
  exact scalar_pair (vsq_nn _) (sum_bias d X Y)

theorem fire_pair_bound {X Y : J → FieldOf I} {c E : ℝ}
    (hc : 0 ≤ c) (hx : vsq d X ≤ c^2*E) :
    |∑ j, bracket d (X j) (Y j)| ≤ c*√E*√(vsq d Y) := by
  refine (sum_bracket_bound d X Y).trans (mul_le_mul_of_nonneg_right ?_
    (Real.sqrt_nonneg _))
  refine (Real.sqrt_le_sqrt hx).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]

theorem fire_bracket_shift {F G : FieldOf I} (hf : Within k F) (hg : Within k G)
    (hd : k ≤ d) (hn : k ≤ n) :
    bracket d F G = bracket n F G := by
  have h := sqMean_shift (hf.add hg) hd hn
  rw [← bracket_self,← bracket_self,bracket_add_left,bracket_add_left,
    bracket_add_right,bracket_add_right,bracket_add_right,bracket_add_right,
    bracket_self,bracket_self,bracket_self,bracket_self,bracket_symm d G F,
    bracket_symm n G F,sqMean_shift hf hd hn,sqMean_shift hg hd hn] at h
  linarith only [h]

end LogRank.Square.Fast.Brook
