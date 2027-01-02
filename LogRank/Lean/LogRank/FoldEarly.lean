module

public import LogRank.FoldEarlyGram

/-! The early Brook letters have a common preimage with no ambient dimension in its cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical

open Sobolev
variable {Z : Type} [Fintype Z] {h N : ℕ} {v : Key Z h → ℝ} {t : ℝ}

theorem early_preimage (v : Key Z h → ℝ) (ht : t ≤ bandTime (N+1)) :
    ∃ C : Op Z h, (Q v)ᵀ * kernel v * C = earlyDial v N t ∧
      Cost C ((2 * exp t)^2) ∧ Angle.mass C ≤ ((2 * exp t)^2)^2 * Angle.mass (kernel v) := by
  let f := fun i => if band v N i ≤ N then Brook.W (bandTime (N+1)) (band v N i) t else 0
  have hf (i) : 0 ≤ f i := by
    unfold f
    split
    · exact (W_pos _ _ _).le
    exact le_rfl
  have hu (i) : f i ≤ 1 := by
    unfold f
    split
    · exact W_le_one _ ht
    exact zero_le_one
  have hh (i) : f i ≤ (2 * exp t)^2 * (Arc.Sharp.axis (kernel v)).d i := by
    unfold f
    split
    next hi =>
      have he := (band_le v hi i).mp le_rfl
      apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg (2 * exp t)))
      rw [reg,amp_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_pow]
      exact (W_upper t (band_le_exp (Nat.le_succ_of_le hi))).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    exact mul_nonneg (sq_nonneg _) ((Arc.Sharp.axis (kernel v)).nn _)
  obtain ⟨C,he,hc,hm⟩ :=
    lift_gram (kernel_rows v) (Arc.Sharp.axis (kernel v)).nn hf hu hh
  exact ⟨C,he,hc,hm.trans (mul_le_mul_of_nonneg_left
    (adv_mass_left (Q_short v).trans _) (sq_nonneg _))⟩

theorem early_factor (hv : central v) (hn : en v ≤ 1) (ht : t ≤ bandTime (N+1)) :
    ∃ B : Op Z h, hankel v * B = letter (Q v) * earlyDial v N t ∧
      Cost B ((4^h * (2 * exp t))^2) ∧
      Angle.mass B ≤ ((4^h * 16^h * (2 * exp t)^2)^2) * ((h:ℝ)+1) := by
  obtain ⟨C,he,hc,hm⟩ := early_preimage v ht
  refine ⟨up Z h * C,?_,?_,?_⟩
  · rw [letter_eq,← he,Matrix.mul_assoc,← Matrix.mul_assoc (Q v),
      ← Matrix.mul_assoc (Q v),Q_left,Matrix.one_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (center Z h),center_kernel hv]
    exact physical (v := v) (C := C) rfl
  · rw [mul_pow]
    exact up_cost.comp hc (by positivity)
  have hk : Angle.mass (kernel v) ≤ ((16:ℝ)^h)^2 * ((h:ℝ)+1) :=
    (kernel_mass v).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) hn) (sq_nonneg _))
  refine (up_cost.frobenius C).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left hk (sq_nonneg _))) (sq_nonneg _)).trans_eq
      (by ring)

end LogRank.Fold
