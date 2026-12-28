module

public import LogRank.ParityQuery
public import LogRank.ParityRankGrowth
public import LogRank.ParityCritical

/-! Three queries per internal node match the exponent forced by the sign moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open Real LogRankConjecture

theorem upper_protocol (hn : 0 < n) :
    detCommComplexity (table n) + 1 ≤ 37*n*3^n := by
  have h := (tree_protocol n (letters n)).cost_le.trans
    (Nat.mul_le_mul_right (3^n) (letters_height hn))
  have h₁ : 37*n*3^n = 36*n*3^n + n*3^n := by ring
  have h₂ : 0 < n*3^n := by positivity
  unfold table
  omega

theorem critical_upper (hn : 0 < n) :
    ((detCommComplexity (table n) : ℝ)+1) * (height (H (table n)):ℝ)^(exponent-1)
      ≤ 333 * (H (table n):ℝ)^exponent := by
  have he := sub_nonneg.mpr exp_bounds.1
  have h₁ : ((detCommComplexity (table n) : ℝ)+1) ≤ 37*n*3^n := by
    exact_mod_cast upper_protocol hn
  have h₂ : (height (H (table n)):ℝ)^(exponent-1) ≤ 9*(n:ℝ)^(exponent-1) := by
    apply (Real.rpow_le_rpow (by positivity) (by exact_mod_cast higher_log hn :
      (height (H (table n)):ℝ) ≤ 9*n) he).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 9) (by linarith only [exp_bounds.2] : exponent - 1 ≤ 1)
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans
  have hl : (n:ℝ)*2^n ≤ H (table n) := by exact_mod_cast lower_rate n
  have h₃ := Real.rpow_le_rpow (by positivity) hl (zero_le_one.trans exp_bounds.1)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 333))
  rw [Real.mul_rpow (by positivity) (by positivity),critical_eq,
    Real.rpow_sub_one (by positivity : (n:ℝ) ≠ 0)]
  exact le_of_eq (by field_simp; ring)

theorem matched_scales (hn : 0 < n) :
    let f := table n
    let L := (height (H f):ℝ)^(exponent-1)
    (H f:ℝ)^exponent ≤ 800*L*debit f (side n) ∧
    debit f (side n) ≤ (detCommComplexity f:ℝ)+1 ∧
    ((detCommComplexity f:ℝ)+1)*L ≤ 333*(H f:ℝ)^exponent ∧
    (H f:ℝ)^exponent ≤ 800*L*(detCommComplexity f:ℝ) := by
  let _ : Nonempty (Fin (letters n)) := ⟨⟨0,letters_pos n⟩⟩
  exact ⟨critical_debit hn,debit_le _ (side_even n) (side_pos n),
    critical_upper hn,critical_depth hn⟩

end LogRank.ParityGrid
