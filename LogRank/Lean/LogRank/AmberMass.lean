module

public import LogRank.AmberCharge
public import LogRank.AmberCentral

/-! The weight change from inserting a single label costs at most four. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Amber

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Sobolev
open scoped Classical
variable {Z I : Type} {d : ℕ}

private theorem ratio_le_four (n : ℕ) : (w (n+1))⁻¹ * w n ≤ 4 := by
  rw [← div_eq_inv_mul,div_le_iff₀ (w_pos _),w,w,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  rw [pow_succ (4:ℝ) n,mul_comm (((n:ℝ)+1)^2)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _) (by positivity)

variable [Fintype Z] [Fintype I]
variable {H : Matrix (Key Z d) I ℝ}

theorem marks_mass (H : Matrix (Key Z d) I ℝ) :
    en (up (Z ⊕ I) d *ᵥ marks H) ≤ 16*((d:ℝ)+1)*Angle.mass H := by
  apply le_trans (charge _ (fun i b => 16*(H b i)^2) (fun i b => by positivity) ?_ ?_)
  · rw [Square.mass_cols]
    simp only [en_sum,Matrix.col_apply,← mul_sum]
    exact le_of_eq (by ring)
  · intro a ha
    rw [up_read,marks_miss H ha,mul_zero]
  intro a i hi
  rw [up_read,marks_hit H hi,down_read,Matrix.col_apply,← length_strip a hi,← mul_assoc,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h₀ : 0 ≤ (w ((strip a).val.length+1))⁻¹ * w (strip a).val.length :=
    mul_nonneg (inv_nonneg.mpr (w_pos _).le) (w_pos _).le
  exact (pow_le_pow_left₀ h₀ (ratio_le_four _) 2).trans_eq (by norm_num)

end LogRank.Amber
