module

public import LogRank.JetKey

/-! Diagonal scaling by inverse powers of the actual word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
open scoped Classical
variable {Z I : Type} {d : ℕ} {c : ℝ}

def damp (Z : Type) (d : ℕ) (c : ℝ) : Matrix (Key Z d) (Key Z d) ℝ :=
  diagonal fun a => (c^a.val.length)⁻¹

theorem damp_symm (Z : Type) (d : ℕ) (c : ℝ) : (damp Z d c)ᵀ = damp Z d c :=
  diagonal_transpose _

variable [Fintype Z]

theorem damp_apply (c : ℝ) (v : Key Z d → ℝ) (a : Key Z d) :
    (damp Z d c *ᵥ v) a = (c^a.val.length)⁻¹ * v a := by
  rw [damp, mulVec_diagonal]

theorem damp_mul (c : ℝ) (P : Matrix (Key Z d) I ℝ) (a : Key Z d) (i : I) :
    (damp Z d c * P) a i = (c^a.val.length)⁻¹ * P a i := by
  rw [damp, diagonal_mul]

theorem damp_empty (c : ℝ) (v : Key Z d → ℝ) :
    (damp Z d c *ᵥ v) (empty Z d) = v (empty Z d) := by
  simp only [damp_apply, empty, List.length_nil, pow_zero, inv_one, one_mul]

theorem damp_contractive (Z : Type) [Fintype Z] (d : ℕ) (hc : 1 ≤ c) :
    Contractive (damp Z d c) := by
  intro v
  simp only [test, dotProduct, damp_apply]
  apply sum_le_sum
  intro a _
  have hp : 1 ≤ c^a.val.length := one_le_pow₀ hc
  have hi : (c^a.val.length)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  rw [mul_mul_mul_comm]
  exact mul_le_of_le_one_left (mul_self_nonneg _)
    ((mul_le_of_le_one_left (inv_nonneg.mpr (zero_le_one.trans hp)) hi).trans hi)

end LogRank.Jet
