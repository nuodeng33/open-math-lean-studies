module

public import LogRank.WalshTransform

/-! Ordinary real rank of an XOR table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

def xorTable (h : Bits n → Bool) (x y : Bits n) : Bool := h (plus x y)

def support (u : Bits n → ℝ) : Finset (Bits n) := univ.filter fun x => u x ≠ 0

theorem diagonalize (h : Bits n → Bool) :
    bitMatrix (xorTable h) * walsh n = walsh n * diagonal (W (values h)) := by
  ext x a
  rw [Matrix.mul_diagonal,Matrix.mul_apply,expand,mul_sum]
  refine Fintype.sum_equiv (shift x) _ _ fun y => ?_
  change values h (plus x y) * character y a =
    character x a * (character a (plus x y) * values h (plus x y))
  rw [← mul_assoc,symm a (plus x y),← add_char,cancel,mul_comm]

theorem xor_rank (h : Bits n → Bool) :
    (bitMatrix (xorTable h)).rank = #(support (W (values h))) := by
  have hz : #(support (W (values h))) = (diagonal (W (values h))).rank := by
    rw [Matrix.rank_diagonal]
    exact (Fintype.card_subtype _).symm
  rw [hz]
  let U := ((2:ℝ)^n)⁻¹ • walsh n
  have h₁ : U * walsh n = 1 := by
    unfold U
    rw [smul_mul_assoc,square,inv_smul_smul₀ (by positivity)]
  have h₂ : walsh n * U = 1 := by
    unfold U
    rw [mul_smul_comm,square,inv_smul_smul₀ (by positivity)]
  have he := diagonalize h
  apply Nat.le_antisymm
  · calc
      _ = (walsh n * diagonal (W (values h)) * U).rank := by
        rw [← he,Matrix.mul_assoc,h₂,Matrix.mul_one]
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · calc
      _ = (U * (bitMatrix (xorTable h) * walsh n)).rank := by
        rw [he,← Matrix.mul_assoc,h₁,Matrix.one_mul]
      _ ≤ _ := (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

end LogRank.Walsh
