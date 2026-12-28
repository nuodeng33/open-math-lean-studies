module

public import LogRank.ExchangeResult
public import LogRank.SquareSlotChain

/-! Rotate a three-axis array without changing its entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

def slices (T : Matrix O (I × J) ℝ) (j : J) : Matrix I O ℝ :=
  Matrix.of fun i o => T o (i,j)

def turn (T : Matrix O (I × J) ℝ) : Matrix I (J × O) ℝ :=
  Matrix.of fun i p => T p.2 (i,p.1)

theorem slices_left (T : Matrix O (I × J) ℝ) (x : O → ℝ) :
    (∑ j, en (slices T j *ᵥ x)) = en (Tᵀ *ᵥ x) := by
  rw [Square.en_prod']
  rfl

theorem slices_right (T : Matrix O (I × J) ℝ) (y : I → ℝ) :
    (∑ j, en ((slices T j)ᵀ *ᵥ y)) = en ((turn T)ᵀ *ᵥ y) := by
  rw [Square.en_prod]
  rfl

theorem turn_dot (T : Matrix O (I × J) ℝ) (x : I → ℝ) (y : J → ℝ) (z : O → ℝ) :
    x ⬝ᵥ (turn T *ᵥ tens y z) = z ⬝ᵥ (T *ᵥ tens x y) := by
  simp only [dotProduct,mulVec,tens,turn,of_apply,Fintype.sum_prod_type,mul_sum]
  have hh (i : I) :
      (∑ j, ∑ o, x i * (T o (i,j) * (y j * z o))) =
      ∑ o, ∑ j, z o * (T o (i,j) * (x i * y j)) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [hh]
  rw [sum_comm]

theorem triple_ext {T L : Matrix O (I × J) ℝ}
    (h : ∀ x y z, z ⬝ᵥ (T *ᵥ tens x y) = z ⬝ᵥ (L *ᵥ tens x y)) : T = L := by
  ext o p
  rcases p with ⟨i,j⟩
  have ht := h (Pi.single i 1) (Pi.single j 1) (Pi.single o 1)
  simpa [tens,mulVec,dotProduct,Pi.single_apply,Fintype.sum_prod_type,
    ite_mul,mul_ite] using ht

end LogRank.Exchange
