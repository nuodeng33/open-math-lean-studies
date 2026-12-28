module

public import LogRank.SquareSlotThreshold

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I : Type} {n : ℕ}

theorem tape_weight {u : I → ℝ} (hn : ∀ i, 0 ≤ u i) (hb : ∀ i, u i ≤ 1)
    (x : Tape I n) (j : Fin n) : ∏ i, u (x i) ≤ u (x j) := by
  rw [← prod_erase_mul _ _ (mem_univ j)]
  exact mul_le_of_le_one_left (hn _)
    (prod_le_one₀ (fun _ _ => hn _) (fun _ _ => hb _))

theorem diagonal_factor [DecidableEq I] (u : I → ℝ) (n : ℕ) :
    factor (diagonal u) n = diagonal (fun x => ∏ j, u (x j)) := by
  ext x y
  rw [factor,of_apply,diagonal_apply]
  by_cases he : x = y
  · subst y
    simp [diagonal_apply_eq]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

theorem factor_transpose (A : Matrix I I ℝ) (n : ℕ) :
    (factor A n)ᵀ = factor Aᵀ n := by
  ext i j
  rfl

variable {Z : Type} [Fintype Z] {d : ℕ} {H U : Op Z d} {u : Key Z d → ℝ}

theorem read_adjoint (H G : Op Z d) (q : Key Z d → ℝ) (n : ℕ) :
    read H q n ⬝ᵥ read G q n = read (1 : Op Z d) q n ⬝ᵥ read (G*Hᵀ) q n := by
  have he : read H q n = factor Hᵀ n *ᵥ read (1 : Op Z d) q n := by
    simpa only [Matrix.one_mul] using read_reshape 1 H q n
  rw [he,read_reshape,dotProduct_comm,adjoint,factor_transpose,transpose_transpose,dotProduct_comm]

theorem read_diagonal (U : Op Z d) (q : Key Z d → ℝ) (u : Key Z d → ℝ) (n : ℕ)
    (y : Tape (Key Z d) n) :
    read (U * diagonal u) q n y = (∏ j, u (y j))*read U q n y := by
  rw [read_reshape,diagonal_transpose,diagonal_factor,mulVec_diagonal]

theorem weighted_energy (h : H*Hᵀ = U*diagonal u*Uᵀ) (q : Key Z d → ℝ)
    (n : ℕ) :
    en (read H q n) = ∑ y, (∏ j, u (y j))*read U q n y^2 := by
  rw [en,read_adjoint,h,← read_adjoint,dotProduct]
  exact sum_congr rfl fun y _ => by rw [read_diagonal]; ring

end LogRank.Square
