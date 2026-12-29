module

public import LogRank.VolumeOrdered

/-! Bound the volume seen in any orthonormal frame by the total squared minor volume. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

theorem gram (L : Matrix I X ℝ) :
    (Fintype.card I).factorial * (L*Lᵀ).det =
      ∑ x : I → X, (L.submatrix id x).det^2 := by
  rw [binet]
  refine sum_congr rfl (fun x _ => ?_)
  rw [← transpose_submatrix,det_transpose,sq]

theorem volume_lower (L : Matrix I X ℝ) (M : Matrix X I ℝ) (hl : L*Lᵀ = 1) :
    (Fintype.card I).factorial * (L*M).det^2 ≤
      ∑ x : I → X, (M.submatrix x id).det^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq univ
    (fun x : I → X => (L.submatrix id x).det) (fun x : I → X => (M.submatrix x id).det)
  rw [← binet,← gram,hl,det_one,mul_one,mul_pow,pow_two,mul_assoc] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Nat.factorial_pos _)

theorem lower (L : Matrix I X ℝ) (M : Matrix X Y ℝ) (hl : L*Lᵀ = 1) :
    ((Fintype.card I).factorial:ℝ)^2 * (L*M*(L*M)ᵀ).det ≤
      ∑ y : I → Y, ∑ x : I → X, (M.submatrix x y).det^2 := by
  rw [sq,mul_assoc,gram,Finset.mul_sum]
  apply sum_le_sum
  intro y _
  have he : (L*M).submatrix id y = L * M.submatrix id y := by
    ext i j
    simp [Matrix.mul_apply]
  rw [he]
  exact volume_lower _ (M.submatrix id y) hl

end LogRank.Volume
