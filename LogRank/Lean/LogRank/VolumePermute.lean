module

public import LogRank.VolumeClose
public import LogRank.SignBlocks

/-! Relabel either or both sides of a rectangular real matrix without changing its nuclear norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

theorem trans_le (M : Matrix X Y ℝ) : nuclear Mᵀ ≤ nuclear M := by
  obtain ⟨_,_,B,C,he,hb,hc⟩ := nuclear_factors M
  have h := nuclear_charge Cᵀ Bᵀ
  rw [← transpose_mul,← he,mass_trans,mass_trans,hb] at h
  apply le_of_sq_le_sq _ (nuclear_nn _)
  rw [sq (nuclear M)]
  exact h.trans (mul_le_mul_of_nonneg_right hc (nuclear_nn _))

theorem trans (M : Matrix X Y ℝ) : nuclear Mᵀ = nuclear M :=
  le_antisymm (trans_le M) (by simpa using trans_le Mᵀ)

theorem permute (M : Matrix X Y ℝ) (e : J ≃ Y) : nuclear (M.submatrix id e) = nuclear M := by
  apply nuclear_gram
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem reindex (M : Matrix X Y ℝ) (a : I ≃ X) (e : J ≃ Y) :
    nuclear (M.submatrix a e) = nuclear M := by
  apply Eq.trans _ (permute M e)
  rw [← trans,← trans (M.submatrix id e),transpose_submatrix,transpose_submatrix]
  exact permute (Mᵀ.submatrix e id) a

end LogRank.Volume
