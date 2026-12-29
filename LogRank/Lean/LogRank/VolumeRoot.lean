module

public import LogRank.VolumeSlice

/-! Recover the full nonnegative list of singular values and its exact trace and support size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [DecidableEq X] [Fintype Y]

theorem singular (M : Matrix X Y ℝ) :
    ∃ (U : Matrix X X ℝ) (s : X → ℝ), Uᵀ * U = 1 ∧
      Uᵀ * (M*Mᵀ) * U = diagonal (fun i => s i * s i) ∧
      (∀ i, 0 ≤ s i) ∧ nuclear M = ∑ i, s i ∧
      (univ.filter (fun i => s i ≠ 0)).card ≤ M.rank := by
  classical
  have hm : (M*Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
  let B := Classical.choose (root_exists hm)
  have hs : B.PosSemidef ∧ B*B = M*Mᵀ := Classical.choose_spec (root_exists hm)
  obtain ⟨U,s,_,hu,hp,hb⟩ := decompose hs.1
  have he : Uᵀ * (M*Mᵀ) * U = diagonal (fun i => s i * s i) := by
    rw [← hs.2,hb,build_prod hu,BinaryGrowth.rebuild,← Matrix.mul_assoc,← Matrix.mul_assoc,
      hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  refine ⟨U,s,hu,he,hp,?_,?_⟩
  · change B.trace = _
    rw [hb,BinaryGrowth.rebuild,Matrix.trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
    simp [Matrix.trace]
  have hl : (diagonal (fun i => s i*s i)).rank ≤ M.rank := by
    rw [← he]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
  rw [rank_diagonal] at hl
  simpa [Fintype.card_subtype] using hl

end LogRank.Volume
