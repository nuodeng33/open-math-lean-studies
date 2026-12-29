module

public import LogRank.VolumeGram

/-! A projection onto selected singular directions, including zero singular values. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [DecidableEq X] [Fintype Y] [Fintype I] [DecidableEq I]

def observe (e : I ↪ X) (U : Matrix X X ℝ) := Uᵀ.submatrix e id

omit [DecidableEq X] [Fintype I] [DecidableEq I] in
theorem compress (e : I ↪ X) (U H : Matrix X X ℝ) :
    observe e U * H * (observe e U)ᵀ = (Uᵀ*H*U).submatrix e e := by
  ext i j
  simp [Matrix.mul_apply,observe]

omit [Fintype I] [Fintype X] in
theorem on_diagonal (e : I ↪ X) (d : X → ℝ) :
    (diagonal d).submatrix e e = diagonal (d ∘ e) := by
  ext i j
  simp [diagonal_apply]

omit [Fintype I] in
theorem ortho {U : Matrix X X ℝ} (hu : Uᵀ*U = 1) (e : I ↪ X) :
    observe e U * (observe e U)ᵀ = 1 := by
  have hh := compress e U 1
  rw [Matrix.mul_one,Matrix.mul_one,hu] at hh
  rw [hh]
  ext i j
  simp [Matrix.one_apply]

theorem measure {U : Matrix X X ℝ} (e : I ↪ X)
    (M : Matrix X Y ℝ) (s : X → ℝ) (he : Uᵀ*(M*Mᵀ)*U = diagonal (fun i => s i*s i)) :
    (observe e U * M * (observe e U * M)ᵀ).det = (∏ i, s (e i))^2 := by
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (observe _ _) M,compress,he,
    on_diagonal,det_diagonal]
  simp [prod_mul_distrib,sq]

end LogRank.Volume
