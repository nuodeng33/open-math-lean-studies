module

public import LogRank.StatePickView

/-! Pairing eigenvalues of two real matrices through the squared overlaps of their eigenvectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {M N L : Matrix X X ℝ}
namespace View
variable (V : View M) (W : View N)

def joint (i j : X) := ((V.Oᵀ*W.O) i j)^2

theorem row (i : X) : ∑ j, V.joint W i j = 1 := by
  have he : (V.Oᵀ*W.O)*(V.Oᵀ*W.O)ᵀ = 1 := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc W.O,
      W.left,Matrix.one_mul,V.right]
  simpa only [joint,Matrix.mul_apply,transpose_apply,one_apply_eq,sq] using
    congrArg (fun M : Matrix X X ℝ => M i i) he

theorem col (j : X) : ∑ i, V.joint W i j = 1 := by
  have he : V.Oᵀ*W.O = (W.Oᵀ*V.O)ᵀ := by simp
  simp only [joint,he,transpose_apply]
  exact W.row V j

theorem pair (u v : X → ℝ) :
    (rebuild V.O u * rebuild W.O v).trace =
      ∑ i, ∑ j, V.joint W i j * (u i*v j) := by
  let R := V.Oᵀ * W.O
  have he : W.Oᵀ * V.O = Rᵀ := by simp [R]
  unfold rebuild
  rw [Matrix.mul_assoc (V.O*_),Matrix.mul_assoc V.O,Matrix.trace_mul_comm V.O]
  simp only [Matrix.mul_assoc,he]
  rw [← Matrix.mul_assoc V.Oᵀ]
  change (diagonal u*(R*(diagonal v*Rᵀ))).trace = _
  unfold Matrix.trace
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,diagonal_mul,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diagonal_mul,transpose_apply]
  change _ = R i j ^ 2 * (u i*v j)
  ring

end View

end LogRank.StatePick
