module

public import LogRank.RootSelectPair

/-! A rectangular list of features may change dimension at every step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype J] {z : Matrix Y I ℝ} {S T : Finset Y}

def move (z : Matrix Y I ℝ) (T : Finset Y) (D : Matrix I J ℝ) : Matrix Y J ℝ :=
  Matrix.of (mode z T) * D

omit [Fintype J] in
theorem avg_move (z : Matrix Y I ℝ) (T : Finset Y) (D : Matrix I J ℝ) :
    StatePick.avg (move z T D) T = Dᵀ*diagonal (view z T).d*D := by
  have he : rows (move z T D) T = rows (Matrix.of (mode z T)) T * D := rfl
  rw [← diag z T]
  simp only [StatePick.avg,he,transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem sqrt_basis {M : Matrix I I ℝ} (V : StatePick.View M) :
    diagonal (RootPrice.scale (roots V)) * diagonal (RootPrice.scale (roots V)) =
      diagonal V.d := by
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [RootPrice.scale,cube,Real.mul_self_sqrt (V.nn i)]

variable [Fintype X] [Fintype U]
def linked (D : Matrix I J ℝ) (P : X → Matrix I U ℝ) : Prop :=
  D*Dᵀ = (Fintype.card X:ℝ)⁻¹ • ∑ x, P x * (P x)ᵀ

theorem move_level {D : Matrix I J ℝ} {P : X → Matrix I U ℝ} (h : linked D P)
    (z : Matrix Y I ℝ) (T : Finset Y) :
    value (move z T D) T = RootPrice.budget (RootPrice.next (roots (view z T)) P) := by
  symm
  apply gram_swap (StatePick.see (update_psd _ _)) (view (move z T D) T)
    (B := diagonal (RootPrice.scale (roots (view z T)))*D)
  · dsimp only [update]
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc D Dᵀ,h,← Matrix.mul_assoc]
  rw [transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc Dᵀ,
    sqrt_basis,avg_move]

end LogRank.RootSelect
