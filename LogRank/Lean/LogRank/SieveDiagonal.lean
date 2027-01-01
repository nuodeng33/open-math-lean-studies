module

public import LogRank.SievePerturb

/-! An explicit contraction with signed square-root weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



def row (u : I → ℝ) : Matrix Unit I ℝ := Matrix.of fun _ j => u j

theorem row_short {u : I → ℝ} (h : ∑ i, (u i)^2 ≤ 1) : Contractive (row u) := by
  intro w
  have hh : u ⬝ᵥ u ≤ 1 := by simpa [dotProduct,sq] using h
  have he := (LogRank.Angle.cs u w).trans
    (mul_le_of_le_one_left (LogRank.Angle.nn w) hh)
  simpa [test,mulVec,dotProduct,sq,row] using he

def leftRow (u : H → ℝ) := row (fun p : H × Unit => u p.1)

theorem left_short {u : H → ℝ} (h : ∑ i, (u i)^2 ≤ 1) :
    Contractive (leftRow u) := by
  apply row_short
  simpa only [Fintype.sum_prod_type,Fintype.sum_unique] using h

theorem left_probe (u : H → ℝ) (R : Matrix H J ℝ)
    (w : Unit → ℝ) (hw : w ⬝ᵥ w = 1) :
    probe (leftRow u) R w = ∑ j, (∑ i, u i * R i j)^2 := by
  have hh : (w ())^2 = 1 := by simpa [dotProduct,sq] using hw
  rw [probe]
  apply sum_congr rfl
  intro j _
  simp [test,dotProduct,mulVec,leftRow,row,tens,Fintype.sum_prod_type,← sq,
    ← mul_assoc,← Finset.sum_mul,mul_pow,hh]

def weights (q : H → ℝ) := Matrix.diagonal (fun i => √(q i))

theorem weights_cost {q : H → ℝ} (hq : ∀ i, 0 ≤ q i) :
    LogRank.Angle.mass (weights q) = ∑ i, q i := by
  simp [LogRank.Angle.mass_sum,weights,diagonal_apply,ite_pow,Real.sq_sqrt,hq]

theorem weights_mul {q : H → ℝ} (hq : ∀ i, 0 ≤ q i) (b : H → ℝ) (j : H) :
    (weights q * (row (fun i => b i * √(q i)))ᵀ) j () = b j * q j := by
  simp only [weights,Matrix.diagonal_mul,transpose_apply,row,of_apply]
  rw [mul_left_comm,← sq,sq_sqrt (hq _)]

theorem weights_image {q : H → ℝ} (hq : ∀ i, 0 ≤ q i) (b : H → ℝ) :
    flat (weights q * (row (fun i => b i * √(q i)))ᵀ) =
      (leftRow (fun i => b i * q i))ᵀ *ᵥ (fun _ => 1) := by
  ext ⟨i,u⟩
  cases u
  simpa [flat,leftRow,row,mulVec,dotProduct] using weights_mul hq b i

end LogRank.Sieve
