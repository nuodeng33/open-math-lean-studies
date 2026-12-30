module

public import LogRank.ShellKrawBase
public import LogRank.LayersSharpCube
public import LogRank.HaloFusion
public import LogRank.DiagonalSuccess

/-! Conjugation by cube characters and the diagonal mass of a positive square root. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Matrix Fork Halo Layers
open scoped Classical

variable {r : ℕ}

variable {B O E : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ}

def twist (t : (Fin r → ZMod 2)) (B : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ) : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ :=
  Matrix.of fun i j => walshChar t (i+j) * B i j

theorem character_add (t i j : (Fin r → ZMod 2)) :
    walshChar t (i+j) = walshChar t i * walshChar t j := by
  rw [walshChar_symm,walshChar_mult,walshChar_symm i,walshChar_symm j]

theorem twist_psd (h : B.PosSemidef) (t : (Fin r → ZMod 2)) : (twist t B).PosSemidef := by
  have he : twist t B =
      diagonal (walshChar t) * B * (diagonal (walshChar t))ᵀ := by
    ext i j
    rw [diagonal_transpose, mul_diagonal, diagonal_mul]
    simp only [twist,of_apply,character_add]
    ring
  rw [he]
  exact Angle.sandwich h _

theorem twist_square (t : (Fin r → ZMod 2)) (B : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ) :
    twist t B * twist t B = twist t (B*B) := by
  ext i j
  simp only [twist,of_apply,Matrix.mul_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  have he : (i+k)+(k+j)=i+j := by
    rw [add_assoc,← add_assoc k, walsh_binary r k, zero_add]
  rw [mul_mul_mul_comm, ← character_add, he]

theorem twist_trace (t : (Fin r → ZMod 2)) (B : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ) : (twist t B).trace = B.trace := by
  apply sum_congr rfl
  intro i _
  change walshChar t (i+i)* B i i = B i i
  rw [walsh_binary r i]
  simp [walshChar]

theorem twist_coord (j : Fin r) (O : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ) :
    twist (Pi.single j 1) O = signChange (cubeTable r) (some j) O := by
  have h (i : (Fin r → ZMod 2)) : walshChar (Pi.single j 1) i = Paths.signed (cubeTable r) i (some j) := by
    have he := cube_sign (0 : (Fin r → ZMod 2)) i (some j)
    simpa [cubeAxis,walshChar] using he
  ext i k
  simp only [twist,of_apply,character_add,signChange]
  rw [h,h]

theorem trace_one_diag (h : ∀ i, O i i = 1) :
    O.trace = (Fintype.card (Fin r → ZMod 2) : ℝ) := by
  simp [Matrix.trace,h]

theorem diag_mass {I : Type} [Fintype I] {A D : Matrix I I ℝ} (ha : A.PosSemidef)
    (hs : A * A = D) (hd : ∀ i, D i i = 1) :
    (∑ i, (A i i)^2) ≤ (D.rank : ℝ) := by
  have hr : D.rank = A.rank := by
    simpa only [Angle.sym ha,hs] using rank_transpose_mul_self A
  obtain ⟨P,hp,ht⟩ := OrthogonalBound.make A
  rw [hr,← ht]
  apply sum_le_sum
  intro i _
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (P i) (A.col i)
  have hh : (∑ j, (A.col i j)^2) = 1 := by
    have he : (Aᵀ * A) i i = 1 := by rw [Angle.sym ha,hs,hd]
    simpa only [Matrix.mul_apply,transpose_apply,col_apply,sq] using he
  rw [hh,mul_one] at hc
  simpa only [col_apply,← Matrix.mul_apply,hp] using hc

end LogRank.Shell
