import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace TraceLimit
open Matrix Finset Equiv

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}

def loop (D : Matrix ι ι R) (σ : Perm (Fin n)) : R :=
  ∑ f : Fin n → ι, ∏ i, D (f (σ i)) (f i)

omit [DecidableEq ι] in
theorem straight (D : Matrix ι ι R) : loop D (1 : Perm (Fin n)) = D.trace ^ n := by
  have h := Fintype.prod_sum (ι := Fin n) (κ := fun _ => ι)
    (fun _ i => D i i)
  simpa [loop,Matrix.trace,Matrix.diag] using h.symm

omit [DecidableEq ι] in
theorem allCycles (D : Matrix ι ι R) (hn : Fintype.card ι < n) :
    ∑ σ : Perm (Fin n), (((Perm.sign σ : ℤ) : R) * loop D σ) = 0 := by
  simp only [loop,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun f _ => ?_
  have hf : ¬Function.Injective f := by
    intro hi
    have he := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin] at he
    exact hn.not_ge he
  obtain ⟨i,j,hij,he⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    unfold Function.Injective at hf
    push Not at hf
    exact hf
  have hd : (D.submatrix f f).det = 0 := Matrix.det_zero_of_row_eq he (by
    funext k
    simp only [Matrix.submatrix_apply,hij])
  rw [Matrix.det_apply'] at hd
  exact hd

end TraceLimit
