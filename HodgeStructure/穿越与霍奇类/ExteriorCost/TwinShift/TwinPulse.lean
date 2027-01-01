import TwinProduct
import Mathlib.LinearAlgebra.Matrix.Trace

namespace TwinShift
variable {R : Type*} [CommRing R] {L d : ℕ}

abbrev Sq (R : Type*) (L : ℕ) := Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) R

def shift (R : Type*) [Zero R] [One R] (L d : ℕ) : Sq R L :=
  Matrix.of fun i j => if j.1=i.1 ∧ j.2.val+d=i.2.val then 1 else 0

theorem shift_zero (R : Type*) [CommRing R] (L : ℕ) : shift R L 0=1 := by
  apply Matrix.ext
  intro i j
  rw [shift,Matrix.of_apply,Matrix.one_apply]
  simp [Fin.val_inj,Prod.ext_iff,eq_comm]

theorem shift_pull (P : Sq R L) (i j : Fin 2 × Fin L) (d : ℕ) :
    (P*shift R L d) i j =
       if h : j.2.val+d < L then P i (j.1,⟨_,h⟩) else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j.2.val+d<L
  · rw [dite_eq_left h,Finset.sum_eq_single (j.1,⟨_,h⟩)]
    · simp [shift]
    · intro k _ ne
      rw [shift,Matrix.of_apply,ite_eq_right,mul_zero]
      exact fun w => ne (Prod.ext w.1.symm (Fin.ext w.2.symm))
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    rw [shift,Matrix.of_apply,ite_eq_right,mul_zero]
    exact fun w => h (w.2.trans_lt k.2.isLt)

theorem shift_pow (R : Type*) [CommRing R] (L d : ℕ) :
    (shift R L 1)^d = shift R L d := by
  induction d with
  | zero => rw [pow_zero,shift_zero]
  | succ d ih =>
    rw [pow_succ,ih]
    apply Matrix.ext
    intro i j
    rw [shift_pull]
    simp only [shift,Matrix.of_apply]
    split
    · rw [show j.2.val+1+d=j.2.val+(d+1) by omega]
    · rw [ite_eq_right]
      intro eq
      omega

theorem shift_end (P : Sq R L) (h : d<L)
    (hf : ∀ i j, j.2.val+1<L → P i j=0) :
    Matrix.trace (P*(shift R L 1)^d) =
       ∑ i : Fin 2, P (i,⟨L-d-1,by omega⟩) (i,⟨L-1,by omega⟩) := by
  rw [shift_pow,Matrix.trace,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  let j : Fin L := ⟨L-d-1,by omega⟩
  rw [Finset.sum_eq_single j]
  · rw [Matrix.diag_apply,shift_pull,dite_eq_left (by dsimp [j]; omega)]
    congr 3
    dsimp [j]
    omega
  · intro k _ ne
    rw [Matrix.diag_apply,shift_pull]
    split
    · apply hf
      have nk : k.val ≠ L-d-1 := fun e => ne (Fin.ext e)
      change k.val+d+1<L
      rename_i u
      change k.val+d<L at u
      omega
    · rfl
  · simp

end TwinShift
