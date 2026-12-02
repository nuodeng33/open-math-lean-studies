import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! The trace matrix of the Kummer basis at a tame eighth-order pole. -/
namespace MF25.TamePole
open Matrix Equiv

private def partner : Equiv.Perm (Fin 8) :=
  Equiv.swap 1 7 * Equiv.swap 2 6 * Equiv.swap 3 5

/-- The trace of powers of a root of T^8-a: only powers 0 and 8 occur
among the entries in the trace matrix of 1,T,...,T^7. -/
def gram {K : Type*} [CommRing K] (a : K) : Matrix (Fin 8) (Fin 8) K :=
  fun i j => if i.val+j.val=0 then 8 else if i.val+j.val=8 then 8*a else 0

theorem det_gram {K : Type*} [CommRing K] (a : K) :
    (gram a).det = -(8^8*a^7) := by
  let w : Fin 8 → K := fun i => if i=0 then 8 else 8*a
  have hp : ∀ i j : Fin 8, i = partner j ↔ i.val+j.val=0 ∨ i.val+j.val=8 := by
    decide +kernel
  have h : gram a = (diagonal w).submatrix id partner := by
    ext i j
    simp only [gram,submatrix_apply,id_eq,diagonal_apply,hp]
    by_cases h0 : i.val+j.val=0
    · have hi : i=0 := Fin.ext (by change i.val=0; omega)
      rw [if_pos h0,if_pos (Or.inl h0)]
      simp [w,hi]
    · by_cases h8 : i.val+j.val=8
      · have hi : i≠0 := by
          intro eqn
          subst i
          have hj := j.isLt
          change 0+j.val=8 at h8
          omega
        rw [if_neg h0,if_pos h8,if_pos (Or.inr h8)]
        simp [w,hi]
      · rw [if_neg h0,if_neg h8,if_neg (not_or_intro h0 h8)]
  have sign : Equiv.Perm.sign partner = -1 := by
    decide +kernel
  rw [h,det_permute',sign,det_diagonal,Fin.prod_univ_eight]
  simp (config := {decide := true}) [w]
  ring

#print axioms det_gram
end MF25.TamePole
