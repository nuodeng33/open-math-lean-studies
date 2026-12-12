import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MF25.EighthBlock

open Matrix

variable {F : Type*} [Field F]
variable (A : Matrix (Fin 6) (Fin 8) F) (B : Matrix (Fin 5) (Fin 8) F)
    (C : Matrix (Fin 5) (Fin 2) F)

/-- The concatenation of v and w is a nonzero vector in the block kernel. -/
theorem block_kernel {v : Fin 8 → F} {w : Fin 2 → F} (hv : v ≠ 0)
    (ha : A *ᵥ v = 0) (hb : B *ᵥ v + C *ᵥ w = 0) :
    ¬ Function.Injective (fromBlocks A 0 B C).mulVec := by
  intro hi
  have he : Sum.elim v w = (0 : Fin 8 ⊕ Fin 2 → F) := by
    apply hi
    rw [fromBlocks_mulVec, mulVec_zero]
    change Sum.elim (A *ᵥ v + (0 : Matrix (Fin 6) (Fin 2) F) *ᵥ w)
      (B *ᵥ v + C *ᵥ w) = _
    rw [ha, hb, zero_mulVec, add_zero]
    funext i
    cases i <;> rfl
  exact hv (funext fun i => congrFun he (Sum.inl i))

/-- A collision in the last two coordinates survives padding by eight zeros. -/
theorem block_collision (hc : ¬ Function.Injective C.mulVec) :
    ¬ Function.Injective (fromBlocks A 0 B C).mulVec := by
  intro hi
  apply hc
  intro x y hxy
  let z : Fin 8 → F := 0
  have he : Sum.elim z x = Sum.elim z y := by
    apply hi
    rw [fromBlocks_mulVec, fromBlocks_mulVec]
    change Sum.elim (A *ᵥ z + (0 : Matrix (Fin 6) (Fin 2) F) *ᵥ x)
      (B *ᵥ z + C *ᵥ x) = Sum.elim (A *ᵥ z + (0 : Matrix (Fin 6) (Fin 2) F) *ᵥ y)
      (B *ᵥ z + C *ᵥ y)
    rw [hxy, zero_mulVec, zero_mulVec]
  exact funext fun i => congrFun he (Sum.inr i)

/-- Any choice of ten rows is singular, in any column order. -/
theorem singular_minor {ι κ : Type*} [Fintype κ] {M : Matrix ι κ F}
    (h : ¬ Function.Injective M.mulVec) (rows : Fin 10 → ι) (cols : Fin 10 ≃ κ) :
    (M.submatrix rows cols).det = 0 := by
  by_contra hd
  have hi : Function.Injective (M.submatrix rows cols).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  apply h
  intro x y hxy
  have he : x ∘ cols = y ∘ cols := by
    apply hi
    rw [submatrix_mulVec_equiv, submatrix_mulVec_equiv]
    simp [Function.comp_assoc, hxy]
  exact funext fun i => by simpa using congrFun he (cols.symm i)

/-- Delete any one row, with arbitrary numberings of both index sets. -/
theorem delete_row (h : ¬ Function.Injective (fromBlocks A 0 B C).mulVec)
    (rows : Fin 11 ≃ Fin 6 ⊕ Fin 5) (cols : Fin 10 ≃ Fin 8 ⊕ Fin 2) (i : Fin 11) :
    ((fromBlocks A 0 B C).submatrix (rows ∘ i.succAbove) cols).det = 0 :=
  singular_minor (M := fromBlocks A 0 B C) h (rows ∘ i.succAbove) cols

#print axioms block_kernel
#print axioms block_collision
#print axioms singular_minor
#print axioms delete_row

end MF25.EighthBlock
