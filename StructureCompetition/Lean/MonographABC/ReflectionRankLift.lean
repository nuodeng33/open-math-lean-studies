module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
Migrated from ebd7f53001554bc0566b20fc881f3adabeaf2797
MultiplicationBudget/degree32/synthesis/ReflectionRankLift.lean.
-/

namespace MF25.ReflectionRank

variable {m n : ℕ} {F : Type*} [Field F] [CharZero F]

/-- Lift a modular left inverse entrywise. Its product with the original
integer matrix has determinant congruent to one, hence nonzero in F. -/
theorem lift_left_inverse {p : ℕ} [NeZero p] [Nontrivial (ZMod p)]
    (M : Matrix (Fin m) (Fin n) ℤ) (L : Matrix (Fin n) (Fin m) (ZMod p))
    (h : L * M.map (Int.castRingHom (ZMod p)) = 1) :
    Function.Injective (M.map (Int.castRingHom F)).mulVec := by
  let B := L.map fun x => (x.val : ℤ)
  have hB : B.map (Int.castRingHom (ZMod p)) = L := by
    ext i j
    simp [B]
  have hd : (B * M).det ≠ 0 := by
    intro hz
    have he := (Int.castRingHom (ZMod p)).map_det (B * M)
    change _ = ((B * M).map (Int.castRingHom (ZMod p))).det at he
    rw [hz, map_zero, Matrix.map_mul, hB, h, Matrix.det_one] at he
    exact zero_ne_one he
  have hi : Function.Injective ((B * M).map (Int.castRingHom F)).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change ((Int.castRingHom F).mapMatrix (B * M)).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr hd
  rw [Matrix.map_mul] at hi
  intro x y hxy
  apply hi
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

/-- An injectivity check over a prime field suffices without an explicit inverse. -/
theorem lift_injective {p : ℕ} [Fact p.Prime]
    (M : Matrix (Fin m) (Fin n) ℤ)
    (h : Function.Injective (M.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Injective (M.map (Int.castRingHom F)).mulVec := by
  let A := M.map (Int.castRingHom (ZMod p))
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  apply lift_left_inverse M (LinearMap.toMatrix' g)
  have he := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin, LinearMap.toMatrix'_id] at he
  exact he

/-- For the degree-29 evaluation vector only the three pure powers are needed. -/
theorem macaulay_obstruction_mod101
    (M : Matrix (Fin 619) (Fin 465) ℤ) (L : Matrix (Fin 465) (Fin 619) (ZMod 101))
    (h : L * M.map (Int.castRingHom (ZMod 101)) = 1)
    (A K u : F) (values : Fin 465 → F)
    (ha : values 464 = A^29) (hk : values 29 = K^29) (hu : values 0 = u^29)
    (eq : (M.map (Int.castRingHom F)).mulVec values = 0) :
    A = 0 ∧ K = 0 ∧ u = 0 := by
  let _ : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have h0 : values = 0 := lift_left_inverse (F := F) M L h (by simpa using eq)
  rw [h0] at ha hk hu
  simp only [Pi.zero_apply] at ha hk hu
  exact ⟨Classical.byContradiction fun h => pow_ne_zero 29 h ha.symm,
         Classical.byContradiction fun h => pow_ne_zero 29 h hk.symm,
         Classical.byContradiction fun h => pow_ne_zero 29 h hu.symm⟩

#print axioms lift_left_inverse
#print axioms lift_injective
#print axioms macaulay_obstruction_mod101

end MF25.ReflectionRank
