import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
A rank factorization and its polynomial kernel vector. All the arithmetic
is valid at every specialization, including where the chosen minor vanishes.
-/

open Matrix

namespace KSOrbit

variable {I J R K : Type} [Fintype I] [Fintype J]
  [Fintype R] [DecidableEq R]

section Bounds

variable [Field K] [DecidableEq I] [DecidableEq J]

theorem factor (L : Matrix J I K) (x : I → K) (hx : L *ᵥ x = 0) (hn : x ≠ 0) :
    ∃ (r : ℕ) (_ : r < Fintype.card I)
      (U : Matrix J (Fin r) K) (V : Matrix (Fin r) I K)
      (F : Matrix (Fin r) J K) (G : Matrix I (Fin r) K),
      L = U * V ∧ F * U = 1 ∧ V * G = 1 := by
  let T := L.mulVecLin
  let r := Module.finrank K (LinearMap.range T)
  let e : LinearMap.range T ≃ₗ[K] (Fin r → K) :=
    (Module.finBasis K (LinearMap.range T)).equivFun
  let U := (LinearMap.range T).subtype.comp e.symm.toLinearMap
  let V := e.toLinearMap.comp T.rangeRestrict
  have hU : Function.Injective U :=
    (Submodule.injective_subtype _).comp e.symm.injective
  have hV : Function.Surjective V :=
    e.surjective.comp (LinearMap.range_eq_top.mp T.range_rangeRestrict)
  obtain ⟨F,hF⟩ := U.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hU)
  obtain ⟨G,hG⟩ := V.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hV)
  have h : T = U.comp V := by
    ext x j
    simp [U, V]
  have hp : 0 < Module.finrank K (LinearMap.ker T) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, ?_⟩
    exact fun he => hn (congrArg Subtype.val he)
  have hr : r < Fintype.card I := by
    have he : r + Module.finrank K (LinearMap.ker T) = Fintype.card I := by
      simpa [r, Module.finrank_pi] using T.finrank_range_add_finrank_ker
    omega
  refine ⟨r,hr,U.toMatrix',V.toMatrix',F.toMatrix',G.toMatrix',?_,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← h]
    exact L.toMatrix'_mulVecLin.symm
  · rw [← LinearMap.toMatrix'_comp, hF, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hG, LinearMap.toMatrix'_id]

end Bounds

variable [CommRing K]

/-- A prescribed vector projected onto the kernel on the open chart,
    with the determinant retained to clear all denominators. -/
noncomputable def probe (F : Matrix R J K) (G : Matrix I R K)
    (L : Matrix J I K) (x : I → K) : I → K :=
  ((F * L) * G).det • x -
    G *ᵥ (((F * L) * G).adjugate *ᵥ ((F * L) *ᵥ x))

theorem return_point (F : Matrix R J K) (G : Matrix I R K)
    (U : Matrix J R K) (V : Matrix R I K)
    (x : I → K) (hF : F * U = 1) (hG : V * G = 1)
    (hx : (U * V) *ᵥ x = 0) :
    probe F G (U * V) x = x := by
  unfold probe
  rw [← Matrix.mulVec_mulVec, hx, mulVec_zero, mulVec_zero,
    mulVec_zero, sub_zero, ← Matrix.mul_assoc, hF, Matrix.one_mul,
    hG, det_one, one_smul]

theorem kernel_all (F : Matrix R J K) (G : Matrix I R K)
    (U : Matrix J R K) (V : Matrix R I K) (x : I → K) :
    (U * V) *ᵥ probe F G (U * V) x = 0 := by
  let A := F * U
  let B := V * G
  have h : B * (A * B).adjugate * A = (A * B).det • (1 : Matrix R R K) := by
    rw [adjugate_mul_distrib, ← Matrix.mul_assoc B B.adjugate, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.adjugate_mul,
      Matrix.det_mul, smul_smul, mul_comm]
  have px : V *ᵥ probe F G (U * V) x = 0 := by
    unfold probe
    rw [← Matrix.mul_assoc F, Matrix.mul_assoc (F * U),
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec x (F * U) V, Matrix.mulVec_mulVec _ (V * G),
      Matrix.mulVec_mulVec]
    change (A * B).det • (V *ᵥ x) -
      (B * (A * B).adjugate * A) *ᵥ (V *ᵥ x) = 0
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  rw [← Matrix.mulVec_mulVec, px, mulVec_zero]

end KSOrbit