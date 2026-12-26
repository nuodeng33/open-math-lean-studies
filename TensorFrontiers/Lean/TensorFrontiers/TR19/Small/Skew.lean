module

public import TensorFrontiers.TR19.Small.Skew.Eigen
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A skew pencil in dimension two modulo four has a nonzero singular parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module LinearMap

namespace TensorFrontiers.TR19.Small

open scoped Matrix

namespace Skew

variable {K : Type*} [Field K] {p : ℕ} {A B : Matrix (Fin p) (Fin p) K}

theorem bilinear_skew (ha : Aᵀ = -A) (x y : Fin p → K) :
    A.toBilin' x y = -A.toBilin' y x := by
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ha, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- A singular member with the coefficient of B fixed at one when A is invertible. -/
theorem singular_ratio [IsRealClosed K] [NeZero (2 : K)] (hp : p % 4 = 2)
    (ha : Aᵀ = -A) (hb : Bᵀ = -B) (hn : A.det ≠ 0) :
    ∃ μ : K, ∃ x : Fin p → K, x ≠ 0 ∧ (B - μ • A) *ᵥ x = 0 := by
  let T : Module.End K (Fin p → K) := Matrix.mulVecLin (A⁻¹ * B)
  have hit (x : Fin p → K) : A *ᵥ T x = B *ᵥ x := by
    change A *ᵥ ((A⁻¹ * B) *ᵥ x) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hn), Matrix.one_mul]
  have he (x y : Fin p → K) : A.toBilin' x (T y) = B.toBilin' x y := by
    rw [Matrix.toBilin'_apply', hit, Matrix.toBilin'_apply']
  have ht (x y : Fin p → K) : A.toBilin' (T x) y = A.toBilin' x (T y) := by
    rw [bilinear_skew ha, he, he, bilinear_skew hb y x, neg_neg]
  have hd : finrank K (Fin p → K) % 4 = 2 := by
    rwa [finrank_pi,Fintype.card_fin]
  have hu : A.toBilin'.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hn
  obtain ⟨μ,x,hx,hμ⟩ := skew_eigenvector hd (bilinear_skew ha) hu ht
  refine ⟨μ,x,hx,?_⟩
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,← hit,hμ,Matrix.mulVec_smul,sub_self]

end Skew

/-- Every real two-parameter pencil of alternating matrices in dimension
two modulo four has a nontrivial singular member. The parameter is nonzero
even when the pencil itself has a kernel. -/
theorem alternating_singular {p : ℕ} (hp : p % 4 = 2)
    (L : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ)
    (h : ∀ v, (L v)ᵀ = -L v) :
    ∃ v, v ≠ 0 ∧ ∃ x, x ≠ 0 ∧ L v *ᵥ x = 0 := by
  let a : Fin 2 → ℝ := Pi.single 0 1
  let b : Fin 2 → ℝ := Pi.single 1 1
  by_cases hs : (L a).det = 0
  · refine ⟨a,?_,Matrix.exists_mulVec_eq_zero_iff.mpr hs⟩
    intro he
    have hh := congrFun he 0
    simp [a] at hh
  obtain ⟨μ,x,hx,hμ⟩ := Skew.singular_ratio hp (h a) (h b) hs
  refine ⟨b - μ • a,?_,x,hx,?_⟩
  · intro he
    have hh := congrFun he 1
    simp [a,b] at hh
  rwa [map_sub, map_smul]

end TensorFrontiers.TR19.Small
