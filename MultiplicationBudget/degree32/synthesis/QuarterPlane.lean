import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MF25.QuarterPlane

open Matrix

variable {F : Type*} [Field F]

/-- The coefficient vector of the product of independent linear forms. -/
theorem coefficients_nonzero (a b c d : F) (h : a * d - b * c ≠ 0) :
    ![a * c, a * d + b * c, b * d] ≠ (0 : Fin 3 → F) := by
  intro hz
  have hac : a * c = 0 := congrFun hz 0
  have hmix : a * d + b * c = 0 := congrFun hz 1
  apply h
  rcases mul_eq_zero.mp hac with ha | hc
  · rw [ha, zero_mul, zero_add] at hmix
    rw [ha, zero_mul, hmix, sub_zero]
  · rw [hc, mul_zero, add_zero] at hmix
    rw [hc, mul_zero, hmix, sub_zero]

variable (T : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] (Fin 5 → F))
    (x y : Fin 3 → F)

/-- Each row records the values on the three symmetric pairs. -/
def columns : Matrix (Fin 5) (Fin 3) F :=
  Matrix.of fun i => ![T x x i, T x y i, T y y i]

theorem kernel_relation (hsym : ∀ u v, T u v = T v u) (a b c d : F)
    (hz : T (a • x + b • y) (c • x + d • y) = 0) :
    columns T x y *ᵥ ![a * c, a * d + b * c, b * d] = 0 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hsym y x] at hz
  funext i
  have hi := congrFun hz i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  simp [columns, mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination hi

theorem dependent_columns (hsym : ∀ u v, T u v = T v u) (a b c d : F)
    (h : a * d - b * c ≠ 0) (hz : T (a • x + b • y) (c • x + d • y) = 0) :
    ∃ z : Fin 3 → F, z ≠ 0 ∧ columns T x y *ᵥ z = 0 :=
  ⟨_, coefficients_nonzero a b c d h, kernel_relation T x y hsym a b c d hz⟩

/-- Every choice of three rows inherits the same nonzero kernel vector. -/
theorem minors_vanish (hsym : ∀ u v, T u v = T v u) (a b c d : F)
    (h : a * d - b * c ≠ 0) (hz : T (a • x + b • y) (c • x + d • y) = 0)
    (rows : Fin 3 → Fin 5) : ((columns T x y).submatrix rows id).det = 0 := by
  obtain ⟨z, hne, hker⟩ := dependent_columns T x y hsym a b c d h hz
  let M := (columns T x y).submatrix rows id
  have hm : M *ᵥ z = 0 := funext fun i => congrFun hker (rows i)
  by_contra hn
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hn
  apply hne
  calc
    z = M⁻¹ *ᵥ (M *ᵥ z) := by rw [mulVec_mulVec, M.nonsing_inv_mul hu, one_mulVec]
    _ = 0 := by rw [hm, mulVec_zero]

#print axioms coefficients_nonzero
#print axioms kernel_relation
#print axioms dependent_columns
#print axioms minors_vanish

end MF25.QuarterPlane
