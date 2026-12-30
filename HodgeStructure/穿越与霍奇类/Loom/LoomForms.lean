import LoomSum
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]

abbrev Row3 (K : Type*) := Fin 3 → K
abbrev Square3 (K : Type*) := Fin 3 → Fin 3 → K

def rectangle (K : Type*) [Field K] : Row3 K →ₗ[K] Row3 K →ₗ[K] Square3 K where
  toFun x :=
    { toFun := fun y i j => x i * y j
      map_add' := by intro y z; funext i j; simp [mul_add]
      map_smul' := by intro a y; funext i j; simp [mul_left_comm] }
  map_add' := by intro x y; apply LinearMap.ext; intro z; funext i j; simp [add_mul]
  map_smul' := by intro a x; apply LinearMap.ext; intro y; funext i j; simp [mul_assoc]

def alternating (K : Type*) [Field K] : Row3 K →ₗ[K] Row3 K →ₗ[K] Square3 K :=
  rectangle K - (rectangle K).flip

theorem alt_values (x y : Row3 K) (i j : Fin 3) :
    alternating K x y i j = x i*y j-y i*x j := rfl

theorem nondeg {x : Row3 K} (h : x ≠ 0) (y : Row3 K) (hy : rectangle K x y = 0) : y=0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact funext fun j => (mul_eq_zero.mp
    (show x i * y j = 0 from congrFun (congrFun hy i) j)).resolve_left hi

end
end Sections
