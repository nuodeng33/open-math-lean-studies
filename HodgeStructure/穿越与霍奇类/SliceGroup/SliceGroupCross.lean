import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Cross operators for both signs of the polarization. -/
noncomputable section
namespace SliceGroup

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {B : LinearMap.BilinForm K E} {s : K}

def skew (B : LinearMap.BilinForm K E) (Z : E →ₗ[K] E) : Prop :=
  ∀ x y, B (Z x) y = -B x (Z y)

def cross (B : LinearMap.BilinForm K E) (s : K) (v a : E) : E →ₗ[K] E :=
  (B v).smulRight a - s • (B a).smulRight v

def bracket (X Y : E →ₗ[K] E) := X.comp Y - Y.comp X

theorem apply_cross (v a x : E) :
    cross B s v a x = B v x • a - s • (B a x • v) := by
  simp [cross]

theorem apply_bracket (X Y : E →ₗ[K] E) (x : E) :
    bracket X Y x = X (Y x) - Y (X x) := by
  simp [bracket]

theorem is_skew (hs : s*s=1) (hb : ∀ x y, B x y = s * B y x) (v a : E) :
    skew B (cross B s v a) := by
  intro x y
  simp only [apply_cross,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [hb x a,hb x v]
  calc
    _ = -(B v y * (s * B a x) - s*s * (B a y * B v x)) +
          (1 - s*s) * (B v x * B a y) := by ring
    _ = _ := by ring_nf; rw [sq,hs]; ring

theorem cross_derivation {Z : E →ₗ[K] E} (hZ : skew B Z) (v a : E) :
    bracket Z (cross B s v a) = cross B s (Z v) a + cross B s v (Z a) := by
  ext x
  simp only [apply_bracket,apply_cross,LinearMap.add_apply,map_sub,map_smul]
  rw [hZ v x,hZ a x]
  module

theorem left_scalar (t : K) (v a : E) :
    cross B s (t • v) a = t • cross B s v a := by
  ext x
  simp only [LinearMap.smul_apply,apply_cross,map_smul,smul_eq_mul]
  module

theorem right_scalar (t : K) (v a : E) :
    cross B s v (t • a) = t • cross B s v a := by
  ext x
  simp only [LinearMap.smul_apply,apply_cross,map_smul,smul_eq_mul]
  module

end SliceGroup
