import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Form (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  b : V →ₗ[K] V →ₗ[K] K
  ε : K
  sq : ε * ε = 1
  swap : ∀ x y, b y x = ε * b x y
  sep : ∀ x, (∀ y, b x y = 0) → x = 0

variable (B : Form K V)

theorem detect {x y : V} (h : ∀ t, B.b x t = B.b y t) : x = y := by
  apply sub_eq_zero.mp
  apply B.sep
  intro t
  rw [map_sub,LinearMap.sub_apply,h,sub_self]

theorem read {A C : Module.End K V}
    (h : ∀ z w, B.b (A z) w = B.b (C z) w) : A = C := by
  ext v
  exact detect B (h v)

end QuadForce
