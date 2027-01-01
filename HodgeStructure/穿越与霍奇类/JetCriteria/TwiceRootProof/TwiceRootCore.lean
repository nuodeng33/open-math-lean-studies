import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace TwiceRoot

variable {K F V X : Type*} [Field K] [AddCommGroup F] [Module K F]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]

structure Reads (s : (F × F) →ₗ[K] V) (p : V →ₗ[K] X) (i : F →ₗ[K] X) : Prop where
  independent : Function.Injective i
  read : ∀ x y, p (s (x,y)) = i x
  rotate : ∀ x y, s (x,y) = 0 → s (-y,x) = 0

variable {s : (F × F) →ₗ[K] V} {p : V →ₗ[K] X} {i : F →ₗ[K] X}

theorem first_zero (h : Reads s p i) {x y : F} (e : s (x,y) = 0) : x = 0 := by
  apply h.independent
  rw [← h.read x y, e, map_zero, map_zero]

theorem inject (h : Reads s p i) : Function.Injective s := by
  intro a b ha
  have e : s (a-b) = 0 := by rw [map_sub,ha,sub_self]
  apply sub_eq_zero.mp
  generalize a-b = z at e ⊢
  obtain ⟨x,y⟩ := z
  exact Prod.ext (first_zero h e) (neg_eq_zero.mp (first_zero h (h.rotate _ _ e)))

theorem twice [FiniteDimensional K F] [FiniteDimensional K V] (h : Reads s p i) :
    2 * Module.finrank K F ≤ Module.finrank K V := by
  have d := LinearMap.finrank_le_finrank_of_injective (inject h)
  rwa [Module.finrank_prod, ← two_mul] at d

end TwiceRoot
