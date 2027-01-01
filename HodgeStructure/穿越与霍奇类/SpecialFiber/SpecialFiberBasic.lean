import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {R : Type*} [Ring R]

def Small (A : Submodule K V) (t : Module.End K V) : Prop :=
  ∀ z, t z ∈ A

theorem small_add {t u : Module.End K V} (ht : Small A t) (hu : Small A u) :
    Small A (t+u) := fun z => A.add_mem (ht z) (hu z)

theorem by_edge {W : Type*} [AddCommGroup W] [Module K W]
    (f : W →ₗ[K] V) (g : V →ₗ[K] W) (hf : ∀ w, f w ∈ A) : Small A (f.comp g) :=
  fun z => hf (g z)

theorem small_sum {ι : Type*} (s : Finset ι) (f : ι → Module.End K V)
    (hf : ∀ i ∈ s, Small A (f i)) : Small A (∑ i ∈ s, f i) := by
  intro z
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem A (fun i hi => hf i hi z)

structure Extension (R : Type*) [Ring R] (A : Submodule K V) where
  rep : R → Module.End K V
  stable : ∀ x, A ≤ Submodule.comap (rep x) A
  unit : Small A (rep 1 - 1)
  add : ∀ x y, Small A (rep (x+y) - (rep x + rep y))
  mul : ∀ x y, Small A (rep (x*y) - rep x * rep y)

end SpecialFiber
