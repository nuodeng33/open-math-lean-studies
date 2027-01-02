import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

/-- Measurement in degree two, with an ample test and the intersection
form. The two evaluation identities express the projection formula. -/
structure Chart (Z : Set V) (T : Type*) [AddCommGroup T] [Module ℚ T] where
  read : U →ₗ[ℚ] T
  ample : V
  take : T →ₗ[ℚ] V
  line : T →ₗ[ℚ] ℚ
  form : T →ₗ[ℚ] Module.Dual ℚ T
  index : ∀ t : T, t ≠ 0 → line t = 0 → form t t < 0
  ample_lives : ample ∈ span ℚ Z
  take_lives : ∀ t, take t ∈ span ℚ Z
  degree : ∀ u, b u ample = line (read u)
  product : ∀ u t, b u (take t) = form (read u) t

theorem blind_span {u : U} (h : ∀ z ∈ Z, b u z = 0) :
    span ℚ Z ≤ LinearMap.ker (b u) :=
  span_le.mpr (fun z hz => LinearMap.mem_ker.mpr (h z hz))

end DivisorProbe
