import DivisorProbeCycle

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}
variable {T : Type*} [AddCommGroup T] [Module ℚ T]
    (g : Chart b Z T) {u : U}

theorem blind_read (h : ∀ z ∈ Z, b u z = 0) :
    g.read u = 0 := by
  by_contra hx
  obtain ⟨z,hz,he⟩ := component b g hx
  exact he (h z hz)

theorem blind_pair (h : ∀ z ∈ Z, b u z = 0) (f : T →ₗ[ℚ] ℚ) :
    f (g.read u) = 0 := by
  rw [blind_read b g h, map_zero]

end DivisorProbe
