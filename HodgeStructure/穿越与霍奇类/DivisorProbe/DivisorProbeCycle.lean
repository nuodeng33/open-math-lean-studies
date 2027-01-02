import DivisorProbePair

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}
variable {T : Type*} [AddCommGroup T] [Module ℚ T]
    (g : Chart b Z T) {u : U}

theorem from_span (h : ∃ z ∈ span ℚ Z, b u z ≠ 0) :
    ∃ z ∈ Z, b u z ≠ 0 := by
  obtain ⟨z,hz,he⟩ := h
  by_contra! hm
  exact he (LinearMap.mem_ker.mp (blind_span b hm hz))

theorem component (h : g.read u ≠ 0) :
    ∃ z ∈ Z, b u z ≠ 0 :=
  from_span b (make_pairing b g h)

end DivisorProbe
