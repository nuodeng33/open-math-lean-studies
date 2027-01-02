import DivisorProbeHyper

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}
variable {T : Type*} [AddCommGroup T] [Module ℚ T]
    (g : Chart b Z T) {u : U}

theorem make_pairing (h : g.read u ≠ 0) :
    ∃ z ∈ span ℚ Z, b u z ≠ 0 := by
  by_cases h₀ : g.line (g.read u) = 0
  · obtain ⟨hm,hn⟩ := primitive_paid b g h h₀
    exact ⟨_,hm,hn.ne⟩
  · exact ⟨_,ample_paid b g h₀⟩

end DivisorProbe
