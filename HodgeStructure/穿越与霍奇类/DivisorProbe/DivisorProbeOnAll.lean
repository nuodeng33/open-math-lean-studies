import DivisorProbeRead

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

theorem pencil_iff {u : U} :
    (∃ g : Chart b Z ℚ, g.read u ≠ 0) ↔ ∃ z ∈ Z, b u z ≠ 0 := by
  constructor
  · rintro ⟨g,h⟩
    exact component b g h
  · rintro ⟨z,hz,h⟩
    exact ⟨pencil b z hz,by rwa [pencil_eval]⟩

theorem any_to_pencil {T : Type*} [AddCommGroup T] [Module ℚ T]
    {u : U} (g : Chart b Z T) (h : g.read u ≠ 0) :
    ∃ q : Chart b Z ℚ, q.read u ≠ 0 :=
  (pencil_iff b).mpr (component b g h)

end DivisorProbe
