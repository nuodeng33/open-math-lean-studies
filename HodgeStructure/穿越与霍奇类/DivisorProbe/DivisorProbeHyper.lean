import DivisorProbeForm

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}
variable {T : Type*} [AddCommGroup T] [Module ℚ T]
    (g : Chart b Z T) {u : U}

theorem ample_paid (h : g.line (g.read u) ≠ 0) :
    g.ample ∈ span ℚ Z ∧ b u g.ample ≠ 0 :=
  ⟨g.ample_lives,(g.degree u).trans_ne h⟩

theorem primitive_paid (hu : g.read u ≠ 0) (h : g.line (g.read u) = 0) :
    g.take (g.read u) ∈ span ℚ Z ∧ b u (g.take (g.read u)) < 0 := by
  rw [g.product]
  exact ⟨g.take_lives _,g.index _ hu h⟩

end DivisorProbe
