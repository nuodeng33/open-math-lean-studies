import DivisorProbeFinite

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

theorem test_in (W : Set V) (h : ∀ z ∈ Z, z ∈ span ℚ W)
    {u : U} (ht : ∃ q : Chart b Z ℚ, q.read u ≠ 0) :
    ∃ q : Chart b W ℚ, q.read u ≠ 0 := by
  obtain ⟨z,hz,he⟩ := (pencil_iff b).mp ht
  exact (pencil_iff b).mpr (from_span b ⟨z,h z hz,he⟩)

theorem same_tests {W : Set V} (h : span ℚ W = span ℚ Z) (u : U) :
    (∃ q : Chart b Z ℚ, q.read u ≠ 0) ↔
    (∃ q : Chart b W ℚ, q.read u ≠ 0) :=
  ⟨test_in b W (fun z hz => h.symm ▸ (show z ∈ span ℚ Z from subset_span hz)),
   test_in b Z (fun z hz => h ▸ (show z ∈ span ℚ W from subset_span hz))⟩

end DivisorProbe
