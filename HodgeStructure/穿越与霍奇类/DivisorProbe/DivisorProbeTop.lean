import DivisorProbeOnAll

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

theorem separate (h : span ℚ Z ≠ ⊤) :
    ∃ u : U, u ≠ 0 ∧ ∀ z ∈ Z, b u z = 0 := by
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (show span ℚ Z < ⊤ from lt_top_iff_ne_top.mpr h) inferInstance
  obtain ⟨u,rfl⟩ := b.surjective f
  refine ⟨u,b.map_ne_zero_iff.mp hf,fun z hz => ?_⟩
  have t : b u z ∈ Submodule.map (b u) (span ℚ Z) :=
    Submodule.mem_map.mpr ⟨z,subset_span hz,rfl⟩
  rw [he] at t
  exact (mem_bot ℚ).mp t

theorem fill (h : ∀ u : U, u ≠ 0 → ∃ z ∈ Z, b u z ≠ 0) :
    span ℚ Z = ⊤ := by
  by_contra hs
  obtain ⟨u,hu,he⟩ := separate b hs
  obtain ⟨z,hz,hg⟩ := h u hu
  exact hg (he z hz)

end DivisorProbe
