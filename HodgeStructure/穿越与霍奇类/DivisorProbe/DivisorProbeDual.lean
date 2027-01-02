import DivisorProbeTop

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

theorem full_iff :
    (∀ u : U, u ≠ 0 → ∃ c : Chart b Z ℚ, c.read u ≠ 0) ↔
        span ℚ Z = ⊤ := by
  constructor
  · exact fun h => fill b (fun u hu => (pencil_iff b).mp (h u hu))
  · intro h u hu
    rw [pencil_iff]
    by_contra! e
    have t := blind_span b e
    rw [h] at t
    apply (b.map_ne_zero_iff.mpr hu)
    apply LinearMap.ext
    intro v
    exact LinearMap.mem_ker.mp (t (Submodule.mem_top))

end DivisorProbe
