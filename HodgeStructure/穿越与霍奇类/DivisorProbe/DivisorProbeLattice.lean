import DivisorProbeDescend

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U B : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup B] [Module ℚ B] (r : U →ₗ[ℚ] B) (l : U →ₗ[ℚ] ℚ)

theorem same_boundary (h : LinearMap.ker r ≤ LinearMap.ker l)
    {x y : U} (e : r x = r y) : l x = l y := by
  have k : x-y ∈ LinearMap.ker r := LinearMap.mem_ker.mpr
    (by rw [map_sub,e,sub_self])
  exact sub_eq_zero.mp ((map_sub l _ _).symm.trans (LinearMap.mem_ker.mp (h k)))

theorem lift_values (b : LinearMap.range r) : ∃ x, r x = b.val := b.property

end DivisorProbe
