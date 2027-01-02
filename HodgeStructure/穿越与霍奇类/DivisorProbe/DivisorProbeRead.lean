import DivisorProbeReplace

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (b : U ≃ₗ[ℚ] Module.Dual ℚ V)
    {Z : Set V}

noncomputable def pencil (z : V) (hz : z ∈ Z) : Chart b Z ℚ where
  read := (Module.Dual.eval ℚ V z).comp b.toLinearMap
  ample := z
  take := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight z
  line := LinearMap.id
  form := LinearMap.mul ℚ ℚ
  index t ht h := False.elim (ht h)
  ample_lives := subset_span hz
  take_lives t := (span ℚ Z).smul_mem t (subset_span hz)
  degree _ := rfl
  product u t := by
    change b u (t • z) = (b u z) * t
    rw [map_smul,smul_eq_mul,mul_comm]

theorem pencil_eval (z : V) (hz : z ∈ Z) (u : U) :
    (pencil b z hz).read u = b u z := rfl

end DivisorProbe
