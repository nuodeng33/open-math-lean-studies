import PivotGateCharacter

namespace PivotGate

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}
variable {z : V}

theorem eval_add (h : Missing P A z) (a b : Module.End K V) :
    value h (a+b) = value h a + value h b := by
  apply identified
  rw [LinearMap.add_apply,map_add,reading h,reading h,add_smul]

theorem eval_mul (h : Missing P A z) (a b : Module.End K V) (hb : P*b=b) :
    value h (a*b) = value h a * value h b := by
  have hh : b z = value h b • z := by
    have h' := reading h b
    rw [← mul_apply_eq_comp P b,hb] at h'
    exact h'
  apply identified
  rw [mul_apply_eq_comp,hh,map_smul,map_smul,reading h,mul_comm,mul_smul]

theorem eval_id (h : Missing P A z) : value h P = 1 := by
  apply identified
  rw [h.fixed,h.fixed,one_smul]

theorem eval_null (h : Missing P A z) : value h 0 = 0 := by
  apply identified
  rw [LinearMap.zero_apply,map_zero,zero_smul]

end PivotGate
