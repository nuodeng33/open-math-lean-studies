import SpecialFiberMaps

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {R : Type*} [Ring R]
variable (c : Extension R A)

theorem act_add (x y : R) : act c (x+y) = act c x + act c y := by
  apply mk_ext
  intro z
  rw [on_mk,LinearMap.add_apply,on_mk,on_mk,equal_read (c.add x y),LinearMap.add_apply,map_add]

theorem act_mul (x y : R) : act c (x*y) = act c x * act c y := by
  apply mk_ext
  intro z
  rw [on_mk,mul_apply_eq_comp,on_mk,on_mk,equal_read (c.mul x y),mul_apply_eq_comp]

theorem act_zero : act c 0 = 0 := by
  have h := act_add c 0 0
  rw [zero_add] at h
  apply add_left_cancel (a := act c 0)
  rw [add_zero]
  exact h.symm

noncomputable def reduction : R →+* Module.End K (V ⧸ A) where
  toFun := act c
  map_one' := act_one c
  map_mul' := act_mul c
  map_zero' := act_zero c
  map_add' := act_add c

end SpecialFiber
