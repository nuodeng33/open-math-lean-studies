import SpecialFiberAction

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {R : Type*} [Ring R]
variable (c : Extension R A)

theorem compute (x : R) (z : V) : reduction c x (A.mkQ z) = A.mkQ (c.rep x z) := rfl

theorem on_small (x : R) (hx : Small A (c.rep x)) : reduction c x = 0 := by
  apply mk_ext
  intro z
  rw [compute,LinearMap.zero_apply]
  exact (Submodule.Quotient.mk_eq_zero A).mpr (hx z)

theorem unchanged {c c' : Extension R A} {x : R} (h : Small A (c.rep x - c'.rep x)) :
    reduction c x = reduction c' x := by
  apply mk_ext
  intro z
  rw [compute,compute,equal_read h]

theorem equal_on_small (x : R) (t : Module.End K V) (h : Small A (c.rep x - t)) (z : V) :
    reduction c x (A.mkQ z) = A.mkQ (t z) := equal_read h z

theorem recover_source (x : R) (t : Module.End K V) (h : Small A (c.rep x - t))
    (hr : reduction c x = 0) : Small A t := by
  intro z
  have hzero := equal_on_small c x t h z
  rw [hr,LinearMap.zero_apply] at hzero
  exact (Submodule.Quotient.mk_eq_zero A).mp hzero.symm

end SpecialFiber
