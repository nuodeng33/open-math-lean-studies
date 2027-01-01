import PivotGateCompute

namespace PivotGate

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}
variable {z : V}
variable {C : Type*} [Ring C]

structure Reduction (C : Type*) [Ring C] (P : Module.End K V) (A : Submodule K V) where
  sp : C → Module.End K V
  projected : ∀ x, P * sp x = sp x
  zero : sp 0 = 0
  unit : sp 1 = P
  add : ∀ x y, Boundary P A (sp (x+y) - (sp x + sp y))
  mul : ∀ x y, Boundary P A (sp (x*y) - sp x * sp y)

noncomputable def character (h : Missing P A z) (s : Reduction C P A) : C →+* K where
  toFun x := value h (s.sp x)
  map_zero' := by rw [s.zero,eval_null]
  map_one' := by rw [s.unit,eval_id]
  map_add' x y := (independent h (s.add x y)).trans (eval_add h _ _)
  map_mul' x y := (independent h (s.mul x y)).trans (eval_mul h _ _ (s.projected y))

end PivotGate
