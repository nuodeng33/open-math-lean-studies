import PivotGateBad

namespace PivotGate

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}
variable {z : V} {C : Type*} [Ring C]

theorem residue (h : Missing P A z) (s : Reduction C P A) :
    ∃ φ : C →+* K, (∀ x, φ x = value h (s.sp x)) ∧
      (∀ x, Boundary P A (s.sp x) → φ x = 0) := by
  refine ⟨{
    toFun := fun x => value h (s.sp x)
    map_one' := by rw [s.unit,eval_id]
    map_zero' := by rw [s.zero,eval_null]
    map_add' := fun x y => (independent h (s.add x y)).trans (eval_add h _ _)
    map_mul' := fun x y => (independent h (s.mul x y)).trans (eval_mul h _ _ (s.projected y))
  },fun _ => rfl,fun _ he => annihilate h s he⟩

end PivotGate
