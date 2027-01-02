import DivisorProbeCompare

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {I A X Y : Type*} [AddCommGroup A]
    (tag : X → I) (r : X → Y) (u : X → A)

def markEdge (i j : I) (a : A) : Prop :=
  ∃ x y, tag x = i ∧ tag y = j ∧ r x = r y ∧ u x - u y = a

theorem compatible_values {f : I → A}
    (hf : ∀ i j a, markEdge tag r u i j a → f i - f j = a)
    (x y : X) (h : r x = r y) : u x - f (tag x) = u y - f (tag y) := by
  have t := hf _ _ _ ⟨x,y,rfl,rfl,h,rfl⟩
  calc
    _ = u x - u y - (f (tag x) - f (tag y)) + (u y - f (tag y)) := by abel
    _ = _ := by rw [t,sub_self,zero_add]

end DivisorProbe
