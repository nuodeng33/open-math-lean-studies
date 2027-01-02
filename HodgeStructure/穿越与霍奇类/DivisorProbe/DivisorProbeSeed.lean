import DivisorProbeLine

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {I A : Type*} [AddCommGroup A] {E : I → I → A → Prop}

theorem unique_weight (h : ∀ i a, Walk E i i a → a = 0)
    {i j a b} (g : Walk E i j a) (k : Walk E i j b) : a = b := by
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h _ _ (g.pair k.flip))

def reach (E : I → I → A → Prop) (i : I) := {j | ∃ w, Walk E i j w}

theorem reach_eq {i j a} (h : Walk E i j a) :
    reach E i = reach E j := by
  ext k
  constructor
  · rintro ⟨w,g⟩
    exact ⟨_,h.flip.pair g⟩
  · rintro ⟨w,g⟩
    exact ⟨_,h.pair g⟩

end DivisorProbe
