import DivisorProbeEdge

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {I A : Type*} [AddCommGroup A] {E : I → I → A → Prop}

theorem integrate_walk (h : ∀ i a, Walk E i i a → a = 0) :
    ∃ f : I → A, ∀ i j a, E i j a → f i - f j = a := by
  obtain ⟨r,hr,hc⟩ := centres E
  choose f hf using hr
  refine ⟨f,?_⟩
  intro i j a ha
  have he := hc _ _ _ (Walk.link ha)
  have hj := hf j
  rw [← he] at hj
  exact sub_eq_iff_eq_add.mpr (unique_weight h (hf i) ((Walk.link ha).pair hj))

end DivisorProbe
