import DivisorProbeChain

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {I A : Type*} [AddCommGroup A] {E : I → I → A → Prop}

theorem no_period :
    (∃ f : I → A, ∀ i j a, E i j a → f i - f j = a) ↔
      ∀ i a, Walk E i i a → a = 0 := by
  refine ⟨?_,integrate_walk⟩
  rintro ⟨f,hf⟩ i a ha
  exact (telescopes hf ha).symm.trans (sub_self _)

end DivisorProbe
