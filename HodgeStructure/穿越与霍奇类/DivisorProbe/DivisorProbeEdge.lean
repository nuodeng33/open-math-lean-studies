import DivisorProbeSeed

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {I A : Type*} [AddCommGroup A] {E : I → I → A → Prop}

theorem centres (E : I → I → A → Prop) :
    ∃ r : I → I, (∀ i, ∃ a, Walk E i (r i) a) ∧
       ∀ i j a, Walk E i j a → r i = r j := by
  let V : I → {S : Set I // S.Nonempty} :=
    fun i => ⟨reach E i,⟨i,0,Walk.stop _⟩⟩
  let q : {S : Set I // S.Nonempty} → I := fun S => Classical.choose S.property
  refine ⟨fun i => q (V i),fun i => Classical.choose_spec (V i).property,?_⟩
  intro i j a h
  exact congrArg q (Subtype.ext (reach_eq h))

end DivisorProbe
