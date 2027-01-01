import TwinRowsFresh

namespace TwinRows

open Function Finset
open scoped Classical

variable {I V : Type*}

theorem split [Fintype I] [Fintype V] (f : I × Bool → V × Bool) (hf : Injective f) :
    ∃ a, ∀ b, Injective (useSlot f a b) := by
  obtain ⟨a,ha⟩ := split_all (enlarge f) (enlarge_involutive f hf).injective
  refine ⟨fun i => a (.inl i),?_⟩
  intro b i j h
  apply Sum.inl.inj (β := V)
  apply ha b
  exact congrArg (Sum.inr (α := I)) h

theorem cross (a : I → Bool) {i j : I} {b c : Bool}
    (h : (i,flip a b i) = (j,flip a c j)) : b = c ∧ i = j := by
  obtain ⟨rfl,h⟩ := Prod.mk.inj h
  cases b <;> cases c <;> simp_all [flip]

end TwinRows
