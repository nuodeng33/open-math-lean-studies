import RootWindowSymmetric

namespace RootWindow

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)}

theorem no_invariant_choice [Finite α] (ht : Two G)
    {i j : α} (hne : i ≠ j) (h : Equiv.swap i j ∈ G) (x : α) :
    ∃ σ ∈ G, σ x ≠ x := by
  by_contra! hf
  have t : ({x} : Set α) = Set.univ := by
    apply cannot_separate ht hne h _ _ (Set.singleton_nonempty _)
    rintro σ hσ a (rfl : a = x)
    exact Set.mem_singleton_iff.mpr (hf σ hσ)
  have aux : ∀ y : α, y = x := fun y => Set.mem_singleton_iff.mp
    (show y ∈ ({x} : Set α) from by rw [t]; trivial)
  exact hne ((aux i).trans (aux j).symm)

end RootWindow
