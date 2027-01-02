import RootWindowPair

namespace RootWindow

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)}

theorem no_marked_cost [Finite α] {A : Type*} [AddCommGroup A]
    (pull : Set α → A) (hzero : pull Set.univ = 0)
    (ht : Two G) {i j : α} (hne : i ≠ j) (h : Equiv.swap i j ∈ G)
    (F : Set α) (hinv : ∀ σ ∈ G, ∀ x ∈ F, σ x ∈ F)
    (he : F.Nonempty) : pull F = 0 := by
  rw [cannot_separate ht hne h F hinv he,hzero]

end RootWindow
