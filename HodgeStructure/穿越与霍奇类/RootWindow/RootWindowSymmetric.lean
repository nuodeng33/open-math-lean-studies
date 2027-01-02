import RootWindowPermutation

namespace RootWindow

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)}

theorem cannot_separate [Finite α] (ht : Two G)
    {i j : α} (hne : i ≠ j) (h : Equiv.swap i j ∈ G)
    (F : Set α) (hinv : ∀ σ ∈ G, ∀ x ∈ F, σ x ∈ F)
    (he : F.Nonempty) : F = Set.univ := by
  obtain ⟨x,hx⟩ := he
  refine Set.eq_univ_of_forall (fun y => ?_)
  have hg : Equiv.swap x y ∈ G := by rw [large ht hne h]; exact Subgroup.mem_top _
  simpa only [Equiv.swap_apply_left] using hinv (Equiv.swap x y) hg x hx

end RootWindow
