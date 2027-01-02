import RootWindowOne

namespace RootWindow

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)}

def Two (H : Subgroup (Equiv.Perm α)) :=
  ∀ i j x y : α, i ≠ j → x ≠ y → ∃ σ ∈ H, σ i = x ∧ σ j = y

theorem every_swap (ht : Two G)
    {i j : α} (hne : i ≠ j) (h : Equiv.swap i j ∈ G)
    (x y : α) (hxy : x ≠ y) : Equiv.swap x y ∈ G := by
  obtain ⟨σ,hσ,rfl,rfl⟩ := ht i j x y hne hxy
  exact transfer_swap h σ hσ

end RootWindow
