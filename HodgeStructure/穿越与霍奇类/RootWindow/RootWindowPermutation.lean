import RootWindowChoice

namespace RootWindow

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)}

theorem large [Finite α] (ht : Two G)
    {i j : α} (hne : i ≠ j) (h : Equiv.swap i j ∈ G) : G = ⊤ :=
  all_perms (every_swap ht hne h)

end RootWindow
