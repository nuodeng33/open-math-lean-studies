import RootWindowTwo

namespace RootWindow

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)}

theorem all_perms [Finite α]
    (h : ∀ x y : α, x ≠ y → Equiv.swap x y ∈ G) : G = ⊤ := by
  apply (Subgroup.eq_top_iff' G).mpr
  intro f
  induction f using Equiv.Perm.swap_induction_on with
  | one => exact G.one_mem
  | swap_mul f x y hxy ih => exact G.mul_mem (h x y hxy) ih

end RootWindow
