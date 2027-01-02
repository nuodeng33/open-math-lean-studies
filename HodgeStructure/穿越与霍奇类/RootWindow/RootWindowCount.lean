import RootWindowBind

namespace RootWindow

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)}

theorem swap_commute (σ : Equiv.Perm α) (i j : α) :
    σ * Equiv.swap i j = Equiv.swap (σ i) (σ j) * σ := by
  ext x
  simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_def,σ.injective.eq_iff]
  split_ifs <;> rfl

end RootWindow
