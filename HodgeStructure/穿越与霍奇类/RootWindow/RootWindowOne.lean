import RootWindowCount

namespace RootWindow

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)}

theorem transfer_swap {i j : α} (h : Equiv.swap i j ∈ G)
    (σ : Equiv.Perm α) (hσ : σ ∈ G) : Equiv.swap (σ i) (σ j) ∈ G := by
  have h' := G.mul_mem hσ h
  rw [swap_commute] at h'
  simpa only [mul_inv_cancel_right] using G.mul_mem h' (G.inv_mem hσ)

end RootWindow
