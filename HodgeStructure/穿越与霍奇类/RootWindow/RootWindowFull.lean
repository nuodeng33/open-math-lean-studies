import RootWindowActual

namespace RootWindow

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] [Finite α]
    {A : Type*} [AddCommGroup A] {ι : Type*}

theorem expensive (I : Finset ι) (G : ι → Subgroup (Equiv.Perm α))
    (pull : ι → Set α → A) (F : ι → Set α)
    (nonempty : ∀ u ∈ I, (F u).Nonempty)
    (compatible : ∀ u ∈ I, ∀ σ ∈ G u, ∀ x ∈ F u, σ x ∈ F u)
    (hzero : ∀ u ∈ I, pull u Set.univ = 0)
    (price : ι → ℕ) (D : ℕ)
    (small : ∀ u ∈ I, price u ≤ D →
      Two (G u) ∧ ∃ i j, i ≠ j ∧ Equiv.swap i j ∈ G u)
    (realized : (∑ u ∈ I, pull u (F u)) ≠ 0) : ∃ u ∈ I, D < price u := by
  by_contra! h
  apply realized
  apply sum_eq_zero
  intro u hu
  obtain ⟨ht,i,j,hne,hs⟩ := small u hu (h u hu)
  exact no_marked_cost (pull u) (hzero u hu) ht hne hs _ (compatible u hu) (nonempty u hu)

end RootWindow
