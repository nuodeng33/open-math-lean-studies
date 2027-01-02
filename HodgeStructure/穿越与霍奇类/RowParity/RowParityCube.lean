import RowParityGrid

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem cube (h : Critical f u s) (hc : u.card = 2 ^ s.card) :
    (∀ j ∈ s, (u.image (fun x => f x j)).card = 2) ∧
    ∀ a : κ → B, (∀ j ∈ s, ∃ x ∈ u, f x j = a j) →
      ∃! x, x ∈ u ∧ Agrees f s x a := by
  refine ⟨fun _ hj => two_values h hc hj,fun a ha => ?_⟩
  obtain ⟨x,hx,he⟩ := assemble h hc a Subset.rfl ha
  refine ⟨x,⟨hx,he⟩,fun z hz => no_duplicate h hc hx hz.1 ?_⟩
  exact fun j hj => (hz.2 j hj).trans (he j hj).symm

theorem sharp_test :
    (Paired f u s ↔ ∀ t ⊆ s, t.card ≤ Nat.log 2 u.card → Paired f u t) ∧
    (∀ n, Even n → 2 ≤ n →
      ∃ (α : Type) (_inst : Fintype α) (g : α → Fin (Nat.log 2 n) → Bool),
        Fintype.card α = n ∧ Critical g univ univ ∧
        ∀ t, Paired g univ t ↔ t.card < Nat.log 2 n) :=
  ⟨pair_test,fun _ he hl => sharp_log he hl⟩

end RowParity
