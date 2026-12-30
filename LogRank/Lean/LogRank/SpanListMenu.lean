module

public import LogRank.SpanListAvoid

/-! After specifying all column maps, select an actual row basis.
Every ordered sublist works for all the maps and every binary word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SpanList

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}

variable [Fintype X] [Fintype Y] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [T2Space E]
  [FiniteDimensional ℝ E] [Fintype I]

theorem bases (hc : Stable f d a) (hr : 2 ≤ (bitMatrix f).rank)
    (u : I → Y → E) (hk : finrank ℝ E < k)
    (hs : k ≤ s) (hs' : s ≤ (bitMatrix f).rank)
    (ht : t ≤ (bitMatrix f).rank) (hi : Fintype.card I ≤ (bitMatrix f).rank^m)
    (ha : 28*k+12*t+5+m ≤ a) :
    (∀ i, (deep (u i) s).Nonempty) ∧
    ∃ l : Fin (bitMatrix f).rank ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      ∀ e : Fin t ↪ Fin (bitMatrix f).rank, ∀ i,
        Bracket.survives f (u i) s (Bracket.reserve (64*(bitMatrix f).rank) s t) (l ∘ e) := by
  have h (i : I) := Bracket.multiple (m:=2*t+m+1) hc hr (u i) hk hs hs' ht (by omega)
  exact ⟨fun i => (h i).1, simultaneously hc (by omega) hr ht hi _ fun i => (h i).2⟩

end LogRank.SpanList
