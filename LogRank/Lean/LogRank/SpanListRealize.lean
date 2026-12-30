module

public import LogRank.SpanListSupply
public import LogRank.SpanListPack

/-! One actual row basis for all specified maps, every ordered
sublist and every word. Each central point admits many disjoint
representations on the original columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SpanList

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}


variable [Fintype X] [Fintype Y]

def exhibits (f : X → Y → Bool) (k : ℕ) :=
  let r := (bitMatrix f).rank
  5+41*k ≤ r ∧
  ∀ (I E : Type) [Fintype I] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E], (Fintype.card I ≤ r^k) → finrank ℝ E < k →
    ∀ u : I → Y → E, (∀ i, (deep (u i) r).Nonempty) ∧
    ∃ l : Fin r ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      ∀ e : Fin k ↪ Fin r, ∀ i, ∀ w : Fin k → Bool, ∀ c ∈ deep (u i) r,
      ∃ A : Fin (copies r k) → Finset Y, (∀ j,
        A j ⊆ Bracket.fiber f univ (l ∘ e) w ∧
        (A j).card ≤ k ∧ Represents (u i) c (A j) k) ∧
        ∀ i j, i ≠ j → Disjoint (A i) (A j)

theorem exhibits_of_stable (hc : Stable f d (5+41*k)) (hr : 2 ≤ (bitMatrix f).rank) :
    exhibits f k := by
  have hm := stable_size hc hr
  refine ⟨hm,?_⟩
  intro I E _ _ _ _ _ _ _ _ _ hi he u
  let r := (bitMatrix f).rank
  have hk : k ≤ r := by unfold r; omega
  obtain ⟨h₀,l,h₁,h₂⟩ := bases hc hr u he hk le_rfl hk hi (by omega)
  refine ⟨h₀,l,h₁,fun e i w c h => pack he ?_⟩
  intro D hd
  refine (h₂ e i) w D ?_ h
  exact (Nat.mul_le_mul_left _ hd.le).trans_lt ((capacity hr hk le_rfl).trans_le (supply hc))

theorem alternative (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) (k : ℕ) :
    detCommComplexity f ≤ cutoff r (5+41*k) ∨
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y),
      let g := fun i j => f (l i) (e j)
      (commMatrix g).rank ≤ r ∧ exhibits g k ∧ exhibits (Function.swap g) k := by
  by_cases hd : detCommComplexity f ≤ cutoff r (5+41*k)
  · exact .inl hd
  obtain ⟨I,J,iI,iJ,l,e,h,h₀,h₁,_,_⟩ := small hr (lt_of_not_ge hd)
  exact .inr ⟨I,J,iI,iJ,l,e,h₁,exhibits_of_stable h h₀,
    exhibits_of_stable h.swap (by rwa [swap_rank])⟩

end LogRank.SpanList
