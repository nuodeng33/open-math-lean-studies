import RowParitySize

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem minimal_bad (h : ¬Good f u s) : ∃ t ⊆ s, Critical f u t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ht : ∀ t, t ⊂ s → Good f u t
    · exact ⟨s,Subset.rfl,h,ht⟩
    push Not at ht
    obtain ⟨t,hts,he⟩ := ht
    obtain ⟨v,hvt,hv⟩ := ih _ hts he
    exact ⟨v,Finset.Subset.trans hvt hts.1,hv⟩

theorem small_obstruction (h : ¬Good f u s) :
    ∃ t ⊆ s, ¬Good f u t ∧ t.card ≤ Nat.log 2 u.card := by
  obtain ⟨t,ht,hc⟩ := minimal_bad h
  exact ⟨t,ht,hc.1,Nat.le_log_of_pow_le (by decide) (size hc)⟩

theorem pair_test :
    Paired f u s ↔ ∀ t ⊆ s, t.card ≤ Nat.log 2 u.card → Paired f u t := by
  refine ⟨fun h _ ht _ => paired_subset h ht,fun h => ?_⟩
  apply good_iff_paired.mp
  by_contra he
  obtain ⟨t,ht,hne,hs⟩ := small_obstruction he
  exact hne (good_iff_paired.mpr (h t ht hs))

end RowParity
