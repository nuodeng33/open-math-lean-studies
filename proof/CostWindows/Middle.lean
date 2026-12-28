module

public import CostWindows.Barrier

@[expose] public section
namespace MultiplicationBudget.CostWindows
open ReverseBounds StableProfiles CostFlatness CostTransport Finset MeasureTheory Filter
noncomputable section

variable {P : Sample} {i j m n d : ℕ} {A : Set ℝ} {K : ℝ}

def window (s : Finset ℕ) (i j : ℕ) := s.filter fun k => i ≤ k ∧ k < j

/-- Loss at two cuts is paid once per excluded earlier pivot, even
when the two cuts have the same rank threshold. -/
theorem middle (area : Supports P P.s A) (lower : Barrier P i m d)
    (upper : Barrier P j n d) (kpos : 0 ≤ K) :
    ∃ Y ⊆ window P.s i j, (window P.s i j).card ≤ Y.card+2*d ∧
      let B := A ∩ Set.Ioc (level m) (level n)
      Supports P Y B ∧ amount P Y B K ≤ amount P P.s A K + 4*K*d := by
  let B := A ∩ Set.Ioc (level m) (level n)
  let L := exceptions P i m ∪ exceptions P j n
  let T := P.s \ L
  let Y := window T i j
  let X := T \ Y
  have few : L.card ≤ 2*d :=
    (card_union_le ..).trans (by have := lower.few; have := upper.few;omega)
  have sub : Y ⊆ T := filter_subset ..
  have kept : T ⊆ P.s := sdiff_subset
  have original : Y ⊆ window P.s i j := filter_subset_filter _ kept
  have rem : window P.s i j ⊆ Y ∪ L := by
    intro k hk
    obtain ⟨hin,fit⟩ := mem_filter.mp hk
    by_cases bad : k ∈ L
    · exact mem_union_right _ bad
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hin,bad⟩,fit⟩)
  have size := (card_le_card rem).trans ((card_union_le ..).trans (Nat.add_le_add_left few _))
  have meas : MeasurableSet B := area.measurable.inter measurableSet_Ioc
  refine ⟨Y,original,size,⟨meas,ne_top_of_le_ne_top area.finite
    (measure_mono Set.inter_subset_left),?_⟩,?_⟩
  · intro k hk t hne
    obtain ⟨ht,hi,hj⟩ := mem_filter.mp hk
    have h := kept ht
    have no := (mem_sdiff.mp ht).2
    exact ⟨area.contains _ h _ hne,lower.later h hi hne,
      earlier h hj (fun ex => no (mem_union_right _ ex)) hne⟩
  have far (k) (hk : k ∈ X) (t : ℝ) (ne : (P.g k).ρ t ≠ 0) : t ∉ B := by
    obtain ⟨ht,no⟩ := mem_sdiff.mp hk
    have h := kept ht
    intro both
    rcases lt_or_ge k i with a|a
    · exact both.2.1.not_ge (earlier h a
        (fun ex => (mem_sdiff.mp ht).2 (mem_union_left _ ex)) ne)
    have last : j ≤ k := le_of_not_gt fun hj => no (mem_filter.mpr ⟨ht,a,hj⟩)
    exact both.2.2.not_gt (upper.later h last ne)
  have drop : P.s \ (X ∪ Y) ⊆ L := by
    intro k hk
    obtain ⟨mem,no⟩ := mem_sdiff.mp hk
    by_contra absent
    exact no (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem,absent⟩,
      fun hy => no (mem_union_right X hy)⟩))
  have le := split area Set.inter_subset_left meas (sdiff_subset.trans kept)
    (sub.trans kept) sdiff_disjoint far K
  have count : ((P.s \ (X ∪ Y)).card:ℝ) ≤ 2*d := by exact_mod_cast (card_le_card drop).trans few
  exact le.trans (by linarith only [mul_le_mul_of_nonneg_left count kpos])

end
end MultiplicationBudget.CostWindows
