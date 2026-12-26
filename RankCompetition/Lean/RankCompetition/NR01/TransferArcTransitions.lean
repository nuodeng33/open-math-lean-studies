module

public import RankCompetition.NR01.TransferArcSitesCount

/-! Every support entry newly present at the next vertex
uses a slot unavailable for the singleton-cell count. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc
open Diagonals

variable {n r : ℕ} {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}

lemma support_step (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k j, 0 ≤ V k j)
    (he : ∀ i j, slack n i j = ∑ k, U i k * V k j)
    {i j : Fin n} (hi : incident i j) :
    (support U V i).card + (colSupp V j \ colSupp V i).card ≤ r := by
  have hd : Disjoint (support U V i) (colSupp V j \ colSupp V i) := by
    apply disjoint_left.mpr
    intro k hk ht
    obtain ⟨hj,hi'⟩ := mem_sdiff.mp ht
    have hz := le_antisymm ((contribution hu hv he k i j).trans_eq
      ((zero_iff hn i j).mpr hi)) (mul_nonneg (hu _ _) (hv _ _))
    have hu' := (mul_eq_zero.mp hz).resolve_right (mem_filter.mp hj).2
    exact hi' (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.resolve_left (not_not.mpr hu')⟩)
  rw [← card_union_of_disjoint hd]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem transitions (ho : Odd n) (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k j, 0 ≤ V k j)
    (he : ∀ i j, slack n i j = ∑ k, U i k * V k j)
    (f : Fin n → Fin n) (hi : ∀ i, incident i (f i)) :
    (singles U V).card + ∑ i, (colSupp V (f i) \ colSupp V i).card ≤ n*r := by
  apply (Nat.add_le_add_right (support_bound ho hn hu hv he) _).trans
  rw [← sum_add_distrib]
  have hs := sum_le_sum (s := univ) (fun i _ => support_step hn hu hv he (hi i))
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hs

theorem singleton_bound (ho : Odd n) (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k j, 0 ≤ V k j)
    (he : ∀ i j, slack n i j = ∑ k, U i k * V k j) :
    (singles U V).card + n ≤ n*r := by
  have h (i : Fin n) : ∃ j, incident i j ∧ j ≠ i := by
    by_cases hh : i.val+1 < n
    · exact ⟨⟨i.val+1,hh⟩,Or.inr (Or.inl rfl),by simp only [Ne,Fin.ext_iff];omega⟩
    exact ⟨⟨0,by omega⟩,Or.inr (Or.inr ⟨by omega,rfl⟩),by simp only [Ne,Fin.ext_iff];omega⟩
  choose f hf hne using h
  have h₁ (i) : 1 ≤ (colSupp V (f i) \ colSupp V i).card := by
    obtain ⟨k,hk,hk'⟩ := not_subset.mp
      (show ¬colSupp V (f i) ⊆ colSupp V i from
        fun h => hne i (support_separation hn hu hv he h))
    exact card_pos.mpr ⟨k,mem_sdiff.mpr ⟨hk,hk'⟩⟩
  have hd := (Nat.add_le_add_left (sum_le_sum (s := univ) fun i _ => h₁ i)
    (singles U V).card).trans (transitions ho hn hu hv he f hf)
  simpa using hd

end RankCompetition.NR01.Transfer.Arc
