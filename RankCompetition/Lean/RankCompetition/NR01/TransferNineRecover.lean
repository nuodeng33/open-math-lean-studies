module

public import RankCompetition.NR01.TransferNineCrown
public import RankCompetition.NR01.TransferNineProject

/-! Recover the full integer encoding of a family from
the selected members of one list of twenty triples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {V : Family} {L : List ℕ}

theorem Regular.recover (h : Regular V) (hL : L.Nodup)
    (he : L.toFinset = (tops V).image code) : word V = columns L := by
  have hx (j : ℕ) (hj : ¬∃ S : Pattern, S.card = 4 ∧ index S = j) :
      (columns L).testBit j ≠ true := by
    rw [Ne,test_columns L hL,he]
    have hh : ((tops V).image code).filter (fun t => (crown t).testBit j = true) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨ht,hu⟩ := mem_filter.mp ht
      obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,hj'⟩ := (test_crown _ _).mp hu
      exact hj ⟨insert i T,by rw [card_insert_of_notMem hi,h.top_three hT],hj'⟩
    simp [hh]
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  by_cases hj : ∃ S : Pattern, S.card = 4 ∧ index S = j
  · obtain ⟨S,hs,rfl⟩ := hj
    rw [test_word,test_columns L hL,he,← h.top_parity hs]
    have hm : ((tops V).image code).filter (fun t => (crown t).testBit (index S) = true) =
        (below (tops V) S).image code := by
      ext t
      constructor
      · intro ht
        obtain ⟨ht,hu⟩ := mem_filter.mp ht
        obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
        exact mem_image.mpr ⟨T,mem_filter.mpr ⟨hT,(crown_hit (h.top_three hT) hs).mp hu⟩,rfl⟩
      intro ht
      obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
      obtain ⟨hT,hs'⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨mem_image_of_mem _ hT,(crown_hit (h.top_three hT) hs).mpr hs'⟩
    rw [hm,card_image_of_injective _ code_inj]
  rw [word_spec]
  exact iff_of_false (fun ⟨S,hS,he⟩ => hj ⟨S,h.four _ hS,he⟩) (hx j hj)

def Ranked (V : Family) := ∀ i, (usingLabel V i).card ≤ (usingLabel V 8).card

theorem Regular.large (h : Regular V) (hr : Ranked V) : 4*V.card ≤ 9*(usingLabel V 8).card := by
  have hh : ∑ i : Label, (usingLabel V i).card ≤ ∑ _i : Label, (usingLabel V 8).card :=
    sum_le_sum (fun i _ => hr i)
  have hu (S : Pattern) (hs : S ∈ V) :
      ∑ i : Label, (if i ∈ S then 1 else 0) = 4 := by
    rw [← card_filter,show univ.filter (fun i => i ∈ S) = S by ext;simp,h.four _ hs]
  simp only [usingLabel,card_filter] at hh
  rw [sum_comm,sum_congr rfl hu,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,← card_filter] at hh
  unfold usingLabel
  omega

end RankCompetition.NR01.Odd.Nine
