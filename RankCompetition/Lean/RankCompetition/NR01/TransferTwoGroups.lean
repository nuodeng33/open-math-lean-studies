module

public import RankCompetition.NR01.TransferGoldenPair
public import RankCompetition.NR01.TransferDirect

/-! Reduce an arbitrary partition with small blocks to two groups.
The choice of the block representing a given row can depend on the row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ} {S : Finset (Finset (Fin r))}

def SmallGroups (S : Finset (Finset (Fin r))) :=
  Partition S ∧ ∀ B ∈ S, 7*B.card ≤ 5*r

lemma SmallGroups.split (h : SmallGroups S) (hr : 0 < r) :
    ∃ B : Finset (Fin r), 7*B.card ≤ 5*r ∧ 7*Bᶜ.card ≤ 5*r ∧
      ∀ T ∈ S, T ⊆ B ∨ T ⊆ Bᶜ := by
  let w := fun U : Finset (Finset (Fin r)) => ∑ B ∈ U, B.card
  let K := S.powerset.filter fun U => 7*w U ≤ 5*r
  have hne : K.Nonempty := ⟨∅,by simp [K,w]⟩
  obtain ⟨U,hu,hm⟩ := K.exists_max_image w hne
  obtain ⟨hu,hw⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hu
  let B := U.biUnion id
  have he : B.card = w U := by
    unfold B w
    exact card_biUnion (fun _ hb _ hc hne => h.1.2 (hs hb) (hs hc) hne)
  have hj : ¬ univ ⊆ B := by
    intro h'
    have hh := card_le_card h'
    rw [card_univ,Fintype.card_fin] at hh
    omega
  obtain ⟨i,_,hi⟩ := not_subset.mp hj
  have hi' : i ∈ S.biUnion id := by rw [h.1.1];simp
  obtain ⟨T,ht,ht₀⟩ := mem_biUnion.mp hi'
  have ht' : T ∉ U := fun hu => hi (mem_biUnion.mpr ⟨_,hu,ht₀⟩)
  have hn : 0 < T.card := card_pos.mpr ⟨i,ht₀⟩
  have hl := hm {T} (mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ht),
    by simpa only [w,sum_singleton] using h.2 T ht⟩)
  rw [show w {T} = T.card by simp [w]] at hl
  have hd : 2*r ≤ 7*w U := by
    by_contra! hc
    have hi : w (insert T U) = T.card + w U := by unfold w; rw [sum_insert ht']
    have hv := hm (insert T U) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ht hs),by omega⟩)
    omega
  refine ⟨B,by omega,by rw [card_compl,Fintype.card_fin];omega,?_⟩
  intro D hD
  by_cases hu : D ∈ U
  · exact Or.inl (fun _ hi => mem_biUnion.mpr ⟨_,hu,hi⟩)
  right
  intro i hi
  apply mem_compl.mpr
  intro hi'
  obtain ⟨C,hC,hc⟩ := mem_biUnion.mp hi'
  exact disjoint_left.mp (h.1.2 hD (hs hC) (by rintro rfl;contradiction)) hi hc

end RankCompetition.NR01.Transfer
