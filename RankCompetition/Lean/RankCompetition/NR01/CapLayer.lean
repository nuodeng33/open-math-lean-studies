module

public import RankCompetition.NR01.CapBlock

/-!
Use the active five-element subsets of one six-set to identify all members and all common directions of that packet.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt code_insert)

variable {A H : Family} {U L X Y : Face} {i k : Label}
    {bs : List Chunk} {p w t : ℕ}

def members (U L : Face) : Family := L.image (fun i => U.erase i)

theorem layer_spec (b : BitRow bs w t) (hu : U.card = 6) :
    hit t (layer p bs (code U) (code L)) ↔
      ∀ i ∈ U, U.erase i ∈ maskSets p w ↔ i ∈ L := by
  rw [layer,pos_all b.active]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have he : (U.erase i).card = 5 := by rw [card_erase_of_mem hi,hu]
  rw [← omit_at hi]
  by_cases h : i ∈ L
  · rw [ite_eq_left ((test_code _ _).mpr h),see_iff b p he]
    simp [h]
  rw [ite_eq_right (mt (test_code _ _).mp h),hit_minus b.active,see_iff b p he]
  simp [h]

theorem members_card (h : L ⊆ U) : (members U L).card = L.card := by
  apply card_image_of_injOn
  intro i hi j hj he
  by_contra hn
  have hv : i ∈ U.erase j := mem_erase.mpr ⟨hn,h hi⟩
  change U.erase i = U.erase j at he
  rw [← he] at hv
  exact notMem_erase _ _ hv

theorem block_exact (ha : Frame A) (h : L ⊆ U) (hu : U.card = 6)
    (hc : ∀ i ∈ U, U.erase i ∈ A ↔ i ∈ L) :
    block A U = members U L := by
  ext X
  rw [block,members,mem_filter,mem_image]
  constructor
  · rintro ⟨hx,hs⟩
    obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show X.card < U.card by rw [ha.complete X hx,hu]; decide)
    have he : U.erase i = X := by
      symm
      apply eq_of_subset_of_card_le
      · intro j hj
        exact mem_erase.mpr ⟨fun e => hn (e ▸ hj),hs hj⟩
      rw [card_erase_of_mem hi,hu,ha.complete _ hx]
    exact ⟨i,(hc i hi).mp (he.symm ▸ hx),he⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨(hc i (h hi)).mpr hi,erase_subset _ _⟩

theorem common (hb : block A U = members U L) : transverse A U = U \ L := by
  ext k
  rw [transverse,mem_filter,hb,mem_sdiff]
  refine and_congr_right fun hk => ?_
  constructor
  · intro h hl
    exact notMem_erase _ _ (h _ (mem_image_of_mem _ hl))
  intro hl X hX
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
  exact mem_erase.mpr ⟨fun h => hl (h.symm ▸ hi),hk⟩

end RankCompetition.NR01.Odd.Ten.Verify
