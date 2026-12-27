module

public import RankCompetition.NR01.TransferTenFamilies

/-! Every four-label incidence in a generic bounded five-dimensional
slice is shared by exactly two active sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] [DecidableEq I] {U : Submodule ℝ (I → ℝ)} {c : I → ℝ}

def hits (A : Collection I) (S : Finset I) : Collection I :=
  A.filter (fun X => S ⊆ X)

def lower (A : Collection I) (k : ℕ) : Collection I :=
  A.biUnion fun X => X.powersetCard k

def rim (A : Collection I) : Collection I :=
  (lower A 4).filter fun T => (hits A T).card = 1

variable {A B : Collection I} {S X : Finset I} {k : ℕ}

omit [Fintype I] in
@[simp] lemma mem_hits : X ∈ hits A S ↔ X ∈ A ∧ S ⊆ X := mem_filter

omit [Fintype I] in
@[simp] lemma mem_lower : S ∈ lower A k ↔ S.card = k ∧ ∃ X ∈ A, S ⊆ X := by
  simp only [lower,mem_biUnion,mem_powersetCard]
  exact ⟨fun ⟨x,hx,h,hk⟩ => ⟨hk,x,hx,h⟩,fun ⟨hk,x,hx,h⟩ => ⟨x,hx,h,hk⟩⟩

omit [Fintype I] in
lemma lower_pos : S ∈ lower A k ↔ S.card = k ∧ 0 < (hits A S).card := by
  rw [mem_lower,card_pos]
  simp only [Finset.Nonempty,mem_hits]

omit [Fintype I] in
@[simp] lemma mem_rim : S ∈ rim A ↔ S.card = 4 ∧ (hits A S).card = 1 := by
  rw [rim,mem_filter,lower_pos]
  omega

omit [Fintype I] in
lemma hits_mono (h : A ⊆ B) (S : Finset I) : hits A S ⊆ hits B S :=
  fun _ hx => mem_hits.mpr ⟨h (mem_hits.mp hx).1,(mem_hits.mp hx).2⟩

omit [Fintype I] in
lemma hits_add (h : Disjoint A B) (S : Finset I) :
    (hits (A ∪ B) S).card = (hits A S).card + (hits B S).card := by
  have he : hits (A ∪ B) S = hits A S ∪ hits B S := by ext; simp;tauto
  rw [he]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

omit [Fintype I] in
lemma unique_out (h : S ⊆ X) (hc : S.card = 4) (hx : X.card = 5) :
    ∃ i ∈ X, i ∉ S ∧ X.erase i = S := by
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card (show S.card < X.card by omega)
  refine ⟨i,hi,hn,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact fun j hj => mem_erase.mpr ⟨fun he => hn (he ▸ hj),h hj⟩
  rw [card_erase_of_mem hi,hx,hc]

theorem ridge_two (hg : Generic U c) (hU : NoRay U) (hd : finrank ℝ U = 5)
    {S : Finset I} (hc : S.card = 4) (hp : 0 < (hits (masks U c) S).card) :
    (hits (masks U c) S).card = 2 := by
  obtain ⟨X,hX⟩ := card_pos.mp hp
  obtain ⟨hx,hs⟩ := mem_hits.mp hX
  obtain ⟨x,rfl⟩ := mem_masks.mp hx
  obtain ⟨i,hi,_,he⟩ := unique_out hs hc ((hg.basis x.property).card.trans hd)
  obtain ⟨D,hD⟩ := hg.directions
  obtain ⟨y,_,_,_,hn,hkeep,_⟩ := hD.pivot hU x hi
  have hy : S ⊆ active y.val := by
    rw [← he]
    exact fun j hj => hkeep j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  have hz : hits (masks U c) S = {active x.val,active y.val} := by
    ext T
    rw [mem_insert,mem_singleton]
    constructor
    · intro hT
      obtain ⟨ht,st⟩ := mem_hits.mp hT
      obtain ⟨z,rfl⟩ := mem_masks.mp ht
      have hk : ∀ j ∈ active x.val, j ≠ i → j ∈ active z.val := by
        rw [← he] at st
        exact fun j hj hji => st (mem_erase.mpr ⟨hji,hj⟩)
      by_cases hi' : i ∈ active z.val
      · left
        have sub : active x.val ⊆ active z.val := by
          intro j hj
          by_cases hj' : j = i
          · exact hj'.symm ▸ hi'
          exact hk j hj hj'
        rw [x.property.unique z.property.1.1 sub]
      right
      exact congrArg (fun u : Points U c => active u.val) (same_ray hi hi' hn hk hkeep)
    rintro (rfl|rfl)
    · exact hX
    exact mem_hits.mpr ⟨mem_masks.mpr ⟨y,rfl⟩,hy⟩
  have hne : active x.val ≠ active y.val := fun h => hn (h ▸ hi)
  rw [hz,card_insert_of_notMem (by simpa using hne),card_singleton]

end RankCompetition.NR01.Odd.Ten.CapGeometry
