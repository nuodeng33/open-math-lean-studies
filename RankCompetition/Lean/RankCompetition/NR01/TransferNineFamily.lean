module

public import RankCompetition.NR01.TransferNineOrder
public import RankCompetition.NR01.TransferNineLayer

/-! The supports at all vertices form a family of
four-element sets. Each five-element set containing a
member contains exactly two members. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

abbrev Pattern := Finset Label
abbrev Family := Finset Pattern

def family (W : Submodule ℝ Vector) (b : Vector) (e : Equiv.Perm Label) : Family :=
  univ.image fun v : Points W b => mask e v

def usingLabel (V : Family) (i : Label) := V.filter fun S => i ∈ S

def below (V : Family) (U : Pattern) := V.filter fun S => S ⊆ U

structure Regular (V : Family) : Prop where
  size : V.card ≤ 30
  four : ∀ S ∈ V, S.card = 4
  pairs : ∀ U : Pattern, U.card = 5 → (below V U).card = 0 ∨ (below V U).card = 2

variable {W : Submodule ℝ Vector} {b : Vector} {e : Equiv.Perm Label} {A B : Pattern}

lemma mem_family : A ∈ family W b e ↔ ∃ v : Points W b, mask e v = A := by simp [family]

lemma family_size (e : Equiv.Perm Label) : (family W b e).card = Fintype.card (Points W b) := by
  rw [family,card_image_of_injective _ (mask_inj e),card_univ]

lemma covered {v : Points W b} (he : 8 ∈ mask e v) : e 8 ∈ liveSet v := mem_mask.mp he

lemma neighbor {x y : Points W b} {i : Label} (F : Layer W b)
    (hi : i ∉ mask e x) (hy : mask e y ⊆ insert i (mask e x)) (hne : y ≠ x) :
    F.next x (e i) = y := by
  have hx : e i ∈ active x.val := by
    rw [mem_mask,liveSet,mem_compl,not_not] at hi
    exact hi
  have hw : e i ∉ active y.val := by
    intro h
    apply hne
    apply Subtype.ext
    symm
    apply x.property.unique y.property.1.1
    intro l hl
    by_contra hn
    let k := e.symm l
    have hk : k ∈ mask e y := mem_mask.mpr (by rw [show e k = l from e.apply_symm_apply _];exact mem_compl.mpr hn)
    have hki : k ≠ i := fun he => hn ((show l = e i from
      (e.apply_symm_apply _).symm.trans (congrArg e he)).symm ▸ h)
    have hu := mem_compl.mp (mem_mask.mp ((mem_insert.mp (hy hk)).resolve_left hki))
    exact hu (by rw [show e k = l from e.apply_symm_apply _];exact hl)
  apply F.unique hx hw
  intro j hj hne'
  by_contra hn
  have ht : e.symm j ∈ mask e y := mem_mask.mpr (by rw [e.apply_symm_apply];exact mem_compl.mpr hn)
  have hu := mem_compl.mp (mem_mask.mp ((mem_insert.mp (hy ht)).resolve_left
    (fun h => hne' (e.symm_apply_eq.mp h))))
  rw [e.apply_symm_apply] at hu
  exact hu hj

theorem regular (F : Layer W b) (e : Equiv.Perm Label) : Regular (family W b e) := by
  have hf : ∀ S ∈ family W b e, S.card = 4 := by
    intro S hs
    obtain ⟨x,rfl⟩ := mem_family.mp hs
    exact mask_size _ (F.simple _) F.dim
  refine ⟨(family_size _).trans_le F.size,hf,?_⟩
  intro U hu
  rcases eq_empty_or_nonempty (below (family W b e) U) with h|⟨S,hs⟩
  · exact Or.inl (by rw [h,card_empty])
  right
  obtain ⟨hS,hsub⟩ := mem_filter.mp hs
  have hc := hf S hS
  obtain ⟨x,rfl⟩ := mem_family.mp hS
  obtain ⟨i,hi,hix⟩ := exists_mem_notMem_of_card_lt_card (by omega : (mask e x).card < U.card)
  have he : U = insert i (mask e x) := (eq_of_subset_of_card_le (insert_subset hi hsub)
    (by rw [hu,card_insert_of_notMem hix,hc])).symm
  have hx : e i ∈ active x.val := by
    rw [mem_mask,liveSet,mem_compl,not_not] at hix
    exact hix
  let y := F.next x (e i)
  have hh : mask e y ∈ below (family W b e) U := by
    refine mem_filter.mpr ⟨mem_family.mpr ⟨y,rfl⟩,?_⟩
    rw [he]
    intro l hl
    by_cases hli : l = i
    · exact mem_insert.mpr (.inl hli)
    exact mem_insert_of_mem (mem_mask.mpr (mem_compl.mpr
      (fun h => (mem_compl.mp (mem_mask.mp hl)) (F.keeps hx h (e.injective.ne hli)))))
  apply card_eq_two.mpr
  refine ⟨_,_,fun h => (F.linked hx).ne (mask_inj e h),?_⟩
  apply Subset.antisymm _ (insert_subset hs (singleton_subset_iff.mpr hh))
  intro T ht
  obtain ⟨hT,hsub'⟩ := mem_filter.mp ht
  obtain ⟨z,rfl⟩ := mem_family.mp hT
  by_cases heq : z = x
  · rw [heq];exact mem_insert_self _ _
  rw [he] at hsub'
  have hy : y = z := neighbor F hix hsub' heq
  rw [← hy]
  exact mem_insert_of_mem (mem_singleton_self _)

end RankCompetition.NR01.Odd.Nine
