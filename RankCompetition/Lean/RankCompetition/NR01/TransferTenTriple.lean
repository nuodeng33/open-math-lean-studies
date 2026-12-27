module

public import RankCompetition.NR01.TransferTenBasic

/-! Two different neighbors of a five-set give a unique
three-set in their common intersection. At most two
neighbors can occur inside any such three-set star. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

variable {A B : NineSets} {X Y Z T : Atom}

def core (X Y Z : Atom) := X ∩ Y ∩ Z

lemma core_left (X Y Z : Atom) : core X Y Z ⊆ X :=
  inter_subset_left.trans inter_subset_left

lemma core_middle (X Y Z : Atom) : core X Y Z ⊆ Y :=
  inter_subset_left.trans inter_subset_right

lemma core_right (X Y Z : Atom) : core X Y Z ⊆ Z := inter_subset_right

lemma Simple.three (h : Simple A) (hx : X ∈ A) (hy : Y ∈ near A X)
    (hz : Z ∈ near A X) (hne : Y ≠ Z) : (core X Y Z).card = 3 := by
  obtain ⟨hy',hxy⟩ := mem_near.mp hy
  obtain ⟨hz',hxz⟩ := mem_near.mp hz
  have hc := h.1 X hx
  have hu := card_le_card (show (X ∩ Y) ∪ (X ∩ Z) ⊆ X from
    union_subset inter_subset_left inter_subset_left)
  have hl := card_union_add_card_inter (X ∩ Y) (X ∩ Z)
  have he : (X ∩ Y) ∩ (X ∩ Z) = core X Y Z := by
    ext i
    simp only [core,mem_inter]
    tauto
  have hs : core X Y Z ⊆ X ∩ Y := inter_subset_left
  have hv := card_le_card hs
  rw [he] at hl
  have hy4 : (X ∩ Y).card = 4 := hxy
  have hz4 : (X ∩ Z).card = 4 := hxz
  by_contra h3
  have h₄ : (core X Y Z).card = 4 := by omega
  exact hne (h.unique h₄ hx hy' hz' (core_left _ _ _) (core_middle _ _ _) (core_right _ _ _)
    (hxy.ne hc) (hxz.ne hc))

lemma Simple.core_eq (h : Simple A) (hx : X ∈ A) (hy : Y ∈ near A X)
    (hz : Z ∈ near A X) (hne : Y ≠ Z) (ht : T.card = 3)
    (tx : T ⊆ X) (ty : T ⊆ Y) (tz : T ⊆ Z) : T = core X Y Z :=
  eq_of_subset_of_card_le (subset_inter (subset_inter tx ty) tz)
    ((h.three hx hy hz hne).trans ht.symm).le

lemma degree_bound (h : Simple A) (hx : X ∈ A) {D : Atom}
    (hd : ∀ Y ∈ near A X, ∃ i ∈ D, X.erase i = X ∩ Y) :
    (near A X).card ≤ D.card := by
  let e : Atom → Atom := fun Y => X ∩ Y
  have inj : Set.InjOn e (↑(near A X) : Set Atom) := by
    intro Y hy Z hz he
    obtain ⟨hy',hxy⟩ := mem_near.mp hy
    obtain ⟨hz',hxz⟩ := mem_near.mp hz
    change X ∩ Y = X ∩ Z at he
    exact h.unique hxy hx hy' hz' inter_subset_left inter_subset_right
      (by rw [he]; exact inter_subset_right) (hxy.ne (h.1 _ hx)) (hxz.ne (h.1 _ hx))
  have sub : (near A X).image e ⊆ D.image X.erase := by
    intro S hS
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hS
    obtain ⟨i,hi,he⟩ := hd Y hy
    exact mem_image.mpr ⟨i,hi,he⟩
  exact (card_image_of_injOn inj).ge.trans ((card_le_card sub).trans card_image_le)

lemma star_degree (h : Simple A) (ht : T.card = 3) (hx : X ∈ hits A T) :
    (near (hits A T) X).card ≤ 2 := by
  have h' := h.sub (show hits A T ⊆ A from filter_subset _ _)
  have h₅ := h'.1 _ hx
  have he : (X \ T).card = 2 := by rw [card_sdiff_of_subset (mem_hits.mp hx).2,h₅,ht]
  refine (degree_bound h' hx (D := X \ T) ?_).trans_eq he
  intro Y hy
  obtain ⟨hi,hxy⟩ := mem_near.mp hy
  obtain ⟨i,hx',hn,he⟩ := unique_out inter_subset_left hxy h₅
  exact ⟨i,mem_sdiff.mpr ⟨hx',fun hi' => hn (mem_inter.mpr ⟨hx',(mem_hits.mp hi).2 hi'⟩)⟩,he⟩

end RankCompetition.NR01.Odd.Ten.Peel
