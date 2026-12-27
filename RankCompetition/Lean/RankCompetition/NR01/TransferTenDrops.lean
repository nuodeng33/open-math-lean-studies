module

public import RankCompetition.NR01.TransferTenCochain
public import RankCompetition.NR01.TransferTenSplit

/-! Every birth is controlled by the adjacent five-sets already
present. Its labels are exactly the ones those sets omit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

variable {A B : NineSets} {X Y Z T : Atom}

def drops (A : NineSets) (X : Atom) : Atom :=
  X.filter fun i => ∃ Y ∈ A, X.erase i ⊆ Y

@[simp] lemma mem_drops {i : Fin 9} :
    i ∈ drops A X ↔ i ∈ X ∧ ∃ Y ∈ A, X.erase i ⊆ Y := mem_filter

lemma drop_edge (hx : X.card = 5) (hy : Y.card = 5) (hn : X ≠ Y)
    {i : Fin 9} (hi : i ∈ X) (he : X.erase i ⊆ Y) :
    Adj X Y ∧ i ∉ Y := by
  have hi' : i ∉ Y := by
    intro h
    have hs := insert_subset h he
    rw [insert_erase hi] at hs
    exact hn (eq_of_subset_of_card_le hs (by omega))
  have h : X ∩ Y = X.erase i := by
    refine Subset.antisymm ?_ (subset_inter (erase_subset _ _) he)
    intro j hj
    obtain ⟨hu,hv⟩ := mem_inter.mp hj
    exact mem_erase.mpr ⟨fun e => hi' (e ▸ hv),hu⟩
  exact ⟨by rw [Adj,h,card_erase_of_mem hi,hx],hi'⟩

lemma drops_le (hs : Complete A) (hx : X ∈ A) :
    (drops (A.erase X) X).card ≤ (near A X).card := by
  let f (Y : Atom) := X \ Y
  have he : (drops (A.erase X) X).image (fun i => {i}) ⊆ (near A X).image f := by
    intro T hT
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hT
    obtain ⟨hxi,Y,hy,he⟩ := mem_drops.mp hi
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    obtain ⟨ha,hin⟩ := drop_edge (hs _ hx) (hs _ hy') hne.symm hxi he
    refine mem_image.mpr ⟨Y,mem_near.mpr ⟨hy',ha⟩,?_⟩
    ext j
    change j ∈ X \ Y ↔ _
    rw [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨hj,hn⟩
      exact by_contra fun h => hn (he (mem_erase.mpr ⟨h,hj⟩))
    rintro rfl
    exact ⟨hxi,hin⟩
  have hl := (card_le_card he).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ e => singleton_inj.mp e)] at hl
  exact hl

lemma fresh_of_connected (h : Together A) (hs : Simple A) (hx : X ∈ A) :
    Birth (A.erase X) X (drops (A.erase X) X) := by
  refine ⟨filter_subset _ _,fun T ht => ?_⟩
  constructor
  · rintro ⟨Y,hy,hy'⟩ hd
    have hY := mem_erase.mp hy
    have hX : X ∈ hits A T := mem_hits.mpr ⟨hx,ht⟩
    have hz : Y ∈ hits A T := mem_hits.mpr ⟨hY.2,hy'⟩
    obtain ⟨U,hu,Z,hz',hne,hadj⟩ := exists_adjacent (h T)
      (singleton_subset_iff.mpr hX) (singleton_nonempty X) hz (by simp [hY.1])
    have eq := mem_singleton.mp hu
    subst U
    obtain ⟨hZ,hTZ⟩ := mem_hits.mp hz'
    obtain ⟨i,hi,hn,he⟩ := unique_out inter_subset_left hadj (hs.1 _ hx)
    have hi' : i ∈ drops (A.erase X) X := mem_drops.mpr ⟨hi,Z,mem_erase.mpr
      ⟨fun e => hne (mem_singleton.mpr e),hZ⟩,by rw [he];exact inter_subset_right⟩
    exact hn (mem_inter.mpr ⟨hi,hTZ (hd hi')⟩)
  intro hn
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hn
  obtain ⟨_,Y,hy,he⟩ := mem_drops.mp hi
  exact ⟨Y,hy,fun j hj => he (mem_erase.mpr ⟨fun e => hi' (e ▸ hj),ht hj⟩)⟩

lemma near_birth {D : Atom} (hs : Simple (insert X A)) (hb : Birth A X D) :
    (near (insert X A) X).card ≤ D.card := by
  apply degree_bound hs (mem_insert_self _ _)
  intro Y hy
  obtain ⟨hy',hxy⟩ := mem_near.mp hy
  have hc := hs.1 X (mem_insert_self _ _)
  have hY := (mem_insert.mp hy').resolve_left (hxy.ne hc).symm
  obtain ⟨i,hi,_,he⟩ := unique_out inter_subset_left hxy hc
  refine ⟨i,?_,he⟩
  by_contra hn
  have hun := (hb.2 (X.erase i) (erase_subset _ _)).mp
    ⟨Y,hY,by rw [he];exact inter_subset_right⟩
  exact hun fun j hj => mem_erase.mpr ⟨fun e => hn (e ▸ hj),hb.1 hj⟩

end RankCompetition.NR01.Odd.Ten.Peel
