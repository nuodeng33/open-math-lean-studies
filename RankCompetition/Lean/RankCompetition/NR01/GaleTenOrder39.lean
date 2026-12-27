module

public import RankCompetition.NR01.GaleTenFamilies
public import RankCompetition.NR01.GaleTenIntervals

/-!
# Necessary conditions at order 39
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

def Large := ∀ r : Label, 12 ≤ (univ.filter fun x : C.Pt => r ∈ active x.val).card

theorem transverse_size (ht : P.L.card = 4) : P.T.card = 2 := by
  have hcard {I : Type} [Fintype I] {W : Submodule ℝ (I → ℝ)} {c : I → ℝ}
      (Q : Packet W c) : Q.T.card = Q.U.card - Q.L.card := card_sdiff_of_subset Q.subset
  rw [hcard,P.big,C.dim,ht]

theorem small_facet (h : C.Ready P) (ht : P.L.card = 4) (hc : C.Joined P)
    (hi : i ∈ P.L) (hk : k ∈ P.T) (hw : C.Axis P k w)
    (hm : C.p.mass w = 0) (ha : C.Emits P i k a) (hu : C.Large) : False := by
  have he : (P.T.erase k).card = 1 := by
    have := card_erase_add_one hk
    have := C.transverse_size ht
    omega
  obtain ⟨l,hl⟩ := card_eq_one.mp he
  let S := univ.filter fun x : C.Pt => l ∈ active x.val
  let D := C.indices P
  let R := D ∪ D.image (fun j => C.src P i + a - j)
  have hD : D.card = 4 := (C.card_indices h).trans ht
  have hs : (S ∩ C.marked).image C.tag ⊆ R := by
    intro t hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    obtain ⟨hs,hz⟩ := mem_inter.mp hx
    have h₀ (j : Label) (hj : j ∈ P.T) (hne : j ≠ k) : j ∈ active x.val := by
      have he : j ∈ P.T.erase k := mem_erase.mpr ⟨hne,hj⟩
      rw [hl,mem_singleton] at he
      exact he.symm ▸ (mem_filter.mp hs).2
    rcases C.tag_constraint h hc hi hk hw hm ha h₀ hz with ha|hb
    · exact mem_union_left _ ha
    exact mem_union_right _ (mem_image.mpr ⟨_,hb,sub_sub_cancel _ _⟩)
  have ht' := (card_le_card hs).trans (card_union_le _ _)
  rw [card_image_of_injOn] at ht'
  · have him := card_image_le (s:=D) (f:=fun j => C.src P i + a - j)
    have hcount := card_sdiff_add_card_inter S C.marked
    have hh : S \ C.marked ⊆ C.markedᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    have small := card_le_card hh
    rw [card_compl,C.mark_card] at small
    have high : 12 ≤ S.card := hu l
    have hcap : Fintype.card C.Pt ≤ 42 := (C.generic.ten_count C.no_ray (Fintype.card_fin 10) C.dim).1
    have := C.large
    omega
  intro x hx y hy e
  exact C.tag_inj (mem_inter.mp hx).2 (mem_inter.mp hy).2 e

theorem no_odd_tetra (hn : Odd n) (h : C.Ready P) (hi : i ∈ P.L)
    (hfull : C.FullAt P i) (ht : P.L.card = 4) (hu : C.Large) : False := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < P.T.card by rw [C.transverse_size ht];decide)
  obtain ⟨j,hj,_,_,hne,_⟩ := C.other_two hi
  obtain ⟨w,hw⟩ := C.axis h hk
  exact C.small_facet h ht (C.tetra_joined hn h hi hfull ht) hj hk hw
    (C.rich_axis hn h hi hfull ht hk hw) (C.launch h hj hk (hfull _ hj hne _ hk)) hu

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

variable (π : Equiv.Perm Label) {U X Y Z : Face}

def StrictTetra :=
  ∀ P : C.Cell, C.Ready P → ∀ i ∈ P.L, C.FullAt P i → P.L.card = 4 → False

theorem tetra_bounds (ht : C.StrictTetra)
    (hu : U.card = 6) (hb : (block (C.family π) U).card = 4)
    (hd : Disjoint (C.hidden π) (block (C.family π) U))
    (hf : (C.family π).card = 42 ∨ Disjoint (C.hidden π) (near (C.family π) U)) :
    2 ≤ (C.hidden π ∩ near (C.family π) U).card := by
  obtain ⟨P,rfl⟩ := C.to_cell π hu ((by decide : 3 ≤ 4).trans_eq hb.symm)
  have h4 := (C.pack_card π P).symm.trans hb
  by_contra! hlt
  have hle : (C.hidden π ∩ near (C.family π) (C.setOfCell π P)).card ≤ 1 := by omega
  have h : C.Ready P := by
    rcases hf with h42|he
    · exact C.ready_of_one π (C.pairs_of_full ((C.family_size π).symm.trans h42)) hd hle
    exact (C.ready_of_empty π he).1
  rcases lt_or_eq_of_le hle with hzero|hone
  · have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hzero))
    have hh := (C.ready_of_empty π (disjoint_iff_inter_eq_empty.mpr he)).2
    obtain ⟨i,hi⟩ := card_pos.mp ((by decide : 0 < 3).trans_le P.three)
    exact ht P h i hi (fun _ hj _ k hk => hh k hk _ hj) h4
  obtain ⟨Z,hz⟩ := card_eq_one.mp hone
  have hZ : Z ∈ C.hidden π ∩ near (C.family π) (C.setOfCell π P) := by rw [hz];simp
  obtain ⟨he,hg⟩ := mem_inter.mp hZ
  obtain ⟨z,rfl⟩ := C.unmask π (C.hidden_sub π he)
  obtain ⟨X,hx,hv⟩ := (mem_filter.mp hg).2
  obtain ⟨i,hi,rfl⟩ := (C.member_iff π).mp hx
  exact ht P h i hi (C.single_loss π h hi ((C.mem_hidden π _).mp he)
    ((C.adj_iff π _ _).mp hv) hz).1 h4

theorem rules (ht : C.StrictTetra) : Rules n (C.family π) (C.hidden π) :=
  ⟨C.hidden_sub π,C.hidden_size π,fun _ => C.tetra_bounds π ht⟩

theorem odd_rules (hn : Odd n) (hlarge : C.Large) : Rules n (C.family π) (C.hidden π) :=
  C.rules π (fun _ h _ hi hh ht => C.no_odd_tetra hn h hi hh ht hlarge)

theorem rules39 (C : Scene 39) (π : Equiv.Perm Label)
    (hlarge : ∀ r : Label, 12 ≤ (univ.filter fun x : C.Pt => r ∈ active x.val).card) :
    ∃ H : Family, Rules39 (univ.image fun x : C.Pt => (active x.val).image π) H := by
  have hn : Odd 39 := ⟨19,rfl⟩
  exact ⟨C.hidden π,C.odd_rules π hn hlarge,fun _ => C.clean_rule π hn,
    fun h _ hu ht hd _ hs _ hx hl => C.single_rule π hn h hu ht hd hs hx hl⟩

end Scene

end RankCompetition.NR01.Odd.Ten
