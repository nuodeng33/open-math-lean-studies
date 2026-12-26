module

public import RankCompetition.NR01.ShadowShapes

/-!
# Double counting triangle sides on pentagons
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}


namespace FiveSlice

def shares (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (S T : Finset I) : Prop :=
  2 ≤ (onFace W b S ∩ onFace W b T).card

end FiveSlice

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l d : I} (C : Wheel W b)

def adjacentSupport (k d : I) := insert d (P.T.erase k)

include M C in
theorem crossing_face (hs : Short W b) (hk : k ∈ P.T) (hd : d ∈ P.crossing F k) :
    P.adjacentSupport k d ∈ FiveSlice.shapes W b 5 ∧ FiveSlice.shares W b P.T (P.adjacentSupport k d) := by
  obtain ⟨hd',i,hi,j,hj,hid,hjd,hne⟩ := mem_filter.mp hd
  have hij : i ≠ j := fun e => hne (by rw [e])
  obtain ⟨U,D,h0,h1,e0,e1,_⟩ := P.corner_pentagon F hs hi hj hij hk hne
  have hact : active (P.v i).val = insert j (insert k U) := by
    have he : active (D.pt 0).val = insert (D.d 0) (insert (D.d 1) U) := D.act 0
    rw [h0,e0,e1] at he
    exact he
  have sub (a : I) (ha : a ∈ active (P.v i).val) (haj : a ≠ j) (hak : a ≠ k) : a ∈ U := by
    rw [hact] at ha
    exact (mem_insert.mp ((mem_insert.mp ha).resolve_left haj)).resolve_left hak
  have hdu := sub d (P.initial hi hd' hid.symm) hjd.symm (P.off_transverse hd' hk)
  have hs' : P.adjacentSupport k d ⊆ U := by
    refine insert_subset hdu ?_
    intro t ht
    obtain ⟨hn,hm⟩ := mem_erase.mp ht
    exact sub t (P.trans_active hi hm) (P.off_transverse hj hm).symm hn
  have he : P.adjacentSupport k d = U := by
    apply eq_of_subset_of_card_le hs'
    have hn : d ∉ P.T.erase k :=
      fun h => (mem_sdiff.mp (mem_erase.mp h).2).2 hd'
    rw [adjacentSupport,card_insert_of_notMem hn,card_erase_add_one hk,D.size]
    rw [P.transverse_size M F C]
  have hai : P.v i ∈ FiveSlice.onFace W b U :=
    FiveSlice.mem_onFace.mpr (by rw [← h0]; exact D.mem _)
  have haj : P.v j ∈ FiveSlice.onFace W b U :=
    FiveSlice.mem_onFace.mpr (by rw [← h1]; exact D.mem _)
  rw [he]
  exact ⟨FiveSlice.mem_shapes.mpr ⟨FiveSlice.mem_faces.mpr ⟨D.size,_,hai⟩,D.count F⟩,
    one_lt_card.mpr ⟨_,mem_inter.mpr ⟨FiveSlice.mem_onFace.mpr (P.common hi),hai⟩,
      _,mem_inter.mpr ⟨FiveSlice.mem_onFace.mpr (P.common hj),haj⟩,P.center_ne hi hj hij⟩⟩

theorem side_injective (k : I) :
    Set.InjOn (P.adjacentSupport k) (↑(P.crossing F k) : Set I) := by
  intro a ha d _ he
  change P.adjacentSupport k a = P.adjacentSupport k d at he
  have hs : a ∈ P.adjacentSupport k d := by rw [← he]; exact mem_insert_self _ _
  exact (mem_insert.mp hs).resolve_right
    (fun h => (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_filter.mp ha).1)

theorem side_disjoint : (↑P.T : Set I).PairwiseDisjoint
    (fun k => (P.crossing F k).image (P.adjacentSupport k)) := by
  intro k hk l _ hn
  apply disjoint_left.mpr
  intro U hu hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨d,_,hd⟩ := mem_image.mp hv
  have hmem : k ∈ P.adjacentSupport k a := by
    rw [← hd]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hn,hk⟩)
  exact (mem_sdiff.mp hk).2
    (((mem_insert.mp hmem).resolve_right (notMem_erase _ _)).symm ▸ (mem_filter.mp ha).1)

include M F C in
theorem six_pentagons :
    6 ≤ ((FiveSlice.shapes W b 5).filter (FiveSlice.shares W b P.T)).card := by
  have he : P.T.biUnion (fun k => (P.crossing F k).image (P.adjacentSupport k)) ⊆
      (FiveSlice.shapes W b 5).filter (FiveSlice.shares W b P.T) := by
    intro U hu
    obtain ⟨k,hk,hu'⟩ := mem_biUnion.mp hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hu'
    exact mem_filter.mpr (P.crossing_face M F C (fun {_} => F.polygon_five M C) hk hd)
  have hc (k : I) (_ : k ∈ P.T) :
      ((P.crossing F k).image (P.adjacentSupport k)).card = (P.crossing F k).card :=
    card_image_of_injOn (P.side_injective F k)
  have hle := card_le_card he
  rw [card_biUnion (P.side_disjoint F),sum_congr rfl hc] at hle
  exact (P.side_cost M F C).trans hle

end Packet

namespace FiveSlice

variable (F : FiveSlice W b) {S T : Finset I} {n : ℕ} (M : Picture n W b) (C : Wheel W b)

theorem two_triangles (hi : F.Isolated) (ht : T ∈ shapes W b 5) :
    ((shapes W b 3).filter (fun S => shares W b S T)).card ≤ 2 := by
  let A := (shapes W b 3).filter (fun S => shares W b S T)
  let B := fun S => onFace W b S ∩ onFace W b T
  have hd : (↑A : Set (Finset I)).PairwiseDisjoint B := by
    intro U hu V hv ne
    exact disjoint_left.mpr fun _ hx hy => ne (F.unique_shape hi (mem_filter.mp hu).1
      (mem_filter.mp hv).1 (mem_inter.mp hx).1 (mem_inter.mp hy).1)
  have he : A.biUnion B ⊆ onFace W b T := by
    intro x hx
    obtain ⟨S,_,hx'⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hx').2
  have hle := card_le_card he
  rw [card_biUnion hd,(mem_shapes.mp ht).2] at hle
  have hl (S : Finset I) (hs : S ∈ A) : 2 ≤ (B S).card := (mem_filter.mp hs).2
  have h := sum_le_sum hl
  rw [sum_const,smul_eq_mul] at h
  change A.card ≤ 2
  omega

include F M C in
theorem wheel_impossible : False := by
  have hl (S : Finset I) (hs : S ∈ shapes W b 3) :
      6 ≤ ∑ T ∈ shapes W b 5, (if shares W b S T then 1 else 0 : ℕ) := by
    obtain ⟨P,rfl⟩ := F.as_packet M C hs
    rw [← card_filter]
    exact P.six_pentagons M F C
  have hu (T : Finset I) (ht : T ∈ shapes W b 5) :
      ∑ S ∈ shapes W b 3, (if shares W b S T then 1 else 0 : ℕ) ≤ 2 := by
    rw [← card_filter]
    exact F.two_triangles (F.isolated M C) ht
  have h := sum_le_sum hl
  rw [sum_comm (s := shapes W b 3) (t := shapes W b 5)] at h
  have he := h.trans (sum_le_sum hu)
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,F.triangle_count M C,F.pentagon_count M C] at he
  omega


end FiveSlice

end RankCompetition.NR01.Odd.Slice
