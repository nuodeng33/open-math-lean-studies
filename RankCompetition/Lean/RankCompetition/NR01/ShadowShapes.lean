module

public import RankCompetition.NR01.ShadowTotals

/-!
# The triangles partition all vertices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l : I}


variable (C : Wheel W b)

include M F C in
theorem triangle_shape : P.T ∈ FiveSlice.shapes W b 3 := by
  have he : FiveSlice.onFace W b P.T = P.L.image P.v := by
    ext x
    rw [FiveSlice.mem_onFace,← P.member_iff F]
    exact mem_image.symm
  have hc : (FiveSlice.onFace W b P.T).card = 3 := by
    rw [he,card_image_of_injOn,P.triangles M F C]
    intro i hi j hj e
    exact Classical.byContradiction (fun h => P.center_ne hi hj h e)
  exact FiveSlice.mem_shapes.mpr ⟨FiveSlice.mem_faces.mpr
    ⟨P.transverse_size M F C,card_pos.mp (by rw [hc]; decide)⟩,hc⟩

end Packet

namespace FiveSlice

variable (F : FiveSlice W b) {x : Points W b} {i j : I}
variable {S T : Finset I} {n : ℕ} (M : Picture n W b) (C : Wheel W b)

include M C in
theorem from_fork (hf : F.Fork x i j) :
    ∃ P : Packet W b, P.Member x ∧
      (∀ r, r ∈ P.T ↔ r ∈ active x.val ∧ r ≠ i ∧ r ≠ j) := by
  obtain ⟨P,hL,hU,h0,_⟩ := F.rooted M C hf
  refine ⟨P,⟨_,by rw [hL]; exact mem_insert_self _ _,h0⟩,?_⟩
  intro r
  rw [Packet.T,hU,hL,mem_sdiff,mem_insert,mem_insert,mem_insert,mem_singleton]
  have h : r ∈ active x.val → r ≠ F.add x i := fun hr e => F.enters hf.left (e ▸ hr)
  tauto

include F in
theorem as_fork (hs : S ∈ shapes W b 3) (hx : x ∈ onFace W b S) :
    ∃ i j, F.Fork x i j ∧ (∀ r, r ∈ S ↔ r ∈ active x.val ∧ r ≠ i ∧ r ≠ j) := by
  obtain ⟨ht,hc⟩ := mem_shapes.mp hs
  have hS := (mem_faces.mp ht).1
  obtain ⟨i,j,hi,hj,hn,e⟩ := F.lower_data (mem_onFace.mp hx) hS
  obtain ⟨m,hm,D,h0,hi',hj'⟩ := F.belt hS e hi hj hn
  rw [D.count F] at hc
  subst m
  have he : F.add (D.pt 0) (D.d 0) = F.add (D.pt 0) (D.d 1) :=
    (D.side_label F 0).trans (D.tip_before F 0).symm
  rw [h0,hi',hj'] at he
  refine ⟨i,j,⟨by rw [e]; simp,by rw [e]; simp,hn,he⟩,?_⟩
  intro r
  rw [e,mem_insert,mem_insert]
  exact ⟨fun h => ⟨Or.inr (Or.inr h),fun e' => hi (e' ▸ h),fun e' => hj (e' ▸ h)⟩,
    fun h => ((h.1.resolve_left h.2.1).resolve_left h.2.2)⟩

include M C F in
theorem as_packet (hs : S ∈ shapes W b 3) : ∃ P : Packet W b, P.T = S := by
  obtain ⟨x,hx⟩ := (mem_faces.mp (mem_shapes.mp hs).1).2
  obtain ⟨i,j,hf,he⟩ := F.as_fork hs hx
  obtain ⟨P,_,hp⟩ := F.from_fork M C hf
  exact ⟨P,Finset.ext fun r => (hp r).trans (he r).symm⟩

theorem unique_shape (h : F.Isolated) (hs : S ∈ shapes W b 3) (ht : T ∈ shapes W b 3)
    (hx : x ∈ onFace W b S) (hy : x ∈ onFace W b T) : S = T := by
  obtain ⟨i,j,p,he⟩ := F.as_fork hs hx
  obtain ⟨k,l,q,hf⟩ := F.as_fork ht hy
  have hk := h _ _ p.left _ p.right p.diff p.common _ q.left _ q.right q.diff q.common
  have hl := h _ _ p.left _ p.right p.diff p.common _ q.right _ q.left q.diff.symm q.common.symm
  apply eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨ha,hi,hj⟩ := (he r).mp hr
    exact (hf r).mpr ⟨ha,fun e => hk.elim (fun g => hi (e.trans g)) (fun g => hj (e.trans g)),
      fun e => hl.elim (fun g => hi (e.trans g)) (fun g => hj (e.trans g))⟩
  rw [(mem_faces.mp (mem_shapes.mp ht).1).1,(mem_faces.mp (mem_shapes.mp hs).1).1]

theorem shape_disjoint (h : F.Isolated) :
    (↑(shapes W b 3) : Set (Finset I)).PairwiseDisjoint (onFace W b) :=
  fun _ hs _ ht ne => disjoint_left.mpr fun _ hx hy => ne (F.unique_shape h hs ht hx hy)

include M C F in
theorem triangle_count : (shapes W b 3).card = 14 := by
  have he : (shapes W b 3).biUnion (onFace W b) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,j,hf⟩ := F.fork_at M C x
    obtain ⟨P,hx,_⟩ := F.from_fork M C hf
    exact mem_biUnion.mpr ⟨P.T,P.triangle_shape M F C,mem_onFace.mpr ((P.member_iff F).mp hx)⟩
  have h0 := congrArg Finset.card he
  have hsum (S : Finset I) (hS : S ∈ shapes W b 3) : (onFace W b S).card = 3 :=
    (mem_shapes.mp hS).2
  rw [card_biUnion (F.shape_disjoint (F.isolated M C)),sum_congr rfl hsum,
    sum_const,smul_eq_mul,card_univ,F.full.size] at h0
  omega

include M C F in
theorem pentagon_count : (shapes W b 5).card = 34 := by
  rw [F.lengths_identity (fun {_} => F.polygon_five M C),F.triangle_count M C]


end FiveSlice

end RankCompetition.NR01.Odd.Slice
