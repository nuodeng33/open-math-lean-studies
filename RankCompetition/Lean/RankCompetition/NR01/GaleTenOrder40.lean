module

public import RankCompetition.NR01.GaleTenDock

/-!
# Passing angular data from a marked slice to its active sets
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

open Forty RankCompetition.NR01.Transfer

variable (C : Scene 40) {P : C.Cell} {i j k l r t m : Label} {I : Face} {a b : Fin 40}

variable (π : Equiv.Perm Label) {x y : C.Pt} {X U : Face} {D : Chart}

def numbering (X : Face) : Fin 40 :=
  haveI : Nonempty C.Pt := ⟨C.mark 0⟩
  C.tag (Function.invFun (C.mask π) X)

theorem numbering_at (x : C.Pt) : C.numbering π (C.mask π x) = C.tag x := by
  have : Nonempty C.Pt := ⟨C.mark 0⟩
  exact congrArg C.tag (Function.leftInverse_invFun (C.mask_inj π) x)

theorem pure : ∀ X ∈ C.family π, X.card = 5 := by
  intro X hx
  obtain ⟨x,rfl⟩ := C.unmask π hx
  rw [mask,card_image_of_injective _ π.injective,C.five]

theorem arrow_unique : ∀ X ∈ C.family π, ∀ k, ∀ Y ∈ C.family π, ∀ Z ∈ C.family π,
    arrow X k Y → arrow X k Z → Y = Z := by
  intro X hx k Y hy Z hz h₁ h₂
  obtain ⟨x,rfl⟩ := C.unmask π hx
  obtain ⟨y,rfl⟩ := C.unmask π hy
  obtain ⟨z,rfl⟩ := C.unmask π hz
  obtain ⟨t,rfl⟩ := π.surjective k
  rw [C.arrow_iff] at h₁ h₂
  rw [h₁.2,h₂.2]

theorem marked_mask (hx : X ∈ C.family π \ C.hidden π) :
    ∃ x ∈ C.marked, C.mask π x = X := by
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
  obtain ⟨x,rfl⟩ := C.unmask π hu
  exact ⟨x,not_not.mp (mt (C.mem_hidden π _).mpr hv),rfl⟩

theorem numbering_inj : Set.InjOn (C.numbering π) (↑(C.family π \ C.hidden π) : Set Face) := by
  intro X hx Y hy he
  obtain ⟨x,hx₀,rfl⟩ := C.marked_mask π hx
  obtain ⟨y,hy₀,rfl⟩ := C.marked_mask π hy
  rw [C.numbering_at,C.numbering_at] at he
  exact congrArg _ (C.tag_inj hx₀ hy₀ he)

theorem near_unmarked (hx : x ∈ C.marked) (hy : y ∈ C.marked)
    (he : nextTo (C.tag x) (C.tag y)) (hn : ¬Linked x y) : Close (C.hidden π) (C.mask π x) := by
  by_contra h
  have all (z : C.Pt) (hz : Linked x z) : z ∈ C.marked := by
    by_contra hv
    exact h ⟨_,(C.mem_hidden π z).mpr hv,(C.adj_iff π x z).mpr hz⟩
  have hs := C.live_stable C.live hx (fun _ hi => all _ (C.edge hi))
  have hl : C.lost x = ∅ := by
    exact eq_empty_of_forall_notMem fun _ h =>
      (mem_sdiff.mp h).2 (all _ (mem_neighbors.mp (mem_sdiff.mp h).1))
  obtain ⟨k,hk,z,hz⟩ := C.side hx hs (by rw [hl,card_empty];decide) he
  have eq := C.tag_inj (all _ (C.edge hk)) hy (hz.exactTag (all _ (C.edge hk)))
  exact hn (eq ▸ C.edge hk)

theorem adjacent_mask :
    ∀ X ∈ C.family π \ C.hidden π, ∀ Y ∈ C.family π \ C.hidden π,
      gap (C.numbering π X) (C.numbering π Y) = 1 →
      adj X Y ∨ Close (C.hidden π) X ∧ Close (C.hidden π) Y := by
  intro X hx Y hy he
  obtain ⟨x,hx₀,rfl⟩ := C.marked_mask π hx
  obtain ⟨y,hy₀,rfl⟩ := C.marked_mask π hy
  rw [C.numbering_at,C.numbering_at,Chart.gap_one] at he
  rw [C.adj_iff]
  by_cases hn : Linked x y
  · exact .inl hn
  have hr : ¬Linked y x := fun e => hn (e.reverse ((C.five y).trans (C.five x).symm))
  exact .inr ⟨C.near_unmarked π hx₀ hy₀ he hn,C.near_unmarked π hy₀ hx₀ (Or.symm he) hr⟩

theorem visible_iff (k : Label) :
    Visible (C.family π) (C.hidden π) (C.setOfCell π P) (π k) ↔ k ∈ P.T ∧ C.Complete P k := by
  unfold Visible
  rw [C.common]
  constructor
  · rintro ⟨hk,hv⟩
    refine ⟨hk,?_⟩
    intro i hi
    have he := hv _ (C.member π hi) _ (C.mask_mem π (C.out P i k))
      ((C.arrow_iff π _ _ _).mpr ⟨C.initial hi hk,rfl⟩)
    exact not_not.mp (mt (C.mem_hidden π _).mpr he)
  rintro ⟨hk,hc⟩
  refine ⟨hk,?_⟩
  intro X hx Y hy he
  obtain ⟨i,hi,rfl⟩ := (C.member_iff π).mp hx
  obtain ⟨y,rfl⟩ := C.unmask π hy
  rw [C.arrow_iff] at he
  rw [he.2,C.mem_hidden]
  exact not_not.mpr (hc i hi)

theorem through_iff (P : C.Cell) (i k : Label) (D : Chart) :
    through (C.family π) (fun X => D (C.numbering π X)) (C.mask π (P.v i)) (π k)
      (D (C.dst P i k)).val := by
  intro X hx h
  obtain ⟨x,rfl⟩ := C.unmask π hx
  rw [C.arrow_iff] at h
  change (D (C.numbering π (C.mask π x))).val = _
  rw [h.2,C.numbering_at]
  rfl

theorem through_reach {a : ℕ} (hr : C.Reaches P i D a) :
    ∃ k, Visible (C.family π) (C.hidden π) (C.setOfCell π P) k ∧
      through (C.family π) (fun X => D (C.numbering π X)) (C.mask π (P.v i)) k a := by
  obtain ⟨k,hk,hf,rfl⟩ := hr
  exact ⟨π k,(C.visible_iff π k).mpr ⟨hk,hf⟩,C.through_iff π P i k D⟩

theorem data_of_dock (h : C.Ready P) (d : C.Dock P i j l D) :
    Nonempty (Forty.Local (C.family π) (C.hidden π) (C.numbering π) (C.setOfCell π P)) := by
  have v := d.layout
  refine ⟨⟨C.mask π (P.v i),C.mask π (P.v j),C.mask π (P.v l),?_,
    (fun X => D (C.numbering π X)),fun X Y => (D.gap_pos _ _).symm,(D (C.src P l)).val,
    ?_,?_,?_,?_,?_,?_⟩⟩
  · rw [C.pack_eq,v.exactL,image_insert,image_insert,image_singleton]
  · rw [C.numbering_at];exact congrArg Fin.val v.left
  · rw [C.numbering_at];exact congrArg Fin.val v.next
  · rw [C.numbering_at];rfl
  · rcases d.kind with he|⟨hp,k,hk,hw⟩
    · exact .inl he
    exact .inr ⟨hp,v.upper.trans (by decide),_,(C.mem_hidden π _).mpr hw,
      (C.adj_iff π _ _).mpr (C.edge (C.initial v.hi hk))⟩
  · intro t ht
    obtain ⟨k,rfl⟩ := π.surjective t
    obtain ⟨hk,hf⟩ := (C.visible_iff π _).mp ht
    exact ⟨_,_,_,C.layout_triple h v hk hf,C.through_iff π P i k D,
      C.through_iff π P j k D,C.through_iff π P l k D⟩
  intro ht
  obtain ⟨h₁,h₂⟩ := d.ends (ht.imp_right fun he => (C.ready_of_empty π he).2)
  exact ⟨C.through_reach π h₁,C.through_reach π h₂⟩

theorem partial_cell (hd : Disjoint (C.hidden π) (block (C.family π) (C.setOfCell π P)))
    (hs : (C.hidden π ∩ near (C.family π) (C.setOfCell π P)).card ≤ 1) :
    C.Ready P ∧ ∃ i ∈ P.L, C.FullAt P i := by
  rcases lt_or_eq_of_le hs with hzero|hone
  · have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hzero))
    obtain ⟨h,hc⟩ := C.ready_of_empty π (disjoint_iff_inter_eq_empty.mpr he)
    obtain ⟨i,hi⟩ := card_pos.mp ((by decide : 0 < 3).trans_le P.three)
    exact ⟨h,i,hi,fun _ hj _ k hk => hc k hk _ hj⟩
  obtain ⟨Z,hz⟩ := card_eq_one.mp hone
  have hZ : Z ∈ C.hidden π ∩ near (C.family π) (C.setOfCell π P) := by rw [hz];simp
  obtain ⟨he,hg⟩ := mem_inter.mp hZ
  have h42 : Fintype.card C.Pt = 42 := by
    have hh := card_pos.mpr (show (C.hidden π).Nonempty from ⟨Z,he⟩)
    have hn := C.hidden_size π
    rw [C.family_size] at hn
    have hc := (counts C.generic C.no_ray C.dim (C.large.trans C.enough)).2
    rcases hc with h|h
    · have h40 : Fintype.card C.Pt = 40 := h.1
      omega
    exact h.1
  have h := C.ready_of_one π (C.pairs_of_full h42) hd hs
  obtain ⟨z,rfl⟩ := C.unmask π (C.hidden_sub π he)
  obtain ⟨X,hx,hv⟩ := (mem_filter.mp hg).2
  obtain ⟨i,hi,rfl⟩ := (C.member_iff π).mp hx
  exact ⟨h,i,hi,(C.single_loss π h hi ((C.mem_hidden π _).mp he)
    ((C.adj_iff π _ _).mp hv) hz).1⟩

theorem evidence (hu : C.Large) : Evidence (C.family π) (C.hidden π) (C.numbering π) := by
  refine ⟨C.basic π hu,C.pure π,C.arrow_unique π,C.numbering_inj π,C.adjacent_mask π,?_⟩
  intro U hU ht hd hs
  obtain ⟨P,rfl⟩ := C.to_cell π hU ht.ge
  rw [C.pack_card] at ht
  obtain ⟨h,i,hi,hf⟩ := C.partial_cell π hd hs
  by_cases hc : C.Joined P
  · obtain ⟨u,v,w,D,hg⟩ := C.closed_chart h ht hc
    exact C.data_of_dock π h hg
  obtain ⟨j,l,D,hg⟩ := C.open_chart h ht hi hf hc
  exact C.data_of_dock π h hg

theorem rules40 (hlarge : ∀ a : Label, 12 ≤ (univ.filter fun x : C.Pt => a ∈ active x.val).card) :
    ∃ H : Family, ∃ u : Face → Fin 40,
      Forty.Evidence (univ.image fun x : C.Pt => (active x.val).image π) H u :=
  ⟨_,_,C.evidence π hlarge⟩

end Scene

end RankCompetition.NR01.Odd.Ten
