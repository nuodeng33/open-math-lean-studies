module

public import RankCompetition.NR01.ShadowOnePrism

/-!
# A repeated transverse entry at the end of a pentagonal side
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


variable (C : Wheel W b) {r a d : I}

theorem off_transverse (hi : i ∈ P.L) (hk : k ∈ P.T) : i ≠ k :=
  fun e => (mem_sdiff.mp hk).2 (e ▸ hi)

theorem fork_three (hi : i ∈ P.L) (hj : j ∈ P.L) (hd : d ∈ P.L)
    (hij : i ≠ j) (hid : i ≠ d) (hjd : j ≠ d) :
    F.Fork (P.v i) j d :=
  ⟨P.initial hi hj hij.symm,P.initial hi hd hid.symm,hjd,
    (P.member_label F hi hj hij.symm).trans (P.member_label F hi hd hid.symm).symm⟩

theorem entry_different (hs : F.Isolated) (hi : i ∈ P.L) (hj : j ∈ P.L) (hd : d ∈ P.L)
    (hij : i ≠ j) (hid : i ≠ d) (hjd : j ≠ d)
    (hk : k ∈ P.T) (hl : l ∈ P.T) (hkl : k ≠ l) :
    F.add (P.v i) k ≠ F.add (P.v i) l := by
  intro e
  have hf := P.fork_three F hi hj hd hij hid hjd
  exact (hs _ _ hf.left _ hf.right hf.diff hf.common _ (P.trans_active hi hk)
    _ (P.trans_active hi hl) hkl e).elim (P.off_transverse hj hk).symm
      (P.off_transverse hd hk).symm

theorem corner_entry (hi : i ∈ P.L) (hj : j ∈ P.L) (hij : i ≠ j) (k : I) :
    F.turn (P.v i) j k = F.add (P.v j) k := by
  rw [FiveSlice.turn,P.same_simplex F hi (P.initial hi hj hij.symm) hj]

theorem corner_bent (hi : i ∈ P.L) (hj : j ∈ P.L) (hij : i ≠ j)
    (hk : k ∈ P.T) (hne : F.add (P.v i) k ≠ F.add (P.v j) k) :
    F.Bent (P.v i) j k :=
  ⟨P.initial hi hj hij.symm,P.trans_active hi hk,P.off_transverse hj hk,
    fun e => hne (e.symm.trans (P.corner_entry F hi hj hij k))⟩

theorem corner_pentagon (hs : Short W b) (hi : i ∈ P.L) (hj : j ∈ P.L) (hij : i ≠ j)
    (hk : k ∈ P.T) (hne : F.add (P.v i) k ≠ F.add (P.v j) k) :
    ∃ S : Finset I, ∃ D : Belt W b S 5, D.pt 0 = P.v i ∧ D.pt 1 = P.v j ∧
      D.d 0 = j ∧ D.d 1 = k ∧ D.d 2 = i ∧ D.pt 4 = F.next (P.v i) k := by
  have hb := P.corner_bent F hi hj hij hk hne
  have ha : F.add (P.v i) j ≠ F.add (P.v i) k :=
    fun e => P.untouched F hi hk ((e.symm.trans (P.member_label F hi hj hij.symm)).symm ▸ P.subset hi)
  obtain ⟨S,D,h0,hj',hk'⟩ := F.bent_belt hs hb ha
  have h1 : D.pt 1 = P.v j := by
    have e : F.next (D.pt 0) (D.d 0) = D.pt 1 := D.advance F 0
    rw [h0,hj',P.same_simplex F hi hb.left hj] at e
    exact e.symm
  have h2 : D.d 2 = i := by
    have e : F.add (D.pt 0) (D.d 0) = D.d 2 := D.side_label F 0
    rw [h0,hj',P.member_label F hi hj hij.symm] at e
    exact e.symm
  have h4 : F.next (D.pt 0) (D.d 1) = D.pt 4 := D.retreat F 0
  rw [h0,hk'] at h4
  exact ⟨S,D,h0,h1,hj',hk',h2,h4.symm⟩

theorem force_other (hs : Short W b) (his : F.Isolated) (hi : i ∈ P.L) (hj : j ∈ P.L)
    (hd : d ∈ P.L) (hij : i ≠ j) (hid : i ≠ d) (hjd : j ≠ d)
    (hk : k ∈ P.T) (hl : l ∈ P.T) (hr : r ∈ P.T)
    (hkl : k ≠ l) (hkr : k ≠ r) (hlr : l ≠ r)
    (he : F.add (P.v i) k = F.add (P.v d) k)
    (hne : F.add (P.v i) k ≠ F.add (P.v j) k) (hp : P.Prism F l) :
    F.add (P.v i) r = F.add (P.v j) r := by
  obtain ⟨S,D,h0,h1,e0,e1,e2,h4⟩ := P.corner_pentagon F hs hi hj hij hk hne
  have hact : active (P.v i).val = insert j (insert k S) := by
    have he : active (D.pt 0).val = insert (D.d 0) (insert (D.d 1) S) := D.act 0
    rw [h0,e0,e1] at he
    exact he
  have sub (a : I) (ha : a ∈ active (P.v i).val) (haj : a ≠ j) (hak : a ≠ k) : a ∈ S := by
    rw [hact] at ha
    exact (mem_insert.mp ((mem_insert.mp ha).resolve_left haj)).resolve_left hak
  have hdS := sub d (P.initial hi hd hid.symm) hjd.symm (P.off_transverse hd hk)
  have hlS := sub l (P.trans_active hi hl) (P.off_transverse hj hl).symm hkl.symm
  have hrS := sub r (P.trans_active hi hr) (P.off_transverse hj hr).symm hkr.symm
  let E := D.rotate 4
  have hw : E.Warped F d := by
    apply E.warp F hs hdS
    change F.add (D.pt 4) d = D.d 2
    rw [h4,e2]
    have hh := (P.corner_entry F hi hd hid k).trans he.symm
    exact (F.turn_at_square (P.initial hi hd hid.symm) (P.trans_active hi hk)
      (P.off_transverse hd hk) hh).2.trans (P.member_label F hi hd hid.symm)
  have hu : F.add (P.v i) l ∈ E.ringLabelsᶜ := by
    rw [← h0]
    exact mem_compl.mpr (E.warp_spare F hs his hw hlS (P.off_transverse hd hl) 1)
  have hv : F.add (P.v i) r ∈ E.ringLabelsᶜ := by
    rw [← h0]
    exact mem_compl.mpr (E.warp_spare F hs his hw hrS (P.off_transverse hd hr) 1)
  have hz : F.add (P.v j) r ∈ E.ringLabelsᶜ := by
    rw [← h1]
    exact mem_compl.mpr (E.warp_spare F hs his hw hrS (P.off_transverse hd hr) 2)
  have hvu := P.entry_different F his hi hj hd hij hid hjd hl hr hlr
  have hzu : F.add (P.v i) l ≠ F.add (P.v j) r := by
    rw [hp i hi j hj]
    exact P.entry_different F his hj hi hd hij.symm hjd hid hl hr hlr
  have hcard : (E.ringLabelsᶜ.erase (F.add (P.v i) l)).card ≤ 1 := by
    have h := card_erase_add_one hu
    rw [card_compl,E.ring_size,F.labels] at h
    omega
  exact card_le_one.mp hcard _ (mem_erase.mpr ⟨hvu.symm,hv⟩)
    _ (mem_erase.mpr ⟨hzu.symm,hz⟩)


end Packet

end RankCompetition.NR01.Odd.Slice
