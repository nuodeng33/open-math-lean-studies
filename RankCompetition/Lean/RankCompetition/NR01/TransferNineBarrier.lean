module

public import RankCompetition.NR01.TransferNineAcross

/-! Frame propagation past the only possible unselected
vertex. A vertex missing two of the omitted labels is
enough to obstruct the initial block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

variable {n : ℕ} {M : Picture n W b} {L : Finset I}
  {x y z : Points W b} {i : I}

namespace NineSlice
variable (F : NineSlice W b)

/-- If a step fails to propagate, this same transverse coordinate leads
from a vertex of the current simplex to the exceptional vertex. -/
theorem obstruction (hn : 0 < n) (hc : Circular M)
    (hm : ∀ v, v ≠ z → v ∈ M.marks)
    (hx : InBlock M L x) (hi : i ∈ active x.val)
    (hbad : ¬InBlock M L (F.next x i)) :
    i ∉ L ∧ i ∉ active z.val ∧ (∃ j, L ⊆ insert j (active z.val)) ∧
      ∀ a ∈ active x.val, a ≠ i → a ∉ L → a ∈ active z.val := by
  obtain ⟨P,rfl,hu,hv,hr,j,hj,rfl⟩ := hx
  have hnot : i ∉ P.L := by
    intro h
    exact hbad ⟨P,rfl,hu,hv,hr,i,h,(P.nine_same_simplex F hj hi h).symm⟩
  have ht : i ∈ P.T := mem_sdiff.mpr ⟨by
    rw [P.act _ hj] at hi
    exact (mem_erase.mp hi).2,hnot⟩
  have hfail : ¬ P.nine_Across M F i := by
    intro h
    obtain ⟨Q,hq,hu',hv',hr',hw⟩ := P.nine_reflect M F hn hc hu hv hr ht h
    exact hbad ⟨Q,hq,hu',hv',hr',j,hq.symm ▸ hj,hw _ hj⟩
  unfold Packet.nine_Across at hfail
  push Not at hfail
  obtain ⟨l,hl,he⟩ := hfail
  have eq : F.next (P.v l) i = z := by
    by_contra ne
    exact he (hm _ ne)
  rw [← eq]
  refine ⟨hnot,F.omits (P.trans_active hl ht),⟨l,?_⟩,?_⟩
  · intro a ha
    by_cases e : a = l
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem (F.keeps (P.trans_active hl ht)
      (mem_active.mpr (P.v_zero hl (P.subset ha) e)) (fun e' => hnot (e' ▸ ha)))
  intro a ha hne hnl
  rw [P.act _ hj] at ha
  exact F.keeps (P.trans_active hl ht)
    (mem_active.mpr (P.v_zero hl (mem_erase.mp ha).2 (fun e => hnl (e.symm ▸ hl)))) hne
include F in
theorem facet_propagation (hn : 0 < n) (hc : Circular M)
    (hm : ∀ v, v ≠ z → v ∈ M.marks) (hi : i ∉ active z.val) (hil : i ∉ L)
    (hx : InBlock M L x) (hxi : i ∈ active x.val) (hyi : i ∈ active y.val) :
    InBlock M L y := by
  refine F.face_induction (InBlock M L) (singleton_subset_iff.mpr hxi) hx ?_
    (singleton_subset_iff.mpr hyi)
  intro v hv h k hk hne
  by_contra nh
  exact hi ((F.obstruction hn hc hm h hk nh).2.2.2 _ (singleton_subset_iff.mp hv)
    (fun e => hne (mem_singleton.mpr e.symm)) hil)

include F in
theorem no_block (hn : 0 < n) (hc : Circular M)
    (hm : ∀ v, v ≠ z → v ∈ M.marks) {y : Points W b} (hy : 2 ≤ (L \ active y.val).card)
    (hx : InBlock M L x) : False := by
  have hny : ¬InBlock M L y := fun h => (by have := h.one; omega)
  have hex : ∃ v : Points W b, InBlock M L v ∧ ∃ k ∈ active v.val,
      ¬InBlock M L (F.next v k) := by
    by_contra! hh
    exact hny (F.face_induction (InBlock M L) (empty_subset _) hx
      (fun v _ hv k hk _ => hh v hv k hk) (empty_subset _))
  obtain ⟨v,hv,k,hk,hnk⟩ := hex
  obtain ⟨hkL,hkz,⟨j,hj⟩,_⟩ := F.obstruction hn hc hm hv hk hnk
  have hsub : active y.val ⊆ insert j (active z.val) := by
    intro t ht
    by_cases he : t ∈ L
    · exact hj he
    by_contra h
    have htz : t ∉ active z.val := fun h' => h (mem_insert_of_mem h')
    obtain ⟨w,hw⟩ := F.full.cover {k,t}
      ((card_insert_le _ _).trans (by rw [card_singleton]))
    have hwk := hw (mem_insert_self _ _)
    have hwt := hw (mem_insert_of_mem (mem_singleton_self _))
    have hb := F.facet_propagation hn hc hm hkz hkL hv hk hwk
    exact hny (F.facet_propagation hn hc hm htz he hb hwt ht)
  have hcard := (card_insert_le j (active z.val)).trans_eq
    (congrArg (· + 1) (F.full.card z))
  have he := card_le_card (sdiff_subset_sdiff hj (Subset.refl (active y.val)))
  rw [card_sdiff_of_subset hsub,F.full.card] at he
  omega

end NineSlice
end RankCompetition.NR01.Odd.Slice
