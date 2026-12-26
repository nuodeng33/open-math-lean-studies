module

public import RankCompetition.NR01.ShadowContact

/-!
# Reflection within one fixed facet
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


variable (C : Wheel W b) {r : I}

theorem stable_slack (h : P.Stable F k) (hi : i ∈ P.L) :
    (F.next (P.v i) k).val i = (P.v i).val i :=
  (div_eq_one_iff_eq (P.v_pos hi).ne').mp (h i hi)

theorem linked_match (hk : k ∈ P.T) (hi : i ∈ P.L) (hj : j ∈ P.L)
    (hl : Linked (F.next (P.v i) k) (F.next (P.v j) k)) :
    F.add (P.v i) k = F.add (P.v j) k := by
  by_cases e : i = j
  · rw [e]
  obtain ⟨l,_,_,hkeep⟩ := hl
  have halt : ∀ d, d ∈ active (F.next (P.v i) k).val →
      d ∉ active (F.next (P.v j) k).val → d = l := by
    intro d hd hn
    by_contra ne
    exact hn (hkeep _ hd ne)
  have hjk : j ≠ k := fun eq => (mem_sdiff.mp hk).2 (eq ▸ hj)
  have hj0 := F.keeps (P.trans_active hi hk) (P.initial hi hj (Ne.symm e)) hjk
  have hj1 : j ∉ active (F.next (P.v j) k).val :=
    fun e => (P.next_pos F hj hk).ne' (mem_active.mp e)
  have hjl := halt _ hj0 hj1
  by_contra ne
  have ha : F.add (P.v i) k ∉ active (F.next (P.v j) k).val := by
    rw [P.change_set F hj hk]
    intro h
    have h1 := (mem_insert.mp h).resolve_left ne
    exact P.untouched F hi hk (mem_erase.mp (mem_erase.mp h1).2).2
  have hb : F.add (P.v i) k = l := halt _ ((F.star (P.v i)).adds _ (P.trans_active hi hk)) ha
  exact P.untouched F hi hk ((hb.trans hjl.symm).symm ▸ P.subset hj)

include M in
theorem stable_prism (ht : P.touching C) (hk : k ∈ P.T) (h : P.Stable F k) :
    P.Prism F k := by
  let N := C.picture F M
  have hn : 0 < 42 := by decide
  have hc := C.circular F M
  have hm := C.marked F M P
  have hc' := P.tight_consecutive N F (by decide) hc hm ((P.touching_iff M F C).mpr ht)
  apply hc' (fun i => F.add (P.v i) k)
  intro a ha d hd he
  obtain ⟨t,_,heq,_⟩ := P.proportional M F ha hd hk
  rw [offset,offset,h a ha,h d hd,one_smul,one_smul] at heq
  have hp := congrArg N.proj heq
  rw [map_sub,map_smul,map_sub] at hp
  have ha' := N.root _ (hm _ ha).1
  have hne : N.proj (P.v d).val ≠ N.proj (F.next (P.v d) k).val :=
    fun e => (F.linked (P.trans_active hd hk)).ne (N.inj _ (hm _ hd).1 _ ((hm _ hd).2 _ (F.linked (P.trans_active hd hk))) e)
  have hprod := Gon.parallel_product hn ha' (N.root _ ((hm _ ha).2 _ (F.linked (P.trans_active ha hk))))
    (N.root _ (hm _ hd).1) (N.root _ ((hm _ hd).2 _ (F.linked (P.trans_active hd hk)))) hne hp
  have hr : N.proj (F.next (P.v a) k).val =
      Gon.spin 42 * N.proj (F.next (P.v d) k).val := by
    rw [he] at hprod
    apply mul_left_cancel₀ (Gon.nonzero hn ha')
    rw [← hprod]
    ring
  exact (P.linked_match F hk hd ha (hc.edge ((hm _ hd).2 _ (F.linked (P.trans_active hd hk))) ((hm _ ha).2 _ (F.linked (P.trans_active ha hk))) hr)).symm

/-- A normalization supported on the omitted labels, valid on one facet. -/
def OnFacet (r : I) : Prop :=
  ∃ u : I → ℝ, ∀ x : Points W b, r ∈ active x.val → ∑ i ∈ P.L, u i * x.val i = 1

include M in
theorem facet_mass (h : ∀ k ∈ P.T, k ≠ r → P.Stable F k) :
    P.OnFacet r := by
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) P.three)
  refine ⟨fun i => ((P.v i).val i)⁻¹,?_⟩
  intro z hz
  have he := P.interpolate M F ha z
  have h0 : ∑ k ∈ P.T, (z.val k / P.offset F a k k) * (1 - P.factor F a k) = 0 := by
    apply sum_eq_zero
    intro k hk
    by_cases e : k = r
    · rw [e,mem_active.mp hz,zero_div,zero_mul]
    rw [h _ hk e _ ha,sub_self,mul_zero]
  rw [h0,add_zero] at he
  simpa only [div_eq_mul_inv,mul_comm] using he.symm

theorem facet_stable (h : P.OnFacet r) (hr : r ∈ P.T) (hk : k ∈ P.T) (hne : k ≠ r) :
    P.Stable F k := by
  obtain ⟨u,hu⟩ := h
  intro i hi
  have hdiag (z : Points W b) (hz : r ∈ active z.val)
      (hzero : ∀ j ∈ P.L, j ≠ i → z.val j = 0) : u i * z.val i = 1 := by
    rw [← hu z hz,sum_eq_single_of_mem i hi]
    exact fun _ h hne => mul_eq_zero_of_right _ (hzero _ h hne)
  have hv := hdiag (P.v i) (P.trans_active hi hr)
    fun _ h ne => P.v_zero hi (P.subset h) ne
  have hw := hdiag (F.next (P.v i) k)
    (F.keeps (P.trans_active hi hk) (P.trans_active hi hr) hne.symm) (by
      intro j hj hne'
      exact mem_active.mp (F.keeps (P.trans_active hi hk) (P.initial hi hj hne')
        (fun e => (mem_sdiff.mp hk).2 (e ▸ hj))))
  exact (div_eq_one_iff_eq (P.v_pos hi).ne').mpr
    (mul_left_cancel₀ (mul_ne_zero_iff.mp (hv.trans_ne one_ne_zero)).1 (hw.trans hv.symm))

theorem inherit_facet {Q : Packet W b} (h : P.OnFacet r) (he : Q.L = P.L) :
    Q.OnFacet r := by
  unfold OnFacet
  rw [he]
  exact h


end Packet

end RankCompetition.NR01.Odd.Slice
