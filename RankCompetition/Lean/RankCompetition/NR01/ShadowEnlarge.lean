module

public import RankCompetition.NR01.ShadowPersistence

/-!
# Enlarging a face with a constant entering label
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}


variable {S : Finset I} {k l u : I}

theorem extends_face (hx : S ⊆ active x.val)
    (hj : j ∈ active x.val) (hn : j ∉ S.erase i) (hne : j ≠ i) :
    S ⊆ active (F.next x j).val :=
  fun _ ha => F.keeps hj (hx ha) (fun e => hn (mem_erase.mpr ⟨hne,e ▸ ha⟩))

theorem enlarge (hi : i ∈ S) (hc : ∀ z : Points W b, S ⊆ active z.val → F.add z i = u)
    (hx : S ⊆ active x.val) (hy : S.erase i ⊆ active y.val) :
    ∃ z : Points W b, S ⊆ active z.val ∧ (y = z ∨ y = F.next z i) := by
  refine F.face_induction (fun w => ∃ z : Points W b,
    S ⊆ active z.val ∧ (w = z ∨ w = F.next z i))
    ((erase_subset _ _).trans hx) ⟨x,hx,Or.inl rfl⟩ ?_ hy
  intro w _ hw j hj hn
  obtain ⟨z,hz,rfl|rfl⟩ := hw
  · by_cases e : j = i
    · exact ⟨w,hz,Or.inr (by rw [e])⟩
    exact ⟨_,F.extends_face hz hj hn e,Or.inl rfl⟩
  have h' := hj
  rw [F.exchange (hz hi)] at h'
  rcases mem_insert.mp h' with rfl|h'
  · exact ⟨z,hz,Or.inl (F.back (hz hi))⟩
  obtain ⟨hne,hj'⟩ := mem_erase.mp h'
  have ha := F.extends_face hz hj' hn hne
  have he := F.turn_at_square hj' (hz hi) hne ((hc _ ha).trans (hc _ hz).symm)
  exact ⟨_,ha,Or.inr he.1.symm⟩

include F in
theorem pair_witness (i j : I) : ∃ z : Points W b, i ∈ active z.val ∧ j ∈ active z.val := by
  obtain ⟨z,hz⟩ := F.full.cover {i,j} (by
    have h := card_insert_le i {j}
    rw [card_singleton] at h
    exact h)
  exact ⟨z,hz (by simp),hz (by simp)⟩

theorem outside_pair (hs : Short W b) (hi : F.Isolated) (hx : F.Free x)
    (hai : i ∈ active x.val) (haj : j ∈ active x.val) (hij : i ≠ j) :
    ∃ k l, F.Bent x k l ∧ k ≠ i ∧ k ≠ j := by
  by_contra! hh
  let S := ({i,j} : Finset I)
  have hS : S ⊆ active x.val := insert_subset hai (singleton_subset_iff.mpr haj)
  have hI : i ∈ S := by simp [S]
  have hJ : j ∈ S := by simp [S]
  let good (z : Points W b) := F.Free z ∧ (∀ a c, F.Bent z a c → a ∈ S) ∧
    F.add z i = F.add x i ∧ F.add z j = F.add x j
  have h0 : good x := by
    refine ⟨hx,?_,rfl,rfl⟩
    intro a c hb
    by_cases e : a = i
    · exact e.symm ▸ hI
    exact (hh a c hb e).symm ▸ hJ
  have hall (z : Points W b) (hz : S ⊆ active z.val) : good z := by
    refine F.face_induction good hS h0 ?_ hz
    intro v hv hg a ha hn
    have hf : F.Flat v a :=
      ⟨ha,fun c hc ne => F.turned ha hc ne.symm (fun h => hn (hg.2.1 _ _ h))⟩
    exact ⟨F.flat_free hg.1 hf,
      fun _ _ h => hg.2.1 _ _ (F.flat_bent hs hi hg.1 hf h),
      (hf.stable i (hv hI) (fun e => hn (e ▸ hI))).trans hg.2.2.1,
      (hf.stable j (hv hJ) (fun e => hn (e ▸ hJ))).trans hg.2.2.2⟩
  obtain ⟨v,hv,ha⟩ := F.pair_witness i (F.add x i)
  have hv' : S.erase j ⊆ active v.val := by
    intro r hr
    obtain ⟨hn,hm⟩ := mem_erase.mp hr
    obtain rfl := (mem_insert.mp hm).resolve_right (fun e => hn (mem_singleton.mp e))
    exact hv
  obtain ⟨z,hz,h⟩ := F.enlarge hJ (fun z hz => (hall z hz).2.2.2) hS hv'
  have hn : F.add x i ∉ active z.val := by
    rw [← (hall z hz).2.2.1]
    exact F.enters (hz hI)
  rcases h with rfl|rfl
  · exact hn ha
  exact F.off_next (hz hJ) hn
    (fun e => hij (hx hai haj (e.trans (hall z hz).2.2.2))) ha

structure Double (x : Points W b) (i j k l : I) : Prop where
  free : F.Free x
  a : F.Bent x i j
  b : F.Bent x k l
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l

theorem double_exists (hs : Short W b) (hi : F.Isolated) (hx : F.Free x) :
    ∃ i j k l, F.Double x i j k l := by
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp (show 1 < (active x.val).card by rw [F.full.card]; decide)
  obtain ⟨i,j,h,_,_⟩ := F.outside_pair hs hi hx hu hv hn
  obtain ⟨k,l,g,ki,kj⟩ := F.outside_pair hs hi hx h.left h.right h.diff
  have hil : i ≠ l := by
    intro he
    subst l
    exact kj (F.matching hs hi hx h (F.bent_flip g))
  have hjl : j ≠ l := by
    intro he
    subst l
    exact ki (F.matching hs hi hx (F.bent_flip h) (F.bent_flip g))
  exact ⟨i,j,k,l,hx,h,g,ki.symm,hil,kj.symm,hjl⟩

theorem double_reverse (h : F.Double x i j k l) : F.Double x k l i j :=
  ⟨h.free,h.b,h.a,h.ik.symm,h.jk.symm,h.il.symm,h.jl.symm⟩

theorem double_left (h : F.Double x i j k l) : F.Double x j i k l :=
  ⟨h.free,F.bent_flip h.a,h.b,h.jk,h.jl,h.ik,h.il⟩

theorem double_right (h : F.Double x i j k l) : F.Double x i j l k :=
  ⟨h.free,h.a,F.bent_flip h.b,h.il,h.ik,h.jl,h.jk⟩


end FiveSlice

end RankCompetition.NR01.Odd.Slice
