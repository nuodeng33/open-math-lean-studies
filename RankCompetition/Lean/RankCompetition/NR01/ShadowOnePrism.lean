module

public import RankCompetition.NR01.ShadowStable

/-!
# A triangle has at most one constant direction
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


variable (C : Wheel W b) {r : I} {x : Points W b}

include M F in
theorem facet_covers (ht : P.touching C) (hs : P.OnFacet r) (hr : r ∈ P.T)
    (hx : r ∈ active x.val) :
    ∃ Q : Packet W b, Q.L = P.L ∧ Q.touching C ∧ r ∈ Q.T ∧ Q.Member x := by
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) P.three)
  refine F.face_induction (S := {r}) (fun z => ∃ Q : Packet W b,
    Q.L = P.L ∧ Q.touching C ∧ r ∈ Q.T ∧ Q.Member z)
    (singleton_subset_iff.mpr (P.trans_active ha hr))
    ⟨P,rfl,ht,hr,⟨a,ha,rfl⟩⟩ ?_ (singleton_subset_iff.mpr hx)
  rintro z _ ⟨Q,hL,hQ,hR,i,hi,rfl⟩ k hk hn
  by_cases h : k ∈ Q.L
  · exact ⟨Q,hL,hQ,hR,k,h,(Q.same_simplex F hi hk h).symm⟩
  have hk' : k ∈ Q.T := by
    have hm := hk
    rw [Q.act _ hi] at hm
    exact mem_sdiff.mpr ⟨(mem_erase.mp hm).2,h⟩
  have hs' := P.inherit_facet hs hL
  have hkr : k ≠ r := fun e => hn (mem_singleton.mpr e)
  have hp := Q.stable_prism M F C hQ hk' (Q.facet_stable F hs' hR hk' hkr)
  obtain ⟨R,t,ht',hL',hp',he,_⟩ := Q.opposite M F C hk' hp
  have hi' : i ∈ R.L := hL'.symm ▸ hi
  have hr' : r ∈ active (R.v i).val := by
    rw [he _ hi]
    exact F.keeps hk (Q.trans_active hi hR) hkr.symm
  have hru : r ∈ R.U := by
    rw [R.act _ hi'] at hr'
    exact (mem_erase.mp hr').2
  exact ⟨R,hL'.trans hL,R.prism_touching M F C ht' hp',
    mem_sdiff.mpr ⟨hru,by rw [hL']; exact (mem_sdiff.mp hR).2⟩,i,hi',he _ hi⟩

include M F in
theorem no_local_mass (ht : P.touching C) (hs : P.OnFacet r) (hr : r ∈ P.T) : False := by
  obtain ⟨i,j,d,hij,hid,hjd,hL⟩ := card_eq_three.mp (P.triangles M F C)
  have hi : i ∈ P.L := by rw [hL]; simp
  have hj : j ∈ P.L := by rw [hL]; simp
  have hd : d ∈ P.L := by rw [hL]; simp
  have rn := (mem_sdiff.mp hr).2
  let S := ({r,i,j} : Finset I)
  have hS : S.card = 3 := card_eq_three.mpr ⟨r,i,j,fun e => rn (e.symm ▸ hi),
    fun e => rn (e.symm ▸ hj),hij,rfl⟩
  have hsub : (insert r P.L)ᶜ ⊆ FiveSlice.used W b S := by
    intro t ht'
    obtain ⟨hnr,hnL⟩ := not_or.mp (show ¬ (t = r ∨ t ∈ P.L) from
      fun h => mem_compl.mp ht' (mem_insert.mpr h))
    obtain ⟨z,hz,htz⟩ := F.pair_witness r t
    obtain ⟨Q,hq,_,hR,hz'⟩ := P.facet_covers M F C ht hs hr hz
    have htQ : t ∈ Q.T := by
      obtain ⟨s,hs',rfl⟩ := hz'
      rw [Q.act _ hs'] at htz
      exact mem_sdiff.mpr ⟨(mem_erase.mp htz).2,by rw [hq]; exact hnL⟩
    have hd' : d ∈ Q.L := hq.symm ▸ hd
    have hi' : i ∈ Q.L := hq.symm ▸ hi
    have hj' : j ∈ Q.L := hq.symm ▸ hj
    have htn : t ∉ S := by
      simp [S,hnr,show t ≠ i from fun e => hnL (e.symm ▸ hi),
        show t ≠ j from fun e => hnL (e.symm ▸ hj)]
    exact FiveSlice.mem_used.mpr ⟨htn,Q.v d,Q.trans_active hd' htQ,
      insert_subset (Q.trans_active hd' hR) (insert_subset (Q.initial hd' hi' hid)
        (singleton_subset_iff.mpr (Q.initial hd' hj' hjd)))⟩
  have hle := card_le_card hsub
  rw [card_compl,F.labels,card_insert_of_notMem rn,P.triangles M F C,
    ← F.three_count hS] at hle
  have := F.polygon_five M C hS
  omega

include M C in
theorem one_prism (hk : k ∈ P.T) (hl : l ∈ P.T)
    (hp : P.Prism F k) (hq : P.Prism F l) : k = l := by
  by_contra hn
  have hcard : ((P.T.erase k).erase l).card = 1 := by
    have := P.transverse_size M F C
    have := card_erase_add_one hk
    have := card_erase_add_one (mem_erase.mpr ⟨Ne.symm hn,hl⟩ : l ∈ P.T.erase k)
    omega
  obtain ⟨r,hr⟩ := card_eq_one.mp hcard
  have hm : r ∈ (P.T.erase k).erase l := by rw [hr]; simp
  have hR := (mem_erase.mp (mem_erase.mp hm).2).2
  apply P.no_local_mass M F C (P.prism_touching M F C hk hp) _ hR
  apply P.facet_mass M F
  intro a ha hn'
  by_cases e : a = k
  · exact e.symm ▸ P.prism_stable M F C hk hp
  by_cases e' : a = l
  · exact e'.symm ▸ P.prism_stable M F C hl hq
  have hm' : a ∈ (P.T.erase k).erase l := mem_erase.mpr ⟨e',mem_erase.mpr ⟨e,ha⟩⟩
  rw [hr] at hm'
  exact (hn' (mem_singleton.mp hm')).elim


end Packet

end RankCompetition.NR01.Odd.Slice
