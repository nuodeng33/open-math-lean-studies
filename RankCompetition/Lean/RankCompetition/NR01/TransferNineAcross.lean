module

public import RankCompetition.NR01.TransferNineConsecutive

/-! Reflect a normalized consecutive family across one
transverse direction and retain its omitted labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : NineSlice W b)
  {i j k l : I}

def nine_Across (k : I) : Prop := ∀ i ∈ P.L, F.next (P.v i) k ∈ M.marks

theorem nine_reversed (hn : 0 < n) (hu : P.Normalized)
    (hm : P.Centers M) (hk : k ∈ P.T) (hw : P.nine_Across M F k)
    (hi : i ∈ P.L) (hj : j ∈ P.L)
    (he : M.proj (P.v j).val = Gon.spin n * M.proj (P.v i).val) :
    M.proj (F.next (P.v i) k).val =
      Gon.spin n * M.proj (F.next (P.v j) k).val := by
  obtain ⟨_,_,hp⟩ := P.nine_parallel M F hu hi hj hk
  have hi' := M.root _ (hm _ hi)
  have hne : M.proj (P.v j).val ≠ M.proj (F.next (P.v j) k).val :=
    fun e => (F.linked (P.trans_active hj hk)).ne (M.inj _ (hm _ hj) _ (hw _ hj) e)
  have hprod := Gon.parallel_product hn hi' (M.root _ (hw _ hi))
    (M.root _ (hm _ hj)) (M.root _ (hw _ hj)) hne hp
  rw [he] at hprod
  apply mul_left_cancel₀ (Gon.nonzero hn hi')
  rw [← hprod]
  ring

theorem nine_fresh_match (hu : P.Normalized) (hk : k ∈ P.T) (hi : i ∈ P.L) (hj : j ∈ P.L)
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
  have hj0 : j ∈ active (F.next (P.v i) k).val := by
    rw [P.nine_change_set F hi hk]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hjk,mem_erase.mpr ⟨Ne.symm e,P.subset hj⟩⟩)
  have hj1 : j ∉ active (F.next (P.v j) k).val := by
    rw [mem_active,P.nine_same_slack F hu hj hk]
    exact (P.v_pos hj).ne'
  have hjl := halt _ hj0 hj1
  by_contra ne
  have ha : F.add (P.v i) k ∉ active (F.next (P.v j) k).val := by
    rw [P.nine_change_set F hj hk]
    intro h
    have h1 := (mem_insert.mp h).resolve_left ne
    exact P.nine_outside F hu hi hk (mem_erase.mp (mem_erase.mp h1).2).2
  have hb : F.add (P.v i) k = l := halt _ ((F.star (P.v i)).adds _ (P.trans_active hi hk)) ha
  exact P.nine_outside F hu hi hk ((hb.trans hjl.symm).symm ▸ P.subset hj)

/-- A marked step carries the simplex to a simplex with the same
omitted labels. The order on these labels reverses. -/
theorem nine_reflect (hn : 0 < n) (hc : Circular M) (hu : P.Normalized)
    (hm : P.Centers M) (hr : P.Consecutive M)
    (hk : k ∈ P.T) (hw : P.nine_Across M F k) :
    ∃ Q : Packet W b, Q.L = P.L ∧ Q.Normalized ∧ Q.Centers M ∧ Q.Consecutive M ∧
      ∀ i ∈ P.L, Q.v i = F.next (P.v i) k := by
  let w (d : I) := F.next (P.v d) k
  let a (d : I) := F.add (P.v d) k
  have same (d : I) (hd : d ∈ P.L) (e : I) (he : e ∈ P.L)
      (h : M.proj (P.v e).val = Gon.spin n * M.proj (P.v d).val) : a d = a e := by
    have hrev := P.nine_reversed M F hn hu hm hk hw hd he h
    exact (P.nine_fresh_match F hu hk he hd (hc.edge (hw _ he) (hw _ hd) hrev)).symm
  obtain ⟨d,hd⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) P.three)
  let U := insert (a d) (P.U.erase k)
  have hnot : a d ∉ P.U := P.nine_outside F hu hd hk
  have hl : P.L ⊆ U := by
    intro e he
    have hek : e ≠ k := fun ee => (mem_sdiff.mp hk).2 (ee ▸ he)
    exact mem_insert_of_mem (mem_erase.mpr ⟨hek,P.subset he⟩)
  have hbig : U.card = finrank ℝ W + 1 := by
    unfold U
    rw [card_insert_of_notMem (fun h => hnot (mem_erase.mp h).2),
      card_erase_add_one (mem_sdiff.mp hk).1,P.big]
  have hact (e : I) (he : e ∈ P.L) : active (w e).val = U.erase e := by
    have hne : a d ≠ e := fun eh => hnot (eh.symm ▸ P.subset he)
    have ha : F.add (P.v e) k = a d := hr a same e he d hd
    unfold w U
    rw [P.nine_change_set F he hk,ha]
    ext l
    simp only [mem_erase,mem_insert]
    by_cases el : l = a d
    · subst l
      simp [hne]
    simp only [el,false_or]
    tauto
  have hfull (l : I) (hl' : l ∈ U \ P.L) (v : Points W b) :
      ¬ U.erase l ⊆ active v.val := by
    intro hs
    apply P.not_all hu v
    intro e he
    exact hs (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hl').2 (h ▸ he),hl he⟩)
  let Q : Packet W b := ⟨U,P.L,hbig,hl,P.three,w,hact,hfull⟩
  refine ⟨Q,rfl,hu,hw,?_,fun _ _ => rfl⟩
  intro f hf
  apply hr f
  intro e he l hl' h
  exact (hf l hl' e he (P.nine_reversed M F hn hu hm hk hw he hl' h)).symm

end Packet

end RankCompetition.NR01.Odd.Slice
