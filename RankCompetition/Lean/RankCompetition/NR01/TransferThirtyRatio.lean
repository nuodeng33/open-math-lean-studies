module

public import RankCompetition.NR01.TransferThirtyOutside
public import RankCompetition.NR01.TransferThirtyWindow
public import RankCompetition.NR01.TransferThirtyRatioTest

/-! On a terminal triple, the middle moves determine the
value of each coefficient needed in the joint identity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {u v : Site} {k l : Label}

lemma Side.Step.label {A : Side} (h : A.Step u v k) (h' : A.Step u v l) : k = l :=
  (mem_insert.mp (h'.2.2 h.2.1)).resolve_right h.1

namespace Block

variable (P : Block F)

lemma middle_turn (hc : P.C = {0,28,29}) (hz : F.Y.Step 0 3 (P.tag 0)) :
    ∃ k, F.X.Step 0 1 k ∧ F.X.Step 29 14 k := by
  obtain ⟨m,hx,hy,hy',_,hm⟩ := P.gate hz
  have hn : 1 ∉ P.C := by rw [hc];decide
  have hi : 29 ∈ P.C := by rw [hc];decide
  obtain ⟨j,hj⟩ := F.X.next (P.missing hn hx hy hi)
  have ht := P.aligned_move hz hy hy' hi hj
  rw [show (3:Site).val = 3 by rfl,show (29:Site).val = 29 by rfl] at ht
  have he := unique_middle hj.ne ht
  exact ⟨m,hm,he ▸ hj⟩

lemma middle_allowed (hc : P.C = {0,28,29}) (hz : F.Y.Step 0 3 (P.tag 0))
    (hu : F.X.Step 0 3 l) (hv : F.X.Step 29 v l) : allowed v.val := by
  have hh := P.outside P.zero (by rw [hc];decide) hu
  have hn := P.external hh hv
  rw [hc] at hn
  simp only [mem_insert,mem_singleton,Fin.ext_iff] at hn
  have hi : 29 ∈ P.C := by rw [hc];decide
  have h₃ : v.val ≠ 3 := by
    intro he
    have ht : v = 3 := Fin.ext he
    subst v
    have hm := P.kept hi (by rw [hc];decide) hv
    have he := (mem_insert.mp (hu.2.2 hm)).resolve_right (P.other hi P.zero (by decide))
    exact hv.1 (he ▸ P.tag_mem hi)
  have h₄ : v.val ≠ 14 := by
    intro he
    have ht : v = 14 := Fin.ext he
    subst v
    obtain ⟨m,hm,hm'⟩ := P.middle_turn hc hz
    rw [hv.label hm'] at hu
    exact (by decide : (3:Site) ≠ 1) (hu.unique hm)
  exact ⟨by omega,by omega,h₃,h₄⟩

lemma terminal_ratio (hc : P.C = {0,28,29}) (hz : F.Y.Step 0 3 (P.tag 0))
    (hu : F.X.Step 0 3 l) : ∃ v, allowed v.val ∧ Ratio (P.factor 0 3) v := by
  have hi : 29 ∈ P.C := by rw [hc];decide
  have hh := P.outside P.zero (by rw [hc];decide) hu
  obtain ⟨v,hv⟩ := F.X.next (P.absent hh hi)
  refine ⟨v,P.middle_allowed hc hz hu hv,?_⟩
  have hj : 2 ∈ P.D := P.sparse hi (Or.inr (by decide))
  have ha := P.along P.zero P.pair.2 hu
  have hb := P.along P.zero hj hu
  have hd := P.along hi P.pair.2 hv
  have he := P.along hi hj hv
  rw [(zeros (0+1)).mpr (.inr (by decide)),mul_zero,zero_add] at ha
  rw [zero_add] at hb
  rw [(zeros (29+1)).mpr (.inl (by decide)),mul_zero,zero_add] at hd
  rw [(zeros (29+2)).mpr (.inr (by decide)),mul_zero,zero_add] at he
  change value 4 = _ at ha
  change value 5 = _ at hb
  rw [Ratio,hb,ha,hd,he]
  ring

end Block

end RankCompetition.NR01.Odd.Thirty
