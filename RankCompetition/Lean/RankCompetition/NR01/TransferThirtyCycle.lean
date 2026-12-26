module

public import RankCompetition.NR01.TransferThirtySparse
public import RankCompetition.NR01.TransferThirtyGaps

/-! Moving a separated block to its next position yields the
next ordered pair of gaps. Each such pair must pass the
ratio test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {a b z : Site} {P : Block F}

namespace Block.Separated

variable (h : P.Separated a b)

include h

lemma positions : P.C = {0,a,b} := by
  have ha := h.lo
  have hb := h.mid
  have hs : ({0,a,b} : Finset Site) ⊆ P.C :=
    insert_subset P.zero (insert_subset h.first (singleton_subset_iff.mpr h.second))
  refine (eq_of_subset_of_card_le hs ?_).symm
  rw [(P.sparse_count h.apart).1,show ({0,a,b}:Finset Site).card = 3 from
    card_eq_three.mpr ⟨0,a,b,by rw [Ne,Fin.ext_iff];omega,by rw [Ne,Fin.ext_iff];omega,
      by rw [Ne,Fin.ext_iff];omega,rfl⟩]

lemma last_val (hz : F.Y.Step 0 z (P.tag 0)) : z.val = 31-a.val := by
  have ha := h.lo
  have hb := h.mid
  have hl := P.limit (P.not_next h.apart) hz h.first (by rw [Ne,Fin.ext_iff];omega)
  have hu := P.member hz
  rw [(P.sparse_count h.apart).2,h.positions] at hu
  simp only [image_insert,image_singleton,mem_union,mem_insert,mem_singleton,
    Fin.ext_iff,Fin.val_sub,show (0:Site).val = 0 by rfl,show (1:Site).val = 1 by rfl] at hu
  omega

lemma moved_left : (b-a).val = b.val-a.val := by
  have hb := h.mid
  rw [Fin.val_sub]
  omega

lemma moved_right : (0-a).val = 30-a.val := by
  have ha := h.lo
  rw [Fin.val_sub,show (0:Site).val = 0 by rfl]
  omega

lemma cycle : (P.move h.first).Separated (b-a) (0-a) := by
  have ha := h.lo
  have hb := h.mid
  have hc := h.hi
  constructor
  · rintro ⟨i,hi,hj⟩
    apply h.apart
    exact ⟨i+a,(P.move_c h.first).mp hi,by
      rw [show i+a+1 = i+1+a by abel];exact (P.move_c h.first).mp hj⟩
  · rw [P.move_c,sub_add_cancel]
    exact h.second
  · rw [P.move_c,sub_add_cancel]
    exact P.zero
  · rw [h.moved_left];omega
  · rw [h.moved_left,h.moved_right];omega
  rw [h.moved_right];omega

lemma gap_three : 3 ≤ a.val := by
  obtain ⟨w,hw⟩ := P.advance
  have hy := h.last_val hw
  have hn : w.val ≠ 29 := fun he => P.not_next h.apart ((P.cut hw).mpr (Fin.ext he))
  have hh := h.lo
  omega

lemma across : mate (31-a.val) b.val = true := by
  obtain ⟨w,hw⟩ := P.advance
  rw [← h.last_val hw]
  exact P.mate_all (P.not_next h.apart) hw h.second

lemma listed : (a.val,b.val) ∈ triples := by
  have h₁ := h.across
  have h₂ := h.cycle.across
  have h₃ := h.cycle.cycle.across
  rw [h.cycle.moved_left,h.cycle.moved_right,h.moved_left,h.moved_right] at h₃
  have ha := h.lo
  have hb := h.mid
  rw [show 30-a.val-(b.val-a.val) = 30-b.val by omega] at h₃
  rw [h.moved_left,h.moved_right] at h₂
  have hu := h.cycle.gap_three
  have hv := h.cycle.cycle.gap_three
  rw [h.moved_left] at hu
  rw [h.cycle.moved_left,h.moved_left,h.moved_right,
    show 30-a.val-(b.val-a.val) = 30-b.val by omega] at hv
  apply split_table h.lo h.mid h.hi
  simp [splitTest,h.gap_three,hu,hv,h₁,h₂,h₃]

end Block.Separated

end RankCompetition.NR01.Odd.Thirty
