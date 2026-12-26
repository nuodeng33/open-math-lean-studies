module

public import RankCompetition.NR01.TransferThirtyFour
public import RankCompetition.NR01.TransferThirtyRatio

/-! Consecutive blocks are ruled out by their terminal
coefficients. For separated blocks the first gap forces a
strictly smaller gap on the opposite side, which also
rules them out. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {a b z : Site}

namespace Block

variable (P : Block F)

lemma tail_three (hp : P.Touch) (hn : 1 ∉ P.C) (hz : F.Y.Step 0 z (P.tag 0)) :
    P.C = {0,28,29} ∧ z = 3 := by
  rcases P.tail hp hn hz with h|⟨h,_⟩
  · exact h
  exfalso
  apply P.reflect.no_four
  ext i
  rw [P.reflect_c,h]
  exact (by decide : ∀ j : Site, 0-j ∈ ({0,27,28,29}:Finset Site) ↔ j ∈ ({0,1,2,3}:Finset Site)) i

lemma opposite_three (Q : Block F.swap) (hp : P.Touch)
    (hz : F.Y.Step 0 3 (P.tag 0)) {w : Site} (hw : F.X.Step 0 w (Q.tag 0)) :
    Q.C = {0,28,29} ∧ w = 3 := by
  have hq : Q.Touch := by
    by_contra hh
    obtain ⟨i,j,h⟩ := Q.separate hh
    have hl := (split_bounds h.listed).1
    have hu := (h.neighbors (show F.swap.X.Adj 0 3 from ⟨_,hz⟩) (by decide) (by decide)).1
    exact (by decide : ¬4 ≤ (3:Site).val) (hl.trans hu)
  have hs : 1 ∉ Q.C := fun he => Q.middle P he hp
  exact Q.tail_three hq hs hw

lemma no_tail (hp : P.Touch) (hn : 1 ∉ P.C) : False := by
  obtain ⟨z,hz⟩ := P.advance
  obtain ⟨hc,rfl⟩ := P.tail_three hp hn hz
  obtain ⟨Q⟩ := F.swap.block
  obtain ⟨w,hw⟩ := Q.advance
  obtain ⟨hd,rfl⟩ := P.opposite_three Q hp hz hw
  obtain ⟨i,hi,hr⟩ := P.terminal_ratio hc hz hw
  obtain ⟨j,hj,ht⟩ := Q.terminal_ratio hd hw hz
  have he := P.joint Q hw hz
  rw [show (3:Site)+3 = 6 by decide] at he
  exact no_joint hi hj hr ht he

lemma no_touch : ¬P.Touch := by
  intro hp
  obtain ⟨i,hi,hn⟩ := P.end_exists
  apply (P.move hi).no_tail (P.move_touch hi hp)
  rw [P.move_c,add_comm]
  exact hn

end Block

theorem growing (n : ℕ) : ∀ {F : System} {P : Block F} {a b : Site},
    P.Separated a b → n ≤ a.val := by
  induction n with
  | zero => exact fun _ => Nat.zero_le _
  | succ n ih =>
    intro F P i j h
    obtain ⟨Q⟩ := F.swap.block
    obtain ⟨u,v,hq⟩ := Q.separate Q.no_touch
    obtain ⟨z,hz⟩ := P.advance
    have hm := h.last_val hz
    have hb := split_bounds h.listed
    have hl := (hq.neighbors (show F.swap.X.Adj 0 z from ⟨_,hz⟩) (by omega) (by omega)).2
    have ht := ih hq.reflect
    rw [Fin.val_sub,show (0:Site).val = 0 by rfl] at ht
    omega

theorem impossible (F : System) : False := by
  obtain ⟨P⟩ := F.block
  obtain ⟨i,j,h⟩ := P.separate P.no_touch
  exact (Nat.not_le.mpr i.isLt) (growing 30 h)

theorem no_width_nine (h : Factors (slack 30) 9) : False :=
  impossible (Classical.choice (realize h))

end RankCompetition.NR01.Odd.Thirty
