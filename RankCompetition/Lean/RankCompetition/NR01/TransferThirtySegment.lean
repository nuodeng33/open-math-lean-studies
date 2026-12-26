module

public import RankCompetition.NR01.TransferThirtyWindow
public import RankCompetition.NR01.TransferThirtyRotate

/-! For a block with an adjacent pair, every gap of length
larger than one has length greater than half the circle.
At the right end of the resulting segment the final row
is fixed by reading the opposite orientation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

namespace Block

variable {F : System} {i j z : Site} (P : Block F)

lemma move_touch (hi : i ∈ P.C) (hp : P.Touch) : (P.move hi).Touch := by
  obtain ⟨j,hj,hj'⟩ := hp
  refine ⟨j-i,(P.move_c hi).mpr ?_,(P.move_c hi).mpr ?_⟩
  · rw [sub_add_cancel];exact hj
  rw [show j-i+1+i = j+1 by abel];exact hj'

lemma reflect_touch (hp : P.Touch) : P.reflect.Touch := by
  obtain ⟨j,hj,hj'⟩ := hp
  refine ⟨0-(j+1),P.reflect_c.mpr ?_,P.reflect_c.mpr ?_⟩
  · rw [sub_sub_cancel];exact hj'
  rw [show 0-(0-(j+1)+1) = j by abel];exact hj

lemma gap (hp : P.Touch) (hn : 1 ∉ P.C) (hi : i ∈ P.C) (hne : i ≠ 0) : 16 ≤ i.val := by
  obtain ⟨w,hw⟩ := P.advance
  have hu := P.short hp hn hw
  have hv := P.limit hn hw hi hne
  omega

lemma follows (hp : P.Touch) (hn : 1 ∉ P.C) (hi : i ∈ P.C) (hne : i ≠ 0) : i+1 ∈ P.C := by
  by_contra hh
  have hu := P.gap hp hn hi hne
  have ha : 1 ∉ (P.move hi).C := by rw [P.move_c,add_comm];exact hh
  have hb : 0-i ∈ (P.move hi).C := by rw [P.move_c,sub_add_cancel];exact P.zero
  have hv := (P.move hi).gap (P.move_touch hi hp) ha hb (sub_ne_zero.mpr hne.symm)
  rw [Fin.val_sub] at hv
  change 16 ≤ (30-i.val+0)%30 at hv
  omega

lemma segment (hp : P.Touch) (hn : 1 ∉ P.C) :
    ∃ a : Site, 16 ≤ a.val ∧ a.val ≤ 28 ∧ ∀ j, j ∈ P.C ↔ j = 0 ∨ a ≤ j := by
  let S := P.C.erase 0
  have hc : 3 ≤ P.C.card := P.many
  have hs : 2 ≤ S.card := by unfold S;rw [card_erase_of_mem P.zero];omega
  have hS : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hS
  have ha : a ∈ S := min'_mem S hS
  have hm := P.gap hp hn (mem_erase.mp ha).2 (mem_erase.mp ha).1
  have hh (i : Site) (hi : i ∈ S) : a ≤ i := min'_le _ _ hi
  have hlt : a.val ≤ 28 := by
    by_contra! ht
    have hx : S ⊆ {a} := fun j hj => mem_singleton.mpr (by apply Fin.ext;have : a.val ≤ j.val := hh j hj;omega)
    have hy := card_le_card hx
    rw [card_singleton] at hy
    omega
  refine ⟨a,hm,hlt,fun j => ⟨fun h => ?_,?_⟩⟩
  · exact or_iff_not_imp_left.mpr fun he => hh j (mem_erase.mpr ⟨he,h⟩)
  rintro (rfl|hj)
  · exact P.zero
  have hu (n : ℕ) : ∀ k : Site, k.val = a.val+n → k ∈ P.C := by
    induction n with
    | zero =>
      intro k he
      rw [show k = a from Fin.ext he]
      exact (mem_erase.mp ha).2
    | succ n ih =>
      intro k he
      let l : Site := ⟨a.val+n,by omega⟩
      have hl : l.val = a.val+n := rfl
      have hk : k = l+1 := by
        apply Fin.ext
        rw [Fin.val_add,show (1:Site).val = 1 by rfl]
        omega
      rw [hk]
      exact P.follows hp hn (ih l hl) (by rw [Ne,Fin.ext_iff];omega)
  exact hu (j.val-a.val) j (by rw [Fin.le_def] at hj;omega)

lemma final_row (hp : P.Touch) (hn : 1 ∉ P.C) (hz : F.Y.Step 0 z (P.tag 0))
    {a : Site} (ha : 16 ≤ a.val) (hc : ∀ j, j ∈ P.C ↔ j = 0 ∨ a ≤ j) :
    a.val+z.val = 31 := by
  have hi : a ∈ P.C := (hc _).mpr (.inr le_rfl)
  have hm := P.limit hn hz hi (by rw [Ne,Fin.ext_iff];omega)
  have hs := P.short hp hn hz
  let Q := (P.move hi).reflect
  have hq : Q.Touch := (P.move hi).reflect_touch (P.move_touch hi hp)
  have hn' : 1 ∉ Q.C := by
    unfold Q
    rw [(P.move hi).reflect_c,P.move_c,hc]
    change ¬((29:Site)+a = 0 ∨ a ≤ (29:Site)+a)
    simp only [Fin.ext_iff,Fin.le_def,Fin.val_add]
    omega
  have hy : 1-(z+a) ∈ Q.D := by
    unfold Q
    rw [(P.move hi).reflect_d,P.move_d,sub_sub_cancel,add_sub_cancel_right]
    exact P.member hz
  obtain ⟨w,hw⟩ := Q.advance
  have ht := Q.short hq hn' hw
  have hu : (1-(z+a)).val ≤ w.val := Q.last hw hy
  rw [Fin.val_sub,Fin.val_add,show (1:Site).val = 1 by rfl] at hu
  omega

end Block

end RankCompetition.NR01.Odd.Thirty
