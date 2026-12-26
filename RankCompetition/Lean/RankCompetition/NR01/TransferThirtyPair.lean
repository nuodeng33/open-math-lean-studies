module

public import RankCompetition.NR01.TransferThirtyInternal
public import RankCompetition.NR01.TransferThirtyStar

/-! At a pair of consecutive positions of a block, the
opposite row must belong to a separated block. This
forces two moves, both using the same label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {a b : Site} {P : Block F}

namespace Block

lemma Separated.reflect (h : P.Separated a b) :
    P.reflect.Separated (0-b) (0-a) := by
  have ha := h.lo
  have hb := h.mid
  have hc := h.hi
  constructor
  · rintro ⟨i,hi,hj⟩
    apply h.apart
    exact ⟨0-(i+1),P.reflect_c.mp hj,by
      rw [show 0-(i+1)+1 = 0-i by abel];exact P.reflect_c.mp hi⟩
  · rw [P.reflect_c,sub_sub_cancel]
    exact h.second
  · rw [P.reflect_c,sub_sub_cancel]
    exact h.first
  all_goals simp only [Fin.val_sub,show (0:Site).val = 0 by rfl];omega

variable (P)

lemma reflect_tag : P.reflect.tag 0 = P.tag 0 := by
  have hh := P.reflect.tag_mem P.reflect.zero
  rw [show F.reflect.X.mask 0 = F.X.mask 0 by rfl,(P.tagged P.zero).2] at hh
  exact (mem_insert.mp hh).resolve_right (P.reflect.tagged P.reflect.zero).1

lemma middle (Q : Block F.swap) (hp : 1 ∈ P.C) : ¬Q.Touch := by
  intro h
  have hn : 1 ∉ Q.C := fun h' => P.next_conflict Q hp h'
  obtain ⟨z,hz⟩ := Q.advance
  have hv : 29 ∈ Q.C := by
    rcases Q.tail h hn hz with ⟨he,_⟩|⟨he,_⟩ <;> rw [he] <;> decide
  let R := (P.move hp).reflect
  let G := F.swap.reflect.swap
  have hm : common G.X P.base = R.C := by
    ext j
    rw [mem_common,mem_common]
    change P.base ⊆ F.X.mask (1-j) ↔ P.base ⊆ F.X.mask (0-j+1)
    rw [show 0-j+1 = 1-j by abel]
  let T : Block G := ⟨P.base,P.size,by rw [hm];exact R.zero,by rw [hm];exact R.many⟩
  apply Q.reflect.next_conflict T (Q.reflect_c.mpr hv)
  change 1 ∈ common G.X P.base
  rw [hm,(P.move hp).reflect_c,P.move_c]
  exact P.zero

lemma two_moves (hp : 1 ∈ P.C) :
    ∃ k u v, F.X.Step 0 u k ∧ F.X.Step 1 v k ∧
      15 ≤ u.val ∧ u.val ≤ 27 ∧ 4 ≤ v.val ∧ v.val ≤ 16 := by
  obtain ⟨Q⟩ := F.swap.block
  obtain ⟨i,j,h⟩ := Q.separate (P.middle Q hp)
  obtain ⟨u,hu⟩ := Q.advance
  obtain ⟨w,hw⟩ := Q.reflect.advance
  have ht := h.reflect.last_val hw
  rw [Q.reflect_tag] at hw
  have he := h.last_val hu
  obtain ⟨hl,hr,hs,ht'⟩ := split_bounds h.listed
  refine ⟨_,u,1-w,hu,hw,by omega,by omega,?_,?_⟩
  all_goals
    rw [Fin.val_sub,show (1:Site).val = 1 by rfl]
    simp only [Fin.val_sub,show (0:Site).val = 0 by rfl] at ht
    have hm := h.mid
    omega

end Block

end RankCompetition.NR01.Odd.Thirty
