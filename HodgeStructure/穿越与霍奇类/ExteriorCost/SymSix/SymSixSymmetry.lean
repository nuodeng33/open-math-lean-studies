import SymSixResidual

namespace SymCost

open Finset

variable {x : Vec 6} {S : Finset (Vec 6)}

theorem three_count (ht : Three x) (hs : HasPerms x S) : 30 ≤ #S := by
  obtain ⟨i,j,k,h,l,e⟩ := ht
  exact three_values hs h l e

theorem three_mirror (ht : Three x) (hs : HasSigns x S) (hc : #S ≤ 32) (v : ℚ) :
    #(fibre x v)=#(fibre x (-v)) := by
  rw [← opposite_card]
  by_contra e
  let A := S.filter fun y => #(fibre y v) = #(fibre x v)
  let B := S.filter fun y => ¬ (#(fibre y v) = #(fibre x v))
  have hp : HasPerms x A := fun σ => mem_filter.mpr ⟨hs.1 σ,fibre_size x v σ⟩
  have hn : HasPerms (-x) B := fun σ =>
    mem_filter.mpr ⟨hs.2 σ, fun he => e (he.symm.trans (fibre_size (-x) v σ))⟩
  have ht' : Three (-x) := by
    obtain ⟨i,j,k,h,l,u⟩ := ht
    exact ⟨i,j,k,by simpa using h,by simpa using l,by simpa using u⟩
  have ha := three_count ht hp
  have hb := three_count ht' hn
  have hab : #A + #B = #S := card_filter_add_card_filter_not _
  omega

theorem three_one (hr : Residual x) (ht : Three x) (hs : HasSigns x S) (hc : #S ≤ 32)
    (i : Fin 6) (hi : x i ≠ 0) :
    #(fibre x (x i))=1 := by
  have he := three_mirror ht hs hc (x i)
  have hne : x i ≠ -(x i) := by intro e;apply hi;linarith only [e]
  have hu := pair_bound x hne
  have hh := card_pos.mpr (show (fibre x (x i)).Nonempty from ⟨_,mem_fibre.mpr rfl⟩)
  have h₂ : #(fibre x (x i)) ≠ 2 := by
    intro e
    have hx := two_cards hs.1 hne
    rw [← he,e] at hx
    exact (by decide : ¬ Nat.choose 6 2 * Nat.choose (6-2) 2 ≤ 32) (hx.trans hc)
  have h₃ : #(fibre x (x i)) ≠ 3 := fun e => hr.1 (central_opposite hi e (by omega))
  omega

theorem three_restrict (hr : Residual x) (ht : Three x) (hs : HasSigns x S)
    (hc : #S ≤ 32) (i : Fin 6) (hi : x i ≠ 0) (j : Fin 6) (hj : x j ≠ 0)
    (hij : j ≠ i) : x j = -x i := by
  have ha := three_one hr ht hs hc i hi
  have hb := three_one hr ht hs hc j hj
  have hh := three_mirror ht hs hc (x i)
  have hn : x j ≠ x i := fun he => hij (card_le_one.mp ha.le j
    (mem_fibre.mpr he) i (mem_fibre.mpr rfl))
  by_contra hneq
  let T : Finset ℚ := {x i, x j}
  have hw : -x i ∉ T := by
    have he : -x i ≠ x i := by intro e;apply hi;linarith only [e]
    simp [T,he,Ne.symm hneq]
  have hshade : shade x T=fibre x (x i) ∪ fibre x (x j) := by
    ext; simp [shade,T]
  have hd : Disjoint (fibre x (x i)) (fibre x (x j)) :=
    disjoint_left.mpr fun _ e f => hn ((mem_fibre.mp f).symm.trans (mem_fibre.mp e))
  have ht' := shade_split hs.1 hw
  rw [hshade,card_union_of_disjoint hd,← hh,ha,hb] at ht'
  exact (by decide : ¬ Nat.choose 6 (1+1)*Nat.choose (6-(1+1)) 1 ≤ 32) (ht'.trans hc)

theorem three_pair (hr : Residual x) (ht : Three x) (hs : HasSigns x S)
    (hc : #S ≤ 32) :
    ∃ i j, i ≠ j ∧ x j = -x i ∧ ∀ k, k ≠ i → k ≠ j → x k=0 := by
  have hz : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hr.2 ⟨0,0,fun j _ => h j⟩
  obtain ⟨i,hi⟩ := hz
  have ha := three_one hr ht hs hc i hi
  have he := three_mirror ht hs hc (x i)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(fibre x (-x i)) by omega)
  have hj' := mem_fibre.mp hj
  refine ⟨i,j,by intro e;subst j;apply hi;linarith only [hj'],hj',?_⟩
  intro k hki hkj
  by_contra hk
  have hu := three_restrict hr ht hs hc i hi k hk hki
  exact hkj (card_le_one.mp (by omega : #(fibre x (-x i)) ≤ 1) k (mem_fibre.mpr hu) j hj)

end SymCost
