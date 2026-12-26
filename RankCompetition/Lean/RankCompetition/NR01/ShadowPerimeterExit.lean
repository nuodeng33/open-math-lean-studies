module

public import RankCompetition.NR01.ShadowPerimeterChange

/-!
# An obstruction beginning at a specified side
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {e : Fin n} {U : Finset (Fin r)}

theorem start_here (hn : 3 ≤ n) {S : Finset (Fin n)} (ha : a ∉ S)
    (h1 : a+1 ∈ S) (h2 : a+1+1 ∈ S) : ∃ b, Stretch S a b := by
  obtain ⟨z,hz,hmin⟩ := Sᶜ.exists_min_image (fun x => (x-(a+1)).val)
    ⟨a,mem_compl.mpr ha⟩
  have hne := mem_compl.mp hz
  have hdist : z-1-a = z-(a+1) := by abel
  refine ⟨z-1,ha,by rw [sub_add_cancel];exact hne,?_,?_⟩
  · intro j hj hj'
    rw [hdist] at hj'
    by_contra h
    have := hmin j (mem_compl.mpr h)
    have := back_dist hn hj
    omega
  rw [hdist]
  by_contra! h
  have he : z-(a+1) = 0 ∨ z-(a+1) = 1 := by
    rw [Fin.ext_iff,Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp only [Fin.val_zero]
    omega
  rcases he with he|he
  · exact hne ((sub_eq_zero.mp he).symm ▸ h1)
  rw [sub_eq_iff_eq_add,add_comm] at he
  exact hne (he.symm ▸ h2)

theorem left_limit (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (h : F.Clean U e) (hs : Stretch (F.block U) a b)
    (hbnd : F.Band a) (ha' : F.dual.ready a) (hc : F.ready (a+1+1)) : (b-a).val ≤ 3 := by
  by_contra! hm
  have hle := (short_run hs).trans (F.card_block h.size)
  obtain ⟨t,g,hl,hr⟩ := F.close_pair h hs hbnd ha'
  obtain ⟨y,hy⟩ := F.push_exists g (hs.ends F.size).2.1 hc
  obtain ⟨hdet,hax,hbx⟩ := F.push_det g hy hl hr
  have ha : ¬incidentAt a (a+1+1) :=
    fun e => e.elim (cyclic_step F.size a).2.symm (cyclic_step F.size (a+1)).1.symm
  have hb : ¬incidentAt b (a+1+1) := by
    have ht := (dist_step F.size a).2
    rintro (he|he)
    · rw [he] at ht;omega
    rw [he,show b+1-a = b-a+1 by abel,Fin.val_add,Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt (by omega)] at ht
    omega
  have hne : y ≠ a := fun e => hax ha (Or.inl e)
  have hp := Joint.past_start hne
  have hlt : (b-a).val < (y-a).val := lt_of_not_ge
    (fun he => F.push_away g hy (hs.run _ hp he))
  have h1 : (y-a).val ≠ (b-a).val+1 := by
    intro he
    apply hbx hb
    apply Or.inr
    suffices h' : y-a=b+1-a from sub_left_inj.mp h'
    apply Fin.ext
    rw [he,show b+1-a = b-a+1 by abel,Fin.val_add,Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt (by omega)]
  have h2 := Joint.sum_dist hne
  have h3 := Joint.past_start (Ne.symm hne)
  exact terminal_equation hn hm (by omega) (by omega) (by omega) hdet

end Perimeter

end RankCompetition.NR01.Odd.Cubic
