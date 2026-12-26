module

public import RankCompetition.NR01.ShadowCleanRun

/-!
# A selected counterpart at the end of the run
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

namespace Restricted

variable {r d : ℕ} [NeZero n] (F : Restricted n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)} {e f : Fin n}

theorem close_pair (h : F.Clean U e) (hs : Stretch (F.block U) a b) (ha : a ∉ F.Y) :
    ∃ t, F.Fixed U t ∧ F.B a ⊆ U.erase t ∧ F.B b ⊆ U.erase t := by
  have hx := (hs.ends F.size).1
  obtain ⟨t,g,_,he⟩ := F.terminal h.size hx hs.before (a := a) (Or.inr rfl) (Or.inl rfl)
  obtain ⟨s,hsm,hsn,_⟩ := F.missing h.size hx
  have hsn' : s ∉ F.B a := fun e => hsn (F.B_right a e)
  have hst : s ≠ t := fun e => hsn (e.symm ▸ g.fixed _ hx)
  obtain ⟨f,hf,hsub⟩ := F.counterpart ha hsn'
  have hsub' := hsub.trans (insert_subset (mem_erase.mpr ⟨hst,hsm⟩) he)
  have hle := F.limit h hs (hsub'.trans (erase_subset _ _))
  have hp := Joint.past_start hf
  have hm := hs.run _ hp hle
  have eq : f = b := by
    suffices hs : f-a = b-a from sub_left_inj.mp hs
    apply Fin.ext
    by_contra hn
    have hne : (f+1-a).val = (f-a).val + 1 := by
      rw [show f+1-a = f-a+1 by abel,Fin.val_add,Fin.val_one',
        Nat.mod_eq_of_lt (show 1 < n by have := F.size;omega),Nat.mod_eq_of_lt (by omega)]
    have hm' := hs.run (f+1) (by omega) (by omega)
    exact notMem_erase _ _ (hsub' (F.next_support hm hm' g))
  exact ⟨t,g,he,eq ▸ hsub'⟩

theorem push_det (g : F.Fixed U t) (h : F.Push U t i j)
    (ha : F.B a ⊆ U.erase t) (hb : F.B b ⊆ U.erase t) :
    chordDet (root a) (spin n * root a) (root b) (spin n * root b) (root i) (root j) = 0 ∧
      (¬incidentAt a i → ¬incidentAt a j) ∧ (¬incidentAt b i → ¬incidentAt b j) := by
  have hne : i ≠ j := fun e => F.push_away g h (e ▸ h.src)
  obtain ⟨c,hc,he⟩ := F.push_scales g h
  have h1 := F.transfer_zero g h he ha
  have h2 := F.transfer_zero g h he hb
  refine ⟨slack_lines hne (by rw [h1,h2];ring),?_,?_⟩
  · intro hn hx
    rw [(zero_at F.size).mpr hx] at h1
    exact hn ((zero_at F.size).mp ((mul_eq_zero.mp h1.symm).resolve_left hc.ne'))
  intro hn hx
  rw [(zero_at F.size).mpr hx] at h2
  exact hn ((zero_at F.size).mp ((mul_eq_zero.mp h2.symm).resolve_left hc.ne'))

theorem no_window (hn : 35 ≤ n) (hsize : 2*(d+1) < n) (hw : F.Wide)
    (h : F.Clean U e) (hs : Stretch (F.block U) a b)
    (ha' : a ∉ F.Y) (hc : a+1+1 ∉ F.X) : False := by
  have hm := F.long h hs hw
  have hle := (short_run hs).trans (F.card_block h.size)
  obtain ⟨t,g,hl,hr⟩ := F.close_pair h hs ha'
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

end Restricted

end RankCompetition.NR01.Odd.Cubic
