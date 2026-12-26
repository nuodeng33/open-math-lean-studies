module

public import RankCompetition.NR01.ShadowPressure

/-!
# Three-row tests near a fixed edge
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

variable {U V : Finset (Fin r)} {e : Fin n}

/-- A string of visible pivots, indexed by the initial side of any
prospective interval through the chosen edge. -/
def Good (e : Fin n) : Prop :=
  ∀ a, 0 < (e-a).val → (e-a).val ≤ d → a ∉ F.Y ∧ a+1+1 ∉ F.X

theorem good_clean (hd : 2 ≤ d) (g : F.Good e) :
    ∃ U, F.Clean U e := by
  obtain ⟨U,hu,h1,h2⟩ := F.edge_set e
  refine ⟨U,hu,h1,h2,?_,?_⟩
  · have h := (dist_step F.size (e-1-1)).2
    rw [sub_add_cancel,sub_add_cancel] at h
    simpa using (g (e-1-1) (by omega) (by omega)).2
  have h := (dist_step F.size (e-1)).1
  rw [sub_add_cancel] at h
  simpa using (g (e-1) (by omega) (by omega)).2

theorem good_start (hs : 2*(d+1) < n) (g : F.Good e) (h : F.Clean U e)
    (hr : Stretch (F.block U) a b) : a ∉ F.Y ∧ a+1+1 ∉ F.X := by
  have h3 := (short_run hr).trans (F.card_block h.size)
  obtain ⟨hp,hp'⟩ := F.inside h hr h.first
  obtain ⟨_,hq⟩ := F.inside h hr h.second
  rw [show e+1-a = e-a+1 by abel,Fin.val_add,Fin.val_one',
    Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt (by omega)] at hq
  exact g a hp (by omega)

theorem short_at (hn : 35 ≤ n) (hsize : 2*(d+1) < n) (hg : F.Good e)
    (h : F.Clean U e) (hs : Stretch (F.block U) a b) : (b-a).val ≤ 3 := by
  by_contra! hm
  obtain ⟨ha',hc⟩ := F.good_start hsize hg h hs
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

theorem local_shapes (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (hg : F.Good e) (hu : F.Clean U e) (h : Stretch (F.block U) a b) :
    b = a+1+1 ∧ F.block U = {a+1,a+1+1} ∨
      b = a+1+1+1 ∧ F.block U = {a+1,a+1+1,a+1+1+1} := by
  have hle := F.short_at hn hsize hg hu h
  have hlow := h.len
  obtain ⟨h1,h2⟩ := dist_step F.size a
  have h3 := Joint.dist_three hn a
  have eq (i j : Fin n) : i = j ↔ (i-a).val = (j-a).val :=
    ⟨fun e => e ▸ rfl,fun e => sub_left_inj.mp (Fin.ext e)⟩
  have he' {i : Fin n} : i ∈ F.block U ↔ 0 < (i-a).val ∧ (i-a).val ≤ (b-a).val :=
    ⟨F.inside hu h,fun e => h.run _ e.1 e.2⟩
  rcases show (b-a).val = 2 ∨ (b-a).val = 3 by omega with he|he
  · refine Or.inl ⟨(eq b _).mpr (he.trans h2.symm),?_⟩
    ext i
    rw [he',mem_insert,mem_singleton,eq i (a+1),eq i (a+1+1)]
    omega
  refine Or.inr ⟨(eq b _).mpr (he.trans h3.symm),?_⟩
  ext i
  rw [he',mem_insert,mem_insert,mem_singleton,
    eq i (a+1),eq i (a+1+1),eq i (a+1+1+1)]
  omega

end Restricted

end RankCompetition.NR01.Odd.Cubic
