module

public import RankCompetition.NR01.ShadowGapEquation

/-!
# A contiguous block contains at most three vertices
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

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)}

theorem avoid_row (g : F.Gate U t a b) (h : F.Push U t i j)
    (he : ¬incidentAt a i) : ¬incidentAt a j := by
  intro h'
  obtain ⟨c,hc,hs,_⟩ := F.same_ratio g h
  have h0 := hs a g.left
  rw [(zero_at F.size).mpr h'] at h0
  exact he ((zero_at F.size).mp ((mul_eq_zero.mp h0.symm).resolve_left hc.ne'))

omit [NeZero n] in
theorem sum_dist (hne : i ≠ j) : (i-j).val + (j-i).val = n := by
  have h : i.val ≠ j.val := fun e => hne (Fin.ext e)
  have ht (x y : Fin n) (h : x.val < y.val) : (x-y).val = n-y.val+x.val ∧
      (y-x).val = y.val-x.val := by
    rw [Fin.val_sub,Fin.val_sub,Nat.mod_eq_of_lt (by omega),
      show n-x.val+y.val = n+(y.val-x.val) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl,rfl⟩
  rcases lt_or_gt_of_ne h with h|h
  · have := ht i j h;omega
  have := ht j i h;omega

theorem short_block (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (hu : U.card = d+1) (h : Stretch (F.block U) a b) :
    (b-a).val ≤ 3 := by
  by_contra! hm
  have hle := (short_run h).trans (F.card_block hu)
  obtain ⟨t,g⟩ := F.closing hu h
  obtain ⟨y,hy⟩ := F.push_exists g (h.ends F.size).2.1
  have ha : ¬incidentAt a (a+1+1) :=
    fun e => e.elim (cyclic_step F.size a).2.symm (cyclic_step F.size (a+1)).1.symm
  have hb : ¬incidentAt b (a+1+1) := by
    have ht := (dist_step F.size a).2
    rintro (he|he)
    · rw [he] at ht;omega
    rw [he,show b+1-a = b-a+1 by abel,Fin.val_add,Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt (by omega)] at ht
    omega
  have hne : y ≠ a := fun e => F.avoid_row g hy ha (Or.inl e)
  have hp := past_start hne
  have hlt : (b-a).val < (y-a).val := lt_of_not_ge
    (fun he => F.push_away g hy (h.run _ hp he))
  have h1 : (y-a).val ≠ (b-a).val+1 := by
    intro he
    apply F.avoid_row g.swap hy hb
    apply Or.inr
    suffices h' : y-a=b+1-a from sub_left_inj.mp h'
    apply Fin.ext
    rw [he,show b+1-a = b-a+1 by abel,Fin.val_add,Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt (by omega)]
  have h2 := sum_dist hne
  have h3 := past_start (Ne.symm hne)
  exact terminal_equation hn hm (by omega) (by omega) (by omega) (F.push_det g hy)

theorem dist_three (hn : 35 ≤ n) (a : Fin n) : (a+1+1+1-a).val = 3 := by
  rw [show a+1+1+1-a = (a+1+1-a)+1 by abel,
    Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),
    (dist_step (by omega) a).2,Nat.mod_eq_of_lt (by omega)]

theorem run_shapes (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (hu : U.card = d+1) (h : Stretch (F.block U) a b) :
    b = a+1+1 ∧ F.block U = {a+1,a+1+1} ∨
      b = a+1+1+1 ∧ F.block U = {a+1,a+1+1,a+1+1+1} := by
  have hle := F.short_block hn hsize hu h
  have hlow := h.len
  obtain ⟨h1,h2⟩ := dist_step F.size a
  have h3 := dist_three hn a
  have eq (i j : Fin n) : i = j ↔ (i-a).val = (j-a).val :=
    ⟨fun e => e ▸ rfl,fun e => sub_left_inj.mp (Fin.ext e)⟩
  rcases show (b-a).val = 2 ∨ (b-a).val = 3 by omega with he|he
  · refine Or.inl ⟨(eq b _).mpr (he.trans h2.symm),?_⟩
    ext i
    rw [F.block_inside hu h,mem_insert,mem_singleton,eq i (a+1),eq i (a+1+1)]
    omega
  refine Or.inr ⟨(eq b _).mpr (he.trans h3.symm),?_⟩
  ext i
  rw [F.block_inside hu h,mem_insert,mem_insert,mem_singleton,
    eq i (a+1),eq i (a+1+1),eq i (a+1+1+1)]
  omega

end Joint

end RankCompetition.NR01.Odd.Cubic
