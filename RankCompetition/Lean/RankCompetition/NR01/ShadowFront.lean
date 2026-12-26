module

public import RankCompetition.NR01.ShadowPairWide

/-!
# A gain at the second point of a block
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


variable {U : Finset (Fin r)} {p : Fin r}

theorem left_limit (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (h : F.Clean U (a+1)) (hs : Stretch (F.block U) a b)
    (ha' : a ∉ F.Y) : (b-a).val ≤ 3 := by
  by_contra! hm
  have hc := h.right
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

theorem front_gain (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (hl : i ∉ F.X) (hr : i+1 ∉ F.X) (ha : i-1 ∉ F.Y) (hi : ¬F.Turn i)
    (hc : F.Center U (i+1)) (hp : p ∉ F.A (i+1)) (hpu : p ∈ U) : F.Gain (i+1) p := by
  obtain ⟨hu,h₁,h₂,h₃⟩ := hc
  rw [add_sub_cancel_right] at h₁
  have h : F.Clean U i := ⟨hu,h₁,h₂,hl,hr⟩
  obtain ⟨a,b,hs⟩ := stretch_exists F.size
    (lt_of_le_of_lt (F.card_block hu) (by omega)) h₁ h₂
  obtain ⟨h1,h2⟩ := F.inside h hs h₁
  have hia : i = a+1 := by
    have he := back_dist F.size h1
    by_contra ne
    have hp' := Joint.past_start ne
    rw [show i-(a+1) = i-1-a by abel] at he hp'
    exact hi ⟨U,hu,hs.run _ hp' (by omega),h₁,h₂⟩
  subst i
  rw [add_sub_cancel_right] at ha
  have hle := F.left_limit hn hsize h hs ha
  have he : b = a+1+1+1 := by
    have := F.inside h hs h₃
    have := Joint.dist_three hn a
    exact sub_left_inj.mp (Fin.ext (by omega : (b-a).val = (a+1+1+1-a).val))
  subst b
  obtain ⟨t,g,hu',hv'⟩ := F.close_pair h hs ha
  exact F.local_gain hn g hu' hv' hp hpu h₂ hr
end Restricted

end RankCompetition.NR01.Odd.Cubic
