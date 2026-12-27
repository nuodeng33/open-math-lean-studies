module

public import LogRank.WeightedRank

/-!
Use a stable input before taking powers. The exponent on the
initial potential absorbs all the strip queries on the output.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Unified

open ProductGrowth Dilute Exceptional LogRank.Positive

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {H L n : ℕ}

def effort (H : ℕ) := 2^38*H^9

theorem effort_bound (hn : 0 < n) (hh : n ≤ H) :
    2*(4*budget H*n)*(price H+n+1) ≤ effort H := by
  have hp := hn.trans_le hh
  have hu : n ≤ H^6 := hh.trans (by
    simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 6))
  have ht : price H+n+1 ≤ 2^27*H^6 := by unfold price; omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left (4*budget H) hh)) ht).trans ?_
  unfold budget effort
  nlinarith only [Nat.zero_le (H^9)]

theorem big_input (hs : Stable f H (effort H)) (hr : 2 ≤ (bitMatrix f).rank)
    (hp : 0 < H) :
    H^8 ≤ (bitMatrix f).rank ∧ budget H ≤ (bitMatrix f).rank ∧
      3 ≤ (bitMatrix f).rank := by
  let _ := hs.left
  let _ := hs.right
  have hz : Stable f 0 (effort H) := (stable_zero_iff _ _).mpr hs.rank
  have hb : effort H ≤ (bitMatrix f).rank + 2 :=
    le_of_not_gt fun hl => hr.not_gt (Nat.lt_succ_of_le (Sparse.low_rank hz hl))
  have h₂ := Nat.pow_le_pow_right hp (by decide : 2 ≤ 9)
  have h₈ := Nat.pow_le_pow_right hp (by decide : 8 ≤ 9)
  have := pow_pos hp 9
  unfold budget
  unfold effort at hb
  omega

theorem guarded_power (hs : Stable f H (effort H)) (hr : 2 ≤ (bitMatrix f).rank)
    (hl : height (bitMatrix f).rank ≤ L) (hn : 0 < n) (hh : 2*n*L ≤ H) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → I → Bool),
      let s := (bitMatrix g).rank
      Function.swap g = g ∧ H^8 ≤ s ∧ height s ≤ 2*n*L ∧ Guard g H ∧ Universal g (2^n) s := by
  let _ := hs.left
  let _ := hs.right
  have ht := (height_pos _).trans_le hl
  have h₁ : n ≤ H := (show n ≤ 2*n by omega).trans
    ((Nat.le_mul_of_pos_right _ ht).trans hh)
  have hp := hn.trans_le h₁
  have ha : 0 < effort H := by unfold effort; positivity
  have hm : 0 < 4*budget H*n := by unfold budget; positivity
  have hc := effort_bound hn h₁
  have hx := keeps_of_stable hs hr hm hc
  have hy := keeps_of_stable hs.swap (by rwa [swap_rank]) hm hc
  rw [show 2*(4*budget H*n) = 8*budget H*n by ring] at hx hy
  obtain ⟨h₈,hb,hr'⟩ := big_input hs hr hp
  obtain ⟨I,_,_,g,he,hg,hk,hu,hw⟩ := mirrors_with_support
    (from_stability hs ha hl) (from_stability hs.swap ha (by rwa [swap_rank])) hr' hn hx hy
  have hs' : (bitMatrix f).rank ≤ (bitMatrix g).rank := by
    rw [hg]
    simpa only [pow_one] using
      Nat.pow_le_pow_right (show 0 < (bitMatrix f).rank by omega) (by omega : 1 ≤ 2*n)
  have hh' : height (bitMatrix g).rank ≤ 2*n*L := by
    rw [hg]
    exact (height_power (by omega) (by omega)).trans (Nat.mul_le_mul_left _ hl)
  exact ⟨I,inferInstance,inferInstance,g,he,h₈.trans hs',hh',
    ⟨hb.trans hs',hh'.trans hh,retains_of_copies hk hn,hw.weaken (by
      rw [← Nat.mul_assoc,pow_two]; exact Nat.mul_le_mul_right _ hh)⟩,hu⟩

end LogRank.Unified
