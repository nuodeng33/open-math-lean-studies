module

public import LogRank.SlopeBase

/-! A single threshold suffices at every larger split length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slope

open Refine Rounds Real

variable {a m d p s k B : ℕ}

private theorem lengths (hm : m ≤ k) (hk : 1 ≤ k) (hb : 2^(256*k) ≤ B) :
    lastLength m k + lastLength m k + 1 ≤ B := by
  rw [length_eq]
  have h : 4^m*k ≤ 2^(2*m+k) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have hr : 2^(2*m+k+2) ≤ B :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans hb
  rw [pow_add] at hr
  have hl : 1 ≤ 2^(2*m+k) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem calls (hm : m ≤ k) (hk : 1 ≤ k) (hb : 2^(256*k) ≤ B) :
    2*k*m ≤ B := by
  have h : 2*k*m ≤ 2^1*2^k*2^k :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
      (hm.trans Nat.lt_two_pow_self.le)
  rw [← pow_add,← pow_add] at h
  exact h.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hb)

private theorem capacity (hp : 1 ≤ p) (hb : 2^(256*(8000000*p)) ≤ B) :
    2*(34627200*p)+1034 ≤ B :=
  (show 2*(34627200*p)+1034 ≤ 256*(8000000*p) by omega).trans
    (Nat.lt_two_pow_self.le.trans hb)

private theorem root (ha : a^1000 ≤ s) :
    ∃ c : ℝ, (a:ℝ) ≤ c ∧ c^1000 = (s:ℝ) := by
  let c := (s:ℝ)^((1:ℝ)/1000)
  have hc : c^1000 = (s:ℝ) := by
    unfold c
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg s)]
    norm_num
  refine ⟨c,?_,hc⟩
  apply le_of_pow_le_pow_left₀ (by decide : (1000:ℕ) ≠ 0) (by unfold c; positivity)
  rw [hc]
  exact_mod_cast ha

private theorem room {c : ℝ} (hc : 64000000 ≤ c) (hroot : c^1000 = (s:ℝ))
    (hs : p ≤ s) : 8*(((8000000*p:ℕ):ℝ)) ≤ c^1001 := by
  rw [Nat.cast_mul,show (1001:ℕ) = 1000+1 by decide,pow_succ',hroot]
  have hp : (p:ℝ) ≤ s := by exact_mod_cast hs
  rw [← mul_assoc]
  exact mul_le_mul (by norm_num; exact hc) hp (Nat.cast_nonneg p)
    (le_trans (by norm_num) hc)

private theorem outlay (hp : 1 ≤ p) :
    256*(8000000*p) ≤ 8192*(34627200*p+3) := by omega

private theorem exponent (hp : 1 ≤ p) (hd : 8192*(34627200+3) ≤ d) :
    8192*(34627200*p+3) ≤ d*p :=
  le_trans (by omega) (Nat.mul_le_mul_right p hd)

private theorem many {n : ℕ} (hn : n ≠ 0) (ha : 64000000 ≤ a) (hp : a^n ≤ p) :
    5000 ≤ p :=
  (show 5000 ≤ 64000000 by decide).trans (ha.trans ((Nat.le_self_pow hn a).trans hp))

/-- All threshold powers are kept symbolic until the final specialization. -/
private theorem sufficient (hd : 8192*(34627200+3) ≤ d) (ha : 64000000 ≤ a) :
    ∃ n : ℕ, ∀ p s B : ℕ, n ≤ p → Parameters p s B →
      ∃ (k : ℕ) (c : ℝ), Settings p s B k c := by
  refine ⟨max (2^d) (a^1000),?_⟩
  intro p s B hn h
  obtain ⟨hdp,hap⟩ := max_le_iff.mp hn
  have hs : p ≤ s := le_trans (Nat.le_mul_of_pos_left _ (by decide)) h.scale
  have hp : 5000 ≤ p := many (by decide : (1000:ℕ) ≠ 0) ha hap
  have hres : 2^(8192*(34627200*p+3)) ≤ B := by
    rw [h.power]
    apply (Nat.pow_le_pow_right (by decide) (exponent h.pos hd)).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hdp.trans hs) _
  have hb := (Nat.pow_le_pow_right (by decide) (outlay h.pos)).trans hres
  obtain ⟨c,hc,hr⟩ := root (hap.trans hs)
  have hc' : 64000000 ≤ c := (show (64000000:ℝ) ≤ a by exact_mod_cast ha).trans hc
  have hm := Nat.mul_le_mul_right p (by decide : 8001 ≤ 8000000)
  have hk := h.pos.trans (Nat.le_mul_of_pos_left p (by decide : 0 < 8000000))
  exact ⟨8000000*p,c,h,hp,le_rfl,(by norm_num : (1000:ℝ) ≤ 64000000).trans hc',hr,
    room hc' hr hs,by exact_mod_cast hb,hres,capacity h.pos hb,
    lengths hm hk hb,calls hm hk hb⟩

theorem feasible :
    ∃ n : ℕ, ∀ p s B : ℕ, n ≤ p → Refine.Parameters p s B →
      ∃ (k : ℕ) (c : ℝ), Settings p s B k c :=
  sufficient le_rfl le_rfl

end LogRank.Slope
