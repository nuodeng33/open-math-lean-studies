module

public import LogRank.RefineAllDrift
public import LogRank.RefineAllShape

/-! Integer parameters for normalized rank caps, allowing different step counts and costs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rollover

open Finset Real
open scoped Classical
open Filter LogRankConjecture Refine
open Refine.All
variable {X Y : Type} {a b n k p q r : ℕ} {J : ℝ} {f : X → Y → Bool}

def power (a n : ℕ) := ((base (2^96) n)^n)^(a*n)

theorem bracket (ha : 4 ≤ a) (hp : 40 ≤ p) (hr : power a p ≤ r) :
    ∃ n : ℕ, p ≤ n ∧ power a n ≤ r ∧ r+1 ≤ power a (n+1) := by
  have ex : ∃ t : ℕ, r+1 ≤ power a (p+t) := by
    have h : r+1 ≤ base (2^96) (p+r) := le_trans (by omega) (le_max_right _ _)
    have hh : 0 < a*(p+r) := Nat.mul_pos (by omega) (by omega)
    exact ⟨r,(h.trans (Nat.le_self_pow (by omega : p+r ≠ 0) _)).trans
      (Nat.le_self_pow hh.ne' _)⟩
  have hu := Nat.find_spec ex
  have hn : Nat.find ex ≠ 0 := by
    intro he
    rw [he,Nat.add_zero] at hu
    exact (Nat.not_succ_le_self _) (hu.trans hr)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨p+t,Nat.le_add_right _ _,le_of_not_gt (Nat.find_min ex (m:=t) (by omega)),
    by rwa [ht] at hu⟩

theorem lower (hn : 40 ≤ n) (h : power a n ≤ r) :
    (a:ℝ)*n^2*log (base (2^96) n:ℝ) ≤ 2+log ((r:ℝ)+1) := by
  have hb := base_pos (by omega : 1 ≤ n) (2^96)
  have hu : ((base (2^96) n:ℝ)^n)^(a*n) ≤ (r:ℝ) := by
    unfold power at h
    exact_mod_cast h
  have hl := log_le_log (by positivity) (hu.trans (le_add_of_nonneg_right zero_le_one))
  rw [log_pow,log_pow] at hl
  push_cast at hl ⊢
  linarith only [hl]

theorem log_base : log (↑(2^96:ℕ):ℝ) = 96*log 2 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_ofNat]

theorem next_cap (hn : 40 ≤ n) : log (base (2^96) (n+1):ℝ)+2 ≤ 2*(n:ℝ) := by
  have hp : (40:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : 5000*(n+1) ≤ 2^96
  · rw [show base (2^96) (n+1) = 2^96 from max_eq_left h,log_base]
    linarith only [hp,log_two_lt_d9]
  have he : base (2^96) (n+1) = 5000*(n+1) := max_eq_right (by omega)
  have hl : log 5000 ≤ 13 * log 2 := by
    have hh := log_le_log (by norm_num : (0:ℝ) < 5000)
      (by norm_num : (5000:ℝ) ≤ 2^13)
    rwa [log_pow,Nat.cast_ofNat] at hh
  rw [he,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
    log_mul (by norm_num) (by positivity)]
  linarith only [hp,hl,log_two_lt_d9,log_le_sub_one_of_pos
    (by positivity : 0 < (n:ℝ)+1)]

end LogRank.Rollover
