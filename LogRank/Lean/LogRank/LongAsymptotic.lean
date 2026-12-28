module

public import LogRank.LongAsymptoticPower

/-! Optimizing the long-round power bound gives a uniform three-quarter exponent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

variable {D r m : ℕ}
set_option exponentiation.threshold 20000

def longConstant : ℝ := 782000

theorem longConstant_pos : 0 < longConstant := by norm_num [longConstant]

/-- Choose the first positive index whose successor threshold exceeds the rank.
At index one the elementary bound covers all small ranks, including zero. -/
theorem long_index
    (h : ∀ m v : ℕ, 1 ≤ m → 2^(32768*(m+1)^2) ≤ v → r ≤ (v^(m+1))^m →
      D ≤ (v^(m+1))^8500)
    (h0 : D ≤ r+1) :
    ∃ m : ℕ, 1 ≤ m ∧ r+1 ≤ 2^(262144*(m+1)^4) ∧ D^m ≤ (r+1)^17000 := by
  let P (m : ℕ) := 1 ≤ m ∧ r < 2^(262144*(m+1)^4)
  have hex : ∃ m, P m := by
    refine ⟨r+1,by omega,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) ?_)⟩
    have ht := Nat.le_self_pow (by decide : 4 ≠ 0) (r+1+1)
    omega
  classical
  let m := Nat.find hex
  have hs : P m := Nat.find_spec hex
  obtain ⟨hm,hu⟩ := hs
  refine ⟨m,hm,hu,?_⟩
  by_cases he : m = 1
  · rw [he,pow_one]
    exact h0.trans (Nat.le_self_pow (by decide) _)
  have hl : 2^(262144*m^4) ≤ r := by
    by_contra! ht
    apply Nat.find_min hex (show m-1 < m by omega)
    exact ⟨by omega, by rwa [Nat.sub_add_cancel hm]⟩
  exact (long_power h hm hl).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)

/-- The successor threshold controls the fourth root of the shifted logarithm. -/
theorem long_root_log (hm : 1 ≤ m) (hr : r+1 ≤ 2^(262144*(m+1)^4)) :
    (1+Real.log ((r:ℝ)+1)) ^ ((1:ℝ)/4) ≤ 46*(m:ℝ) := by
  have hl : 0 ≤ Real.log ((r:ℝ)+1) := Real.log_nonneg (by simp)
  have hc : (r:ℝ)+1 ≤ (2:ℝ)^(262144*(m+1)^4) := by exact_mod_cast hr
  have ht := Real.log_le_log (by positivity) hc
  rw [Real.log_pow] at ht
  have hb : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  have ha : 1+262144*(m+1)^4 ≤ (46*m)^4 := by
    have he := Nat.pow_le_pow_left (by omega : m+1 ≤ 2*m) 4
    have hp := Nat.le_self_pow (by decide : 4 ≠ 0) m
    rw [mul_pow] at he ⊢
    norm_num at he ⊢
    omega
  have hu : 1+Real.log ((r:ℝ)+1) ≤ (46*(m:ℝ))^4 := by
    apply le_trans _ (show 1+((262144*(m+1)^4 : ℕ):ℝ) ≤ (46*(m:ℝ))^4 by exact_mod_cast ha)
    exact add_le_add_right (ht.trans (mul_le_of_le_one_right (by positivity) hb)) 1
  apply (Real.rpow_le_rpow (by positivity) hu (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq
  rw [one_div]
  exact Real.pow_rpow_inv_natCast (by positivity) (by decide : (4:ℕ) ≠ 0)

theorem long_real
    (h : ∀ m v : ℕ, 1 ≤ m → 2^(32768*(m+1)^2) ≤ v → r ≤ (v^(m+1))^m →
      D ≤ (v^(m+1))^8500)
    (h0 : D ≤ r+1) :
    (D:ℝ) ≤ Real.exp (longConstant * (1+Real.log ((r:ℝ)+1)) ^ ((3:ℝ)/4)) := by
  by_cases hd : D = 0
  · rw [hd,Nat.cast_zero]
    exact (Real.exp_pos _).le
  obtain ⟨m,hm,hr,hp⟩ := long_index h h0
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hd' : 0 < (D:ℝ) := by positivity
  have hc : (D:ℝ)^m ≤ ((r:ℝ)+1)^17000 := by exact_mod_cast hp
  have ht := Real.log_le_log (by positivity) hc
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at ht
  let L := 1+Real.log ((r:ℝ)+1)
  have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by simp))
  have hs : L = L^((1:ℝ)/4) * L^((3:ℝ)/4) := by
    rw [← Real.rpow_add hL,show (1:ℝ)/4+3/4 = 1 by norm_num,Real.rpow_one]
  apply (Real.log_le_iff_le_exp hd').mp
  apply le_of_mul_le_mul_left _ hm'
  calc
    _ ≤ 17000 * Real.log ((r:ℝ)+1) := ht
    _ ≤ 17000 * L := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num)
    _ = 17000 * (L^((1:ℝ)/4) * L^((3:ℝ)/4)) := congrArg (17000 * ·) hs
    _ ≤ 17000 * (46*(m:ℝ) * L^((3:ℝ)/4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (long_root_log hm hr)
        (by positivity)) (by norm_num)
    _ = (m:ℝ) * (longConstant * L^((3:ℝ)/4)) := by unfold longConstant; ring

end LogRank.Rounds
