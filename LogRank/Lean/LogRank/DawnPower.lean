module

public import LogRank.DawnFourth

/-! A polynomial bound for the logarithm of the initial integer power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Real Refine.All

namespace Dawn

variable {a p r : ℕ}

theorem log_base (hp : 40 ≤ p) : log (base (2^96) p:ℝ) ≤ 2*(p:ℝ) := by
  have hb := base_pos (by omega : 1 ≤ p) (2^96)
  have he : base (2^96) p ≤ base (2^96) (p+1) :=
    max_le_max le_rfl (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hu := log_le_log (by positivity : 0 < (base (2^96) p:ℝ)) (Nat.cast_le.mpr he)
  linarith only [hu,Rollover.next_cap hp]

theorem log_power (hp : 40 ≤ p) (ha : a ≤ p) :
    log (Rollover.power a p:ℝ) ≤ (p:ℝ)^5 := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  rw [Rollover.power,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_mul]
  calc
    _ ≤ ((a:ℝ)*p)*((p:ℝ)*(2*p)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (log_base hp) (by positivity)) (by positivity)
    _ ≤ ((p:ℝ)*p)*((p:ℝ)*(2*p)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)) (by positivity)
    _ = (p:ℝ)^4*2 := by ring
    _ ≤ (p:ℝ)^4*p := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (p:ℝ)^5 := (pow_succ _ _).symm

theorem power_le (hp : 40 ≤ p) (ha : a ≤ p)
    (ht : (p:ℝ)^10 ≤ 2 + log ((r:ℝ)+1)) : Rollover.power a p ≤ r := by
  have h₀ : (40:ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : (40:ℝ) ≤ (p:ℝ)^5 := h₀.trans
    (le_self_pow₀ (by linarith only [h₀]) (by decide))
  have h₂ : (p:ℝ)^5 < log ((r:ℝ)+1) := by
    rw [show 10 = 5*2 by decide,pow_mul] at ht
    nlinarith only [h₁,ht]
  have hb := base_pos (by omega : 1 ≤ p) (2^96)
  have hu : 0 < (Rollover.power a p:ℝ) := by
    rw [Rollover.power,Nat.cast_pow,Nat.cast_pow]
    exact pow_pos (pow_pos hb _) _
  have hr := (log_lt_log_iff hu (by positivity)).mp ((log_power hp ha).trans_lt h₂)
  exact Nat.le_of_lt_succ (by exact_mod_cast hr)

end Dawn

end LogRank.Oriole
