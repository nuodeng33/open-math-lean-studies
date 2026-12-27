module

public import FixedXC.Peeling
public import Mathlib.Data.Nat.Log

/-! Interpolating geometric width thresholds, first as an integer inequality
and then as a real power bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

open PolygonXC

variable {r D e n m : ℕ}

/-- For a geometric threshold `D^k`, the first usable dyadic exponent is
the ceiling of `log₂ D`, with a floor of two. -/
def denom (D : ℕ) : ℕ := max 2 (Nat.clog 2 D)

theorem denom_ge (D : ℕ) : 2 ≤ denom D := le_max_left _ _

theorem denom_covers (D : ℕ) : D ≤ 2 ^ denom D :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_max_right _ _)

/-- The integer argument works for every positive exponent covering `D`. -/
theorem interpolate (hu : ∀ k : ℕ, Uniform r (2^k) (D^k))
    (he : 0 < e) (hD : D ≤ 2^e) (hn : 0 < n)
    {J : Type} (M : Fin n → J → ℝ) (hm : Model M r) :
    ∃ m : ℕ, n * m^e ≤ (2*n)^e ∧ Width M m := by
  let k := Nat.log (2^e) n
  have h₁ : D^k ≤ n :=
    (Nat.pow_le_pow_left hD k).trans (Nat.pow_log_le_self _ hn.ne')
  have h₂ : n < (2^e)^(k+1) :=
    Nat.lt_pow_succ_log_self (one_lt_pow₀ (by decide : (1 : ℕ) < 2) he.ne') n
  obtain ⟨m, h, hw⟩ := hu k n h₁ J M hm
  refine ⟨m, ?_, hw⟩
  calc
    n * m^e ≤ (2^e)^(k+1) * m^e := Nat.mul_le_mul_right _ h₂.le
    _ = (2*(2^k*m))^e := by
      rw [← pow_mul, Nat.mul_comm e, pow_mul, pow_succ, mul_comm (2^k), ← mul_pow, mul_assoc]
    _ ≤ (2*n)^e := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) e

/-- Explicit power saving simultaneously for all modelled matrices. -/
theorem exponent (hu : ∀ k : ℕ, Uniform r (2^k) (D^k)) :
    ∃ e : ℕ, 2 ≤ e ∧ ∀ n : ℕ, 0 < n → ∀ (J : Type) (M : Fin n → J → ℝ), Model M r →
      ∃ m : ℕ, n * m^e ≤ (2*n)^e ∧ Width M m :=
  ⟨denom D, denom_ge D, fun _ hn _ M hm ↦
    interpolate hu (lt_of_lt_of_le (by decide) (denom_ge D)) (denom_covers D) hn M hm⟩

/-- Conversion to the conventional exponent over the positive real numbers. -/
theorem real_power (he : 0 < e) (hn : 0 < n) (h : n * m^e ≤ (2*n)^e) :
    (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (e : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hc : (n : ℝ) * (m : ℝ)^e ≤ (2*(n : ℝ))^e := by exact_mod_cast h
  have hp : ((n : ℝ) ^ (1 / (e : ℝ)))^e = (n : ℝ) := by
    rw [← Real.rpow_mul_natCast hn'.le, div_mul_cancel₀ _ he'.ne', Real.rpow_one]
  rw [Real.rpow_sub hn', Real.rpow_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) he.ne').mp
  rw [mul_pow, hp, mul_comm]
  exact hc

theorem width_bound (hu : ∀ k : ℕ, Uniform r (2^k) (D^k)) (hn : 0 < n)
    {J : Type} (M : Fin n → J → ℝ) (hm : Model M r) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (denom D : ℝ)) ∧ Width M m := by
  have he : 0 < denom D := lt_of_lt_of_le (by decide) (denom_ge D)
  obtain ⟨m, h, hw⟩ := interpolate hu he (denom_covers D) hn M hm
  exact ⟨m, real_power he hn h, hw⟩

end FixedXC.Power
