module

public import FixedXC.RapidDirectWidth
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The direct dictionary size is at most a rank-dependent constant times
the square root of the row count times its logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Direct

open Asymptotics Filter

def coefficient (r : ℕ) : ℕ := (r+2)*(2*r)*(r*r)*(2*r+3) + r*(r+1) + 4

theorem nat_bound (r n : ℕ) :
    cost r n ≤ coefficient r * Nat.sqrt n * (Nat.log 2 n + 1) := by
  let t := Nat.sqrt n
  let l := Nat.log 2 n + 1
  have ht : Nat.clog 2 t ≤ l :=
    Nat.clog_le_of_le_pow ((Nat.sqrt_le_self n).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  have hh : height r t ≤ (r+2)*l := by
    have he := Nat.mul_le_mul_left (r+1) ht
    have hl : 1 ≤ l := Nat.succ_pos _
    unfold height
    rw [show r+2 = r+1+1 from rfl, Nat.succ_mul (r+1) l]
    exact Nat.add_le_add he hl
  have hm : maskCount r t ≤ (r+2)*l*(2*r) := Nat.mul_le_mul_right _ hh
  have ha : r*(r+1)+4 ≤ (r*(r+1)+4)*l := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  calc
    _ = t * (maskCount r t * (r*r) * (2*r+3) + (r*(r+1)+4)) := by
      unfold cost
      simp only [t, Nat.add_assoc]
    _ ≤ t * ((r+2)*l*(2*r) * (r*r) * (2*r+3) + (r*(r+1)+4)*l) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)) ha)
    _ = coefficient r * Nat.sqrt n * (Nat.log 2 n + 1) := by
      unfold coefficient
      dsimp only [t, l]
      ring

def constant (r : ℕ) : ℝ := 2 * coefficient r / Real.log 2

theorem cost_bound (r : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (cost r n : ℝ) ≤ constant r * (Real.sqrt n * Real.log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog : (Nat.log 2 n : ℝ) + 1 ≤ 2 * Real.log n / Real.log 2 := by
    have hl : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
      exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have hh := Real.log_le_log (by positivity) hl
    rw [Real.log_pow] at hh
    apply (le_div_iff₀ hp).mpr
    linarith only [hh, Real.log_le_log (by norm_num) hn']
  have hs : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  calc
    _ ≤ (coefficient r : ℝ) * Nat.sqrt n * ((Nat.log 2 n : ℝ) + 1) := by
      exact_mod_cast nat_bound r n
    _ ≤ (coefficient r : ℝ) * Real.sqrt n * (2 * Real.log n / Real.log 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hlog (by positivity)
        (by positivity)
    _ = constant r * (Real.sqrt n * Real.log n) := by unfold constant; ring

theorem cost_asymptotic (r : ℕ) :
    (fun n ↦ (cost r n : ℝ)) =O[atTop] (fun n ↦ Real.sqrt (n : ℝ) * Real.log n) := by
  apply IsBigO.of_bound (constant r)
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _))]
  exact cost_bound r hn

end FixedXC.Direct
