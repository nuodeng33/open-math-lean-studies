module
public import RollingFourier.SupportCount
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- The standard binomial upper bound by the exponential series,
without invoking an unproved factorial asymptotic. -/
theorem choose_exp_bound (n k : ℕ) (hk : 0 < k) :
    (n.choose k:ℝ) ≤ (((n:ℝ)/k)*Real.exp 1)^k := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hf := Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k
  have hchoose : (n.choose k:ℝ) ≤ (n:ℝ)^k/(k.factorial:ℝ) := by
    exact_mod_cast (Nat.choose_le_pow_div (α := ℝ) k n)
  calc
    _ ≤ (n:ℝ)^k/(k.factorial:ℝ) := hchoose
    _ = ((n:ℝ)/k)^k * ((k:ℝ)^k/(k.factorial:ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ ((n:ℝ)/k)^k * Real.exp k := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by rw [mul_pow,← Real.exp_natCast_mul]; simp

/-- Algebraic root bound for the original small-set occupancy estimate.
The two combinatorial choices give choose(N,16b)*choose(16b,b);
choose(16b,b)≤2^(16b). Expressing the estimate as the b-th power
keeps the true factor coming from the 15b nonrepresentative draws. -/
theorem occupancy_rate_root (N b : ℕ) (hb : 0 < b) (cap : ℝ) (hc : 0 ≤ cap) :
    (N.choose (16*b):ℝ)*((16*b).choose b:ℝ)*((b:ℝ)*cap)^(15*b) ≤
      ((((2:ℝ)*N/(16*b))*Real.exp 1)^16*((b:ℝ)*cap)^15)^b := by
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have h₁ := choose_exp_bound N (16*b) (by omega)
  push_cast at h₁
  have h₂ : ((16*b).choose b:ℝ) ≤ (2:ℝ)^(16*b) := by exact_mod_cast Nat.choose_le_two_pow (16*b) b
  calc
    _ ≤ (((N:ℝ)/(16*b))*Real.exp 1)^(16*b)*(2:ℝ)^(16*b)*((b:ℝ)*cap)^(15*b) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by
      rw [← mul_pow,pow_mul,pow_mul,← mul_pow]
      ring

/-- Actual original parameter root bound. When the proposal list
N≤4 K L^(1/32), its maximum atom cap≤L^(1/20)/(LK), and the tested
cardinality b≥K/L², the probability root is ≤(e/2)^16 L^(-47/4).
Thus the exponent is uniformly negative at every tested size b. -/
theorem occupancy_parameter_root (N b K L cap : ℝ)
    (hN : 0 ≤ N) (hb : 0 < b) (hK : 0 < K) (hL : 0 < L) (hc : 0 ≤ cap)
    (hsize : N ≤ 4*K*L^(1/32:ℝ))
    (hcap : cap ≤ L^(1/20:ℝ)/(L*K))
    (hsmall : K/L^2 ≤ b) :
    (((2*N/(16*b))*Real.exp 1)^16*(b*cap)^15) ≤
      (Real.exp 1/2)^16*L^(-47/4:ℝ) := by
  have hfirst : (2*N/(16*b))*Real.exp 1 ≤
      (Real.exp 1/2)*(K/b)*L^(1/32:ℝ) := by
    calc
      _ ≤ (2*(4*K*L^(1/32:ℝ))/(16*b))*Real.exp 1 := by gcongr
      _ = _ := by ring
  have hsecond : b*cap ≤ (b/K)*L^(-19/20:ℝ) := by
    calc
      _ ≤ b*(L^(1/20:ℝ)/(L*K)) := mul_le_mul_of_nonneg_left hcap hb.le
      _ = (b/K)*(L^(1/20:ℝ)/L) := by ring
      _ = _ := by
        congr 1
        nth_rw 2 [← Real.rpow_one L]
        rw [← Real.rpow_sub hL]
        norm_num
  have H : K/b ≤ L^2 := by
    apply (div_le_iff₀ hb).2
    have H := (div_le_iff₀ (sq_pos_of_pos hL)).1 hsmall
    nlinarith
  calc
    _ ≤ ((Real.exp 1/2)*(K/b)*L^(1/32:ℝ))^16*((b/K)*L^(-19/20:ℝ))^15 := by
      gcongr
    _ = (Real.exp 1/2)^16 * (K/b) * L^(-55/4:ℝ) := by
      simp only [mul_pow]
      rw [← Real.rpow_mul_natCast hL.le,← Real.rpow_mul_natCast hL.le]
      norm_num
      have hp : (K/b)^16*(b/K)^15 = K/b := by field_simp
      calc
        _ = (Real.exp 1/2)^16*((K/b)^16*(b/K)^15)*
            (L^(1/2:ℝ)*L^(-57/4:ℝ)) := by ring
        _ = _ := by rw [hp,← Real.rpow_add hL]; norm_num
    _ ≤ (Real.exp 1/2)^16 * L^2 * L^(-55/4:ℝ) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_natCast L 2, ← Real.rpow_add hL]
      norm_num

end
end MultiplicationBudget.RollingFourier
