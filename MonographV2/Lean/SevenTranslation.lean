import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic
open Polynomial
namespace ChapterSixVolume
noncomputable section

/-- Actual ADJOINT-CONE coefficient identity D_{ni} before the row 40
correction, simultaneous for n=22 and n=20. -/
theorem translatedTop_coeff (n i : ℕ) (hi : i≤n) (rho r : ℝ) :
    (((X+C (rho-r))^(n+1) - C ((n+1:ℝ)*rho)*(X+C (rho-r))^n -
      (X+C (-r))^(n+1))).coeff i =
      ((n+1).choose i:ℝ)*
        ((1-(n+1-i:ℕ):ℝ)*(rho-r)^(n+1-i) -
         (n+1-i:ℕ)*r*(rho-r)^(n-i) - (-r)^(n+1-i)) := by
  rw [coeff_sub,coeff_sub,coeff_X_add_C_pow,coeff_C_mul,coeff_X_add_C_pow,coeff_X_add_C_pow]
  have hh : n+1-i=n-i+1 := by omega
  have hc : (n.choose i:ℝ)*(n+1)=((n+1).choose i:ℝ)*((n+1-i:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n i
  nth_rw 1 [hh,pow_succ]
  -- Use the binomial identity and one decomposition of the shifted power.
  have hpow : (rho-r)^(n+1-i)=(rho-r)^(n-i)*(rho-r) := by rw [hh,pow_succ]
  rw [hpow]
  linear_combination -rho*(rho-r)^(n-i)*hc

/-- The row 40 modified coordinate is exactly b40-231 delta²+231r². -/
theorem row40_translation (rho r b40 : ℝ) :
    (((X+C (rho-r))^22-C (22*rho)*(X+C (rho-r))^21-
      (X+C (-r))^22)+(C b40)*(X+C (rho-r))^20).coeff 20+462*r*rho =
      b40-231*(rho-r)^2+231*r^2 := by
  rw [coeff_add,coeff_C_mul,coeff_X_add_C_pow]
  have ht := translatedTop_coeff 21 20 (by norm_num) rho r
  norm_num at ht
  simp only [coeff_sub,map_sub,map_neg,map_mul]
  rw [ht]
  have hc : Nat.choose 22 20 = 231 := by decide +kernel
  rw [hc]
  norm_num
  ring

#print axioms translatedTop_coeff
#print axioms row40_translation
end
end ChapterSixVolume
