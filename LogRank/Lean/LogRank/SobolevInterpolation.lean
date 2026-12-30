module

public import LogRank.SobolevKernel

/-! Interpolation between geometric windows, using 16^255 ≤ 252^128. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

set_option exponentiation.threshold 1024 in
theorem interpolation (he : 0 < η) (hx : 0 < ξ) (hη : η^255 ≤ ξ^128) (j : ℕ) :
    1 ≤ (252:ℝ)^j * ξ ∨ (amp j * η)^2 ≤ (252:ℝ)^j * ξ := by
  rcases le_total 1 ((252:ℝ)^j * ξ) with h|h
  · exact Or.inl h
  right
  have ha := amp_pos j
  have heq : amp j ^ 255 ≤ ((252:ℝ)^j)^128 := by
    rw [amp,wt,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm j (2*255),
      Nat.mul_comm j 128,pow_mul (4:ℝ) _ j,pow_mul (252:ℝ) _ j]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hu : (amp j * η)^255 ≤ ((252:ℝ)^j * ξ)^128 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul heq hη (by positivity) (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : (255:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,Nat.mul_comm 2 255,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) hu 2).trans
  rw [← pow_mul,show (128:ℕ)*2 = 255+1 by decide,pow_succ]
  exact mul_le_of_le_one_right (by positivity) h

end LogRank.Square.Fast.Sobolev
