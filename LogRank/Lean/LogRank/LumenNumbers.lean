module

public import LogRank.LumenBase

/-! Choosing the regularization strength and the tail threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lumen

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression

variable {d t q : ℕ}

def strength (d t q : ℕ) : ℝ := (t:ℝ)^(2*q)/(t:ℝ)^(d+6)

theorem strength_pos (hR : MatchScale.Room d 0 t) (q : ℕ) : 0 < strength d t q := by
  have ht := hR.pos
  unfold strength
  positivity

theorem strength_sq (d t q : ℕ) :
    strength d t q ^ 2 = (t:ℝ)^(4*q)/(t:ℝ)^(2*d+12) := by
  rw [strength,div_pow,← pow_mul,← pow_mul,
    show 2*q*2 = 4*q by omega,show (d+6)*2 = 2*d+12 by omega]

theorem mean_bound (hR : MatchScale.Room d 0 t) {a : ℝ}
    (hp : strength d t q ^ 2 * a ≤ ((t:ℝ)^(4*d+30))⁻¹) :
    (t:ℝ)^(4*d+8*q+4) * a ≤ (t:ℝ)^(2*d+4*q) := by
  have ht : 1 ≤ (t:ℝ) := by linarith only [hR.real]
  have h₀ : 0 < (t:ℝ) := by linarith only [ht]
  rw [strength_sq,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← div_eq_inv_mul] at hp
  have hu : (t:ℝ)^(2*d+4*q+4) * a ≤ 1 := by
    rw [show 2*d+4*q+4 = (2*d+4)+4*q by omega,pow_add,mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left hp (by positivity))
    rw [← mul_div_assoc,← pow_add,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ ht (by omega)
  rw [show 4*d+8*q+4 = (2*d+4*q)+(2*d+4*q+4) by omega,pow_add,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hu

theorem level (hR : MatchScale.Room d 0 t) {a : ℝ}
    (hp : strength d t q ^ 2 * a ≤ ((t:ℝ)^(4*d+30))⁻¹) :
    2*((t:ℝ)^(4*d+8*q+4)*a)+2*(1+(t:ℝ)^(2*d+2*q+3)) ≤ (t:ℝ)^(2*d+4*q+4) := by
  have ht : 1 ≤ (t:ℝ) := by linarith only [hR.real]
  have ha := (mean_bound hR hp).trans
    (pow_le_pow_right₀ ht (show 2*d+4*q ≤ 2*d+4*q+3 by omega))
  have hb : (t:ℝ)^(2*d+2*q+3) ≤ (t:ℝ)^(2*d+4*q+3) :=
    pow_le_pow_right₀ ht (by omega)
  have hc : 1 ≤ (t:ℝ)^(2*d+4*q+3) := one_le_pow₀ ht
  rw [show 2*d+4*q+4 = (2*d+4*q+3)+1 by omega,pow_succ (t:ℝ) (2*d+4*q+3)]
  have he := mul_le_mul_of_nonneg_left hR.real (by positivity : 0 ≤ (t:ℝ)^(2*d+4*q+3))
  linarith only [ha,hb,hc,he]

end LogRank.Lumen
