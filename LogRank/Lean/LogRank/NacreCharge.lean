module

public import LogRank.FrostNumbers
public import LogRank.QuartzBase

/-! The active expansion and rare-pair estimate are charged at the same descent base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nacre

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d q a t b e h u : ℕ}

private theorem slots_pay (hR : Room d e b) (hl : 256*h ≤ length d) (ha : 0 < a) :
    ((2:ℝ)^(length d*(d*a)))^2 * 2^((d+1)*(h*a)+1) ≤ (b:ℝ)^(3*(d*a)) := by
  have hd : 0 < d := by have := hR.order; omega
  have hg : 0 < length d*(d*a) := Nat.mul_pos (long d) (by positivity)
  have hs : (d+1)*(h*a)+1 ≤ length d*(d*a) := by
    have hk := Quartz.space hR.order hl a
    omega
  have ht := pow_le_pow_left₀ (by positivity) (Frost.depth_charge hR) (d*a)
  rw [← pow_mul] at ht
  have hv := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans ht
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ht 2) hv
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_mul,← pow_add]
  congr 1
  ring

theorem mix_charge (hR : Room d e b) (hb : b = t^(q*u)) (hh : h = 8*d*u)
    (hl : 256*h ≤ length d) (ha : 0 < a) :
    ((2:ℝ)^(length d*(d*a)))^2 * (2^((d+1)*(h*a)+1) * (1/(t:ℝ)^(4*q*(h*a)))) ≤
      1/(b:ℝ)^(27*(d*a)) := by
  have hb₁ : 1 ≤ (b:ℝ) := by exact_mod_cast hR.pos
  have he : (t:ℝ)^(4*q*(h*a)) = (b:ℝ)^(32*(d*a)) := by
    rw [hb,hh,Nat.cast_pow,← pow_mul]
    congr 1
    ring
  rw [he,← mul_assoc,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (slots_pay hR hl ha) (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ hb₁ (by omega)

theorem rare_charge (hR : Room (d+q) 0 t) (hb : b = t^(q*u))
    (hu : q*u ≤ t) (ha : a ≤ t^(2*(d+q))) :
    2*exp (-(t:ℝ)^(2*d+2*q+3)) ≤ 1/(b:ℝ)^(27*(d*a)) := by
  have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast hR.pos
  have hi : q*u*a ≤ t^(2*(d+q)+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul hu ha
  rw [← Nat.mul_add 2 d q]
  apply (MatchScale.rare hR (show (↑(q*u*a):ℝ) ≤ (t:ℝ)^(2*(d+q)+1) by
    exact_mod_cast hi)).trans
  rw [hb,Nat.cast_pow,← pow_mul]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ ht₁
  calc
    _ = 27 * (d * (q*u*a)) := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

end LogRank.Nacre
