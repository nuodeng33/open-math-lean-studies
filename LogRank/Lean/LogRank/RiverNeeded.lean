module

public import LogRank.RiverTail

/-! At a specified accuracy the additive term is smaller than the relative term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


def needed (r d m : ℕ) :=
  4*(d:ℝ)^2 * ((height r:ℝ)+4+(m:ℝ)*log ((d:ℝ)^2))

theorem price_error {d : ℕ} (hd : 1 ≤ d) (hL : needed r d m ≤ L)
    (hc : 0 < c) (h : c ≤ √((r:ℝ)+1)) :
    4*error L (1/(d:ℝ)) ≤ ((1/(d:ℝ))^2)^m * (c⁻¹)^2 := by
  have hd₀ : (0:ℝ) < d := by positivity
  have hl : (height r:ℝ)+4 + (m:ℝ)*log ((d:ℝ)^2) ≤ L*(1/(d:ℝ))^2/4 := by
    field_simp
    unfold needed at hL
    linarith only [hL]
  have hc' : c^2 ≤ (r:ℝ)+1 := by
    exact (pow_le_pow_left₀ hc.le h 2).trans_eq (Real.sq_sqrt (by positivity))
  have he := (Real.log_le_log (by positivity) hc').trans (Grove.height_log r)
  rw [log_pow,Nat.cast_ofNat] at he
  have h₄ : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  unfold error
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by norm_num) (exp_pos _).ne',log_exp,
    Real.log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,one_div,
    log_inv,log_inv,Nat.cast_ofNat]
  rw [log_pow,Nat.cast_ofNat,one_div] at hl
  linarith only [hl,he,h₄]

end LogRank.River
