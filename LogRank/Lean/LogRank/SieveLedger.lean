module

public import LogRank.SieveQuartic
public import LogRank.RillEndSharp

/-! Derive the injection exponent in the schedule from the one-label requirement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



theorem force_charge {s a p j W : ℕ} {R : ℝ}
    (hs : 2 ≤ s) (ha : 0 < a) (hp : 0 < p) (hr : 0 < R)
    (h : Single (s^(32*a*p)) (((s:ℝ)^(16*a*p))⁻¹) R)
    (hR : R * (s:ℝ)^(2*(j+1)) ≤ (s:ℝ)^(W*p)) :
    64*a*p + 2*(j+1) ≤ W*p := by
  have ht : 1 < (s:ℝ) := by exact_mod_cast hs
  have h0 := zero_lt_one.trans ht
  have hn : 2 ≤ s^(32*a*p) := hs.trans (Nat.le_self_pow (by positivity) _)
  have he : ((s^(32*a*p):ℕ):ℝ) * (((s:ℝ)^(16*a*p))⁻¹)^2 = 1 := by
    rw [Nat.cast_pow,inv_pow,← pow_mul,show 16*a*p*2 = 32*a*p by ring,
      mul_inv_cancel₀ (by positivity)]
  have hl := (quartic_iff hn le_rfl (by positivity) he hr).mp h
  rw [inv_pow,← pow_mul,show 16*a*p*4 = 64*a*p by ring,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at hl
  apply (pow_le_pow_iff_right₀ ht).mp
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans hR

/-- Minimal one-label tests. Retain the gain rule and the later costs of the schedule. -/
inductive Tested (s p W : ℕ) : ℕ → ℕ → Prop where
  | empty : Tested s p W 0 0
  | step {j G a g : ℕ} {R : ℝ} (gain : g ≤ 8*a)
      (base : 1 ≤ R)
      (cut : Single (s^(32*a*p)) (((s:ℝ)^(16*a*p))⁻¹) R)
      (bill : R * (s:ℝ)^(2*(j+1)) ≤ (s:ℝ)^(W*p))
      (rest : Tested s p W j G) : Tested s p W (j+1) (G+g)

variable {s p W j G : ℕ}

theorem Tested.budget (h : Tested s p W j G) (hs : 2 ≤ s) (hp : 0 < p) :
    RillRun.Budget p W j G := by
  induction h with
  | empty => exact .empty
  | @step i g a x R gain base cut bill _ ih =>
    refine .step gain ?_ ih
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · have ht : 1 < (s:ℝ) := by exact_mod_cast hs
      have ht' := zero_lt_one.trans ht
      simp only [mul_zero,zero_mul,zero_add]
      exact (pow_le_pow_iff_right₀ ht).mp
        ((le_mul_of_one_le_left (by positivity) base).trans bill)
    exact force_charge hs ha hp (zero_lt_one.trans_le base) cut bill

end LogRank.Sieve
