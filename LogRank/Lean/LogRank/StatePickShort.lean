module

public import LogRank.StatePickDescent
public import LogRank.CascadeRound

/-! A square-root estimate covers ranks below the range of the parameter optimization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Jet Rounds Compression Grade Blend Tuned
variable {s j a u N l p v C : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

theorem quadratic (n : ℕ) : (2*n+1)*(4+2*n)+3 ≤ 64*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    by_cases hn : 2 ≤ n
    · nlinarith only [ih,hn,Nat.mul_le_mul hn hn]
    interval_cases n <;> decide

theorem fallback (f : X → Y → Bool) :
    ∃ n : ℕ, detCommComplexity f ≤ 2^18*2^n ∧ 2^(2*n) ≤ 4*((commMatrix f).rank+1) := by
  let r := (commMatrix f).rank
  let n := (height r+1)/2
  have hh : height r ≤ 2*n := by unfold n; omega
  have hv : r ≤ 4^n := by
    rw [show 4^n = 2^(2*n) from (pow_mul 2 2 n).symm]
    exact (lt_two_height r).le.trans (Nat.pow_le_pow_right (by decide) hh)
  refine ⟨n,(Cascade.fallback (f := f) (r := r) le_rfl (j := n) (by omega) 0).trans ?_,?_⟩
  · unfold Cascade.price
    rw [Nat.zero_add]
    have h := (Nat.mul_le_mul (Nat.add_le_add_right hh 1) (Nat.add_le_add_left hh 4))
    have := quadratic n
    omega
  have h₀ : 2^(Nat.log 2 r) ≤ r+1 := by
    by_cases hz : r = 0
    · simp [hz]
    exact (Nat.pow_log_le_self 2 hz).trans (Nat.le_succ _)
  change _ ≤ 4*(r+1)
  apply le_trans (b := 2^(2+Nat.log 2 r))
  · apply Nat.pow_le_pow_right (by decide)
    unfold n height; omega
  rw [pow_add]
  exact Nat.mul_le_mul_left _ h₀

theorem small (f : X → Y → Bool) {M : ℝ} (hM : 1 ≤ M)
    (hh : 2+log (((commMatrix f).rank:ℝ)+1) < 12000*M) :
    (detCommComplexity f:ℝ) ≤ exp (6020*M) := by
  obtain ⟨n,h₁,h₂⟩ := fallback f
  have hx : (2:ℝ)^(2*n) ≤ 2^2*(((commMatrix f).rank:ℝ)+1) := by
    exact_mod_cast h₂
  have he := log_le_log (by positivity) hx
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at he
  have ht : (detCommComplexity f:ℝ) ≤ 2^18*(2:ℝ)^n := by exact_mod_cast h₁
  apply ht.trans
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast at he ⊢
  linarith only [hh,he,hM,Blend.small_log]

end LogRank.StatePick
