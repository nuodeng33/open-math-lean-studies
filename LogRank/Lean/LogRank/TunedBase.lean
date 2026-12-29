module

public import LogRank.TunedRate

/-! The number of precision rounds is chosen from the square-root rank bound. The sampling reserve is logarithmic in the actual rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tuned

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Jet Rounds Compression
variable {s j a z N l p v : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

open Real Blend
variable {J x M : ℝ}

theorem reserve (hx : 12000 ≤ x) (hM : 9*x ≤ M) (hk : (k:ℝ) ≤ x/8+1) :
    log ((2:ℝ)^(64*(2*(2*k)+4))) ≤ 4*M ∧ (k:ℝ)*60 ≤ M := by
  constructor
  · rw [log_pow]
    apply le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) small_log)
    push_cast
    linarith
  linarith

theorem active (hJ : 1 ≤ J) (hx : 12000 ≤ x)
    (he : x^2*weight J = J) (hk : (k:ℝ) ≤ x/8+1) :
    log ((2:ℝ)^(2*k) * (threshold k:ℝ)^k) ≤ 4*(x*weight J) := by
  obtain ⟨h₁,h₂,h₃⟩ := window hJ hx he
  have ht : (2*(k:ℝ)+2)^2 ≤ J/(1+log J) := by
    apply le_trans _ h₃
    have hd : 2*(k:ℝ)+2 ≤ x/2 := by linarith
    nlinarith only [sq_nonneg x,pow_le_pow_left₀ (by positivity) hd 2]
  have hl := log_le_log (by positivity) ht
  rw [log_pow,Nat.cast_ofNat] at hl
  have h₄ : 2*log (2*(k:ℝ)+2) ≤ weight J-1 := by unfold weight;linarith
  have hp : 0 < (threshold k:ℝ) := by unfold threshold;positivity
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,threshold,Nat.cast_pow,log_pow]
  push_cast
  have h₅ := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) k)
  have h₆ := mul_le_mul_of_nonneg_left small_log (Nat.cast_nonneg (α := ℝ) k)
  have h₇ := mul_le_mul_of_nonneg_right hk (show 0 ≤ 32*weight J-30 by linarith)
  linarith only [h₅,h₆,h₇,h₂,hx]

theorem round (hM : 0 < M) (hk : 1 ≤ k) (hm : (k:ℝ)*60 ≤ M) :
    ∃ v : ℕ, 0 < v ∧ 4*M ≤ log ((v:ℝ)^k) ∧ 60*log ((v:ℝ)^k) ≤ 241*M := by
  have hp : (0:ℝ) < k := by positivity
  let x := 4*M/k
  let v := ⌈exp x⌉₊
  have hh : 1 ≤ exp x := Real.one_le_exp (by unfold x;positivity)
  have hl : exp x ≤ (v:ℝ) := Nat.le_ceil _
  have hu : (v:ℝ) < exp x+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hv : (0:ℝ) < v := (exp_pos x).trans_le hl
  have hx : (k:ℝ)*x=4*M := mul_div_cancel₀ _ hp.ne'
  refine ⟨v,by exact_mod_cast hv,?_,?_⟩
  · have h := log_le_log (exp_pos x) hl
    rw [log_exp] at h
    rw [log_pow]
    exact hx.symm.trans_le (mul_le_mul_of_nonneg_left h hp.le)
  have ht : (v:ℝ) ≤ exp (x+1) := by
    rw [exp_add]
    nlinarith only [hu,hh,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos x).le]
  have hd := log_le_log hv ht
  rw [log_exp] at hd
  rw [log_pow]
  linarith only [mul_le_mul_of_nonneg_left hd hp.le,hm,hx]

end LogRank.Tuned
