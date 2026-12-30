module

public import LogRank.BrookEmitLoad
public import LogRank.BrookEmitOne

/-! At fixed scale the word creation cost is at most eight times the degree per letter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

variable {h : ℕ} {Tₕ : Matrix I (V × Tape I h) ℝ} {q : FieldOf I}

private theorem power_factor (h : ℕ) (hd : δ*d ≤ 1) (hh : h+1 ≤ d) :
    ((1+(d:ℝ)*δ) * (d:ℝ)^(h+1) +
      (((h:ℝ)+1)*2^h*((d+(h+1) : ℕ):ℝ)^h)*d) ≤ 8^(h+1)*(d:ℝ)^(h+1) := by
  have hp : (h:ℝ)+1 ≤ 2^h := by
    clear hh
    induction h with
    | zero => simp
    | succ h ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [ih,show 0 ≤ (h:ℝ) by positivity]
  have he : ((d+(h+1) : ℕ):ℝ) ≤ 2*(d:ℝ) := by
    rw [Nat.cast_add]
    linarith only [show ((h+1:ℕ):ℝ) ≤ d by exact_mod_cast hh]
  calc
    _ ≤ 2*(d:ℝ)^(h+1) + (2^h*2^h*(2*(d:ℝ))^h)*d := by
      have hc : 1+(d:ℝ)*δ ≤ 2 := by linarith only [hd]
      gcongr
    _ = (2 + 8^h)*(d:ℝ)^(h+1) := by
      rw [mul_pow,pow_succ,show (8:ℝ) = 2*2*2 by norm_num,mul_pow,mul_pow]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [pow_succ]
      linarith only [one_le_pow₀ (n := h) (show (1:ℝ) ≤ 8 by norm_num)]

theorem emitWord_le (ht : Cost Tₕ 1) (hr : Cost (Exchange.turn Tₕ) (δ^2))
    (hδ : 0 ≤ δ) (hd : δ*d ≤ 1) (hh : 1 ≤ h) (hh' : h ≤ d) (hq : Within d q) :
    (∑ v, sqMean (d+h) (emitWord Tₕ q v)) ≤ 8^h*(d:ℝ)^h*sqMean d q := by
  cases h with
  | zero => omega
  | succ h =>
    refine (emitWord_factor ht hr hδ hq (by omega)).trans ?_
    rw [sqMean_shift hq (show d ≤ d+(h+1) by omega) le_rfl]
    exact mul_le_mul_of_nonneg_right (power_factor h hd hh') (sqMean_nn _)

end LogRank.Square.Fast.Brook
