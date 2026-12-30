module

public import LogRank.BrookEmitSupport

/-! A support-sensitive direct estimate requiring no rotated bound. -/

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

variable {h : ℕ} {s : Finset I} {Tₕ : Matrix I (V × Tape I h) ℝ}
    {q : FieldOf I} {C : ℝ}

theorem emitWord_direct (hc : 0 ≤ C) (ht : Cost Tₕ C) (hs : RowSupport Tₕ s)
    (hq : Within k q) (hk : k-1+h ≤ d) :
    (∑ v, sqMean d (emitWord Tₕ q v)) ≤
      (d:ℝ)^h * (C * ∑ i ∈ s, sqMean d (part i q)) := by
  have hu := sum_le_sum (s := univ) fun v _ =>
    raiseMany_le (fun x => within_stream Tₕ hq x v) hk
  rw [← Finset.mul_sum] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [vsq]
  rw [sum_comm]
  exact stream_support_le hc ht hs d q

theorem emitWord_direct_le (hc : 0 ≤ C) (ht : Cost Tₕ C) (hs : RowSupport Tₕ s)
    (hh : h ≤ d) (hq : Within d q) :
    (∑ v, sqMean (d+h) (emitWord Tₕ q v)) ≤
      C * (2^h * (d:ℝ)^h * ∑ i ∈ s, sqMean d (part i q)) := by
  have hk : d-1+h ≤ d+h := by omega
  refine (emitWord_direct hc ht hs hq hk).trans ?_
  have he (i : I) := sqMean_shift (hq.part i) (show d-1 ≤ d+h by omega) (Nat.sub_le _ _)
  simp only [he]
  rw [← mul_pow,mul_left_comm C]
  have hp : ((d+h : ℕ):ℝ) ≤ 2*d := by
    rw [Nat.cast_add]
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hh]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hp _)
    (mul_nonneg hc (sum_nonneg fun _ _ => sqMean_nn _))

end LogRank.Square.Fast.Brook
