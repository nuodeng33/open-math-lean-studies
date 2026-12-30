module

public import LogRank.BrookEmitMark
public import LogRank.BrookEmitDirect

/-! The rotated penalty needs no exponential factor in the length of the word. -/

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

variable {h : ℕ} {s : Finset I} {Tₕ : Matrix I (V × Tape I (h+1)) ℝ} {q : FieldOf I}

theorem emitWord_weighted (ht : Cost Tₕ 1) (hr : Cost (Exchange.turn Tₕ) (δ^2))
    (hδ : 0 ≤ δ) (hs : RowSupport Tₕ s) (hq : Within k q) (hk : k-1+(h+1) ≤ d) :
    (∑ v, sqMean d (emitWord Tₕ q v)) ≤
      (k:ℝ)^(h+1) * (sqMean d q + δ * ∑ i ∈ s, sqMean d (part i q)) +
      (((h:ℝ)+1)*2^h*(d:ℝ)^h) * ((k:ℝ)*sqMean d q) := by
  have hu := sum_le_sum (s := univ) fun v _ =>
    raiseMany_normal (fun x => within_stream Tₕ hq x v) hk
  rw [sum_add_distrib,← Finset.mul_sum] at hu
  refine hu.trans (add_le_add (wordCross_support ht hr hδ hs hq (by omega))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  simp only [vsq]
  rw [sum_comm]
  exact (stream_le ht d q).trans (grad_le hq (by omega))

theorem weighted_factor (h : ℕ) (hh : h+1 ≤ d) {X Y : ℝ} (hx : 0 ≤ X) :
    (d:ℝ)^(h+1)*(X+Y) +
      (((h:ℝ)+1)*2^h*((d+(h+1) : ℕ):ℝ)^h)*(d*X) ≤
    (d:ℝ)^(h+1)*(8^(h+1)*X+Y) := by
  have hp : (h:ℝ)+1 ≤ 2^h := by exact_mod_cast (show h+1 ≤ 2^h from Nat.lt_two_pow_self)
  have he : ((d+(h+1) : ℕ):ℝ) ≤ 2*(d:ℝ) := by
    rw [Nat.cast_add]
    linarith only [show ((h+1:ℕ):ℝ) ≤ d by exact_mod_cast hh]
  calc
    _ ≤ (d:ℝ)^(h+1)*(X+Y) + (2^h*2^h*(2*(d:ℝ))^h)*(d*X) := by gcongr
    _ = (d:ℝ)^(h+1)*((1 + 8^h)*X+Y) := by
      rw [mul_pow,pow_succ,show (8:ℝ) = 2*2*2 by norm_num,mul_pow,mul_pow]
      ring
    _ ≤ _ := by
      have h8 : (1:ℝ) + 8^h ≤ 8^(h+1) := by
        rw [pow_succ]
        linarith only [one_le_pow₀ (n := h) (show (1:ℝ) ≤ 8 by norm_num)]
      gcongr

end LogRank.Square.Fast.Brook
