module

public import LogRank.BrookEmitNormal

/-! Direct and rotated bounds for all word lengths, before estimating the powers. -/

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

variable {h : ℕ} {Tₕ : Matrix I (V × Tape I (h+1)) ℝ} {q : FieldOf I}

/-- Keep the derivative-only term and the one-degree saving of all contractions. -/
theorem emitWord_load (ht : Cost Tₕ 1) (hr : Cost (Exchange.turn Tₕ) (δ^2))
    (hδ : 0 ≤ δ) (hq : Within k q) (hk : k-1+(h+1) ≤ d) :
    (∑ v, sqMean d (emitWord Tₕ q v)) ≤
      (1+(k:ℝ)*δ) * vsq d (fun x : Tape I (h+1) => wordPart x q) +
      (((h:ℝ)+1)*2^h*(d:ℝ)^h) * ∑ o, sqMean d (part o q) := by
  have hu := sum_le_sum (s := univ) fun v _ =>
    raiseMany_normal (fun x => within_stream Tₕ hq x v) hk
  rw [sum_add_distrib,← Finset.mul_sum] at hu
  refine hu.trans (add_le_add (wordCross_load ht hr hδ hq (by omega))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  simp only [vsq]
  rw [sum_comm]
  exact stream_le ht d q

theorem emitWord_factor (ht : Cost Tₕ 1) (hr : Cost (Exchange.turn Tₕ) (δ^2))
    (hδ : 0 ≤ δ) (hq : Within k q) (hk : k-1+(h+1) ≤ d) :
    (∑ v, sqMean d (emitWord Tₕ q v)) ≤
      ((1+(k:ℝ)*δ) * (k:ℝ)^(h+1) + (((h:ℝ)+1)*2^h*(d:ℝ)^h)*k) * sqMean d q := by
  rw [add_mul,mul_assoc,mul_assoc]
  exact (emitWord_load ht hr hδ hq hk).trans
    (add_le_add (mul_le_mul_of_nonneg_left (wordPart_le _ hq (by omega)) (by positivity))
      (mul_le_mul_of_nonneg_left (grad_le hq (by omega)) (by positivity)))

end LogRank.Square.Fast.Brook
