module

public import LogRank.BrookEmitWick
public import LogRank.BrookRotate

/-! An absolute-scale single-letter bound in terms of the exact gradient energy. -/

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

variable {T₁ : Matrix I (V × I) ℝ} {q : FieldOf I}

omit [Fintype V] in
theorem within_emitOne (T : Matrix I (V × I) ℝ) (hq : Within d q) (v : V) :
    Within d (emitOne T q v) := by
  cases d with
  | zero =>
    simp only [emitOne,raiseOne,stream,part_of_zero _ hq,smul_zero,
      sum_const_zero,mul_zero]
    exact Within.zero _
  | succ d =>
    exact within_raiseOne fun j => within_stream T hq j v

theorem emitOne_load (ht : Cost T₁ 1) (hr : Cost (Exchange.turn T₁) (δ^2))
    (hδ : 0 ≤ δ) (hq : Within k q) (hk : k ≤ d) :
    (∑ v, sqMean d (emitOne T₁ q v)) ≤
      (2+(k:ℝ)*δ) * ∑ i, sqMean d (part i q) := by
  by_cases hk₀ : k = 0
  · subst k
    simp [emitOne,raiseOne,stream,part_of_zero _ hq,sqMean]
  rw [emitOne_eq hq (by omega)]
  have hx (i : I) := (hq.part i).mono (show k-1 ≤ k by omega)
  refine (add_le_add (stream_le ht d q) (current_le ht hr hδ hx hk)).trans_eq ?_
  unfold vsq
  ring

theorem emitOne_short (ht : Cost T₁ 1) (hr : Cost (Exchange.turn T₁) (δ^2))
    (hδ : 0 ≤ δ) (hd : δ*d ≤ 1) (hq : Within d q) :
    (∑ v, sqMean d (emitOne T₁ q v)) ≤ 3 * ∑ i, sqMean d (part i q) :=
  (emitOne_load ht hr hδ hq le_rfl).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hd])
      (sum_nonneg fun _ _ => sqMean_nn _))

end LogRank.Square.Fast.Brook
