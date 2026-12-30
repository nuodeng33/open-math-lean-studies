module

public import LogRank.BrookEmitSingle
public import LogRank.BrookGrad

/-! The one-letter creation estimate at fixed physical scale. -/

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

/-- One-letter creation under the direct and rotated bounds on the same tensor. -/
theorem emitOne_le (ht : Cost T₁ 1) (hr : Cost (Exchange.turn T₁) (δ^2))
    (hδ : 0 ≤ δ) (hd : δ*d ≤ 1) (hq : Within d q) :
    (∑ v, sqMean d (emitOne T₁ q v)) ≤ 3*(d:ℝ)*sqMean d q := by
  rw [mul_assoc]
  exact (emitOne_short ht hr hδ hd hq).trans
    (mul_le_mul_of_nonneg_left (grad_le hq le_rfl) (by norm_num))

end LogRank.Square.Fast.Brook
