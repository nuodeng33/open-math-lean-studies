module

public import LogRank.BrookEmitBound

/-! Normalize the two costs together and recover the original physical scale. -/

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

variable {h : ℕ} {C : ℝ}

theorem normalize_tensor (hc : 0 < C) (ht : Cost T C)
    (hr : Cost (Exchange.turn T) (C*δ^2)) :
    Cost ((√C)⁻¹ • T) 1 ∧ Cost (Exchange.turn ((√C)⁻¹ • T)) (δ^2) := by
  constructor
  · intro x
    rw [smul_mulVec,en_factor,inv_pow,Real.sq_sqrt hc.le,one_mul]
    exact (mul_le_mul_of_nonneg_left (ht x) (inv_nonneg.mpr hc.le)).trans_eq
      (inv_mul_cancel_left₀ hc.ne' _)
  intro x
  change en (((√C)⁻¹ • Exchange.turn T) *ᵥ x) ≤ _
  rw [smul_mulVec,en_factor,inv_pow,Real.sq_sqrt hc.le]
  refine (mul_le_mul_of_nonneg_left (hr x) (inv_nonneg.mpr hc.le)).trans_eq ?_
  rw [mul_assoc C,inv_mul_cancel_left₀ hc.ne']

omit [Fintype V] [Fintype J] in
theorem stream_scale (T : Matrix I (V × J) ℝ) (a : ℝ) (j : J) (q : FieldOf I) (v : V) :
    stream (a • T) j q v = (a:ℂ) • stream T j q v := by
  simp only [stream,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Finset.smul_sum,mul_smul]

omit [Fintype V] in
theorem emitOne_scale (T : Matrix I (V × I) ℝ) (a : ℝ) (q : FieldOf I) (v : V) :
    emitOne (a • T) q v = (a:ℂ) • emitOne T q v := by
  simp only [emitOne,raiseOne,stream_scale,Finset.smul_sum,mul_smul_comm]

omit [Fintype V] in
theorem emitWord_scale (T : Matrix I (V × Tape I h) ℝ)
    (a : ℝ) (q : FieldOf I) (v : V) :
    emitWord (a • T) q v = (a:ℂ) • emitWord T q v := by
  simp only [emitWord,raiseMany,stream_scale,Finset.smul_sum,mul_smul_comm]

theorem sqMean_normalized (d : ℕ) (hc : 0 < C) (q : FieldOf I) :
    sqMean d (((√C)⁻¹:ℝ) • q) = C⁻¹*sqMean d q := by
  have h : ((√C)⁻¹:ℝ) • q = (((√C)⁻¹:ℝ):ℂ) • q := by
    funext g
    exact Complex.real_smul
  rw [h,← bracket_self,bracket_smul_left,bracket_smul_right,bracket_self,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt hc.le]

end LogRank.Square.Fast.Brook
