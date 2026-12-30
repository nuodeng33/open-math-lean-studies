module

public import LogRank.BrookEmitScaled
public import LogRank.BrookRotateSupport

/-! The direct estimate may also count only letters in the output support. -/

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

variable {s : Finset I} {C : ℝ}

omit [Fintype I] [Fintype V] [Fintype J] in
theorem RowSupport.scale (hs : RowSupport T s) (a : ℝ) :
    RowSupport (a • T) s := by
  intro i hi u
  rw [Matrix.smul_apply,hs i hi u,smul_zero]

omit [Fintype V] [Fintype J] in
theorem RowSupport.diagonal {w : I → ℝ} (T : Matrix I (V × J) ℝ)
    (hw : ∀ i, i ∉ s → w i = 0) : RowSupport (Matrix.diagonal w * T) s := by
  intro i hi u
  rw [Matrix.diagonal_mul,hw i hi,zero_mul]

theorem stream_support_le (hc : 0 ≤ C) (ht : Cost T C) (hs : RowSupport T s)
    (d : ℕ) (q : FieldOf I) :
    (∑ j, ∑ v, sqMean d (stream T j q v)) ≤ C * ∑ i ∈ s, sqMean d (part i q) := by
  let X (i : I) : FieldOf I := if i ∈ s then part i q else 0
  have he (v : V) (j : J) :
      (fun g => applyC Tᵀ (fun i => X i g) (v,j)) = stream T j q v := by
    funext g
    simp only [applyC,stream,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,transpose_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · rw [show X i = part i q from ite_eq_left hi]
    rw [hs i hi]
    simp
  have h := vsq_cost (N := d) (ht.transp hc) X
  rw [vsq,Fintype.sum_prod_type_right] at h
  have hz : sqMean d (0 : FieldOf I) = 0 := by rw [← bracket_self,bracket_zero_left]
  have hX : vsq d X = ∑ i ∈ s, sqMean d (part i q) := by
    simp only [vsq,X,apply_ite (sqMean d),hz,← Finset.sum_filter]
    simp
  simpa only [he,hX] using h

end LogRank.Square.Fast.Brook
