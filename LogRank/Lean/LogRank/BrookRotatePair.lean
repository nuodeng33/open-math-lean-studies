module

public import LogRank.BrookRotateStream
public import LogRank.BrookPolyCoefficient
public import LogRank.BrookNorm

/-! The rotated matrix entries are the coefficients of the crossed pairing. -/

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

omit [Fintype J] [Fintype V] in
theorem stream_form (T : Matrix I (V × J) ℝ) (j : J) (v : V)
    {q : FieldOf I} (hq : Form (n+1) q) : Form n (stream T j q v) := by
  obtain ⟨U,hU,rfl⟩ := hq.rep
  have h (i : I) : Form n (part i (poly U)) := by
    rw [part_poly i hU]
    have he : (n:ℂ)+1 = (((n:ℝ)+1):ℝ) := by simp
    rw [he]
    exact Form.scale (F := poly (fun x => U (Match.cons i x))) ⟨_,rfl⟩ _
  have e : stream T j (poly U) v =
      (fun g => ∑ i, (T i (v,j):ℂ) * part i (poly U) g) := by
    funext g
    simp only [stream,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [e]
  exact Form.sum (fun i => (h i).scale _)

omit [Fintype J] in
theorem stream_pair (d : ℕ) (T : Matrix I (V × J) ℝ) (j l : J)
    (F G : FieldOf I) :
    (∑ v, bracket d (stream T l F v) (stream T j G v)) =
      ∑ i, ∑ k, Exchange.swap (Exchange.slices T) j l i k *
        bracket d (part i F) (part k G) := by
  simp only [stream,bracket_sum_left]
  simp only [bracket_sum_right]
  simp only [bracket_smul_left]
  simp only [bracket_smul_right,Exchange.swap,Exchange.slices,Matrix.mul_apply,transpose_apply,
    of_apply,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

end LogRank.Square.Fast.Brook
