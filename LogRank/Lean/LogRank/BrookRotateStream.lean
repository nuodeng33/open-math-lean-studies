module

public import LogRank.BrookRotateHead
public import LogRank.BrookPolyDiff

/-! The direct and rotated contractions act on the same first derivatives. -/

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

/-- Derivatives tested against one column of the rotated tensor. -/
def stream (T : Matrix I (V × J) ℝ) (j : J) (q : FieldOf I) (v : V) : FieldOf I :=
  ∑ o, (T o (v,j) : ℂ) • part o q

/-- The term with no contraction between created letters. -/
def current (d : ℕ) (T : Matrix I (V × J) ℝ) (X : J → FieldOf I) :=
  ∑ j, ∑ l, ∑ v, bracket d (stream T l (X j) v) (stream T j (X l) v)

theorem stream_le (ht : Cost T 1) (d : ℕ) (q : FieldOf I) :
    (∑ j, ∑ v, sqMean d (stream T j q v)) ≤ ∑ o, sqMean d (part o q) := by
  have h := vsq_cost (N := d) (ht.transp zero_le_one) (fun o => part o q)
  rw [one_mul,vsq,Fintype.sum_prod_type_right] at h
  simpa only [stream,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,applyC,
    transpose_apply,vsq,sqMean] using h

omit [Fintype V] [Fintype J] in
theorem stream_sum {A : Type} (T : Matrix I (V × J) ℝ)
    (j : J) (v : V) (s : Finset A) {X : A → FieldOf I}
    (hx : ∀ a ∈ s, Within k (X a)) :
    stream T j (∑ a ∈ s, X a) v = ∑ a ∈ s, stream T j (X a) v := by
  simp only [stream,part_sum _ s hx,Finset.smul_sum]
  rw [sum_comm]

omit [Fintype V] [Fintype J] in
theorem stream_const (T : Matrix I (V × J) ℝ) (j : J) (v : V)
    {q : FieldOf I} (hq : Form 0 q) : stream T j q v = 0 := by
  obtain ⟨U,rfl⟩ := hq
  have h : poly U = fun _ => (U default:ℂ) := by
    funext g
    simp [poly,Fast.mono]
  simp only [h,stream,part_const,smul_zero,sum_const_zero]

end LogRank.Square.Fast.Brook
