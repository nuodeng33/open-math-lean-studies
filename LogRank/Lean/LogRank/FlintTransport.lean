module

public import LogRank.FlintPair

/-! A single operator bound for both components of the actual projection defect. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flint

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I J H Z : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype Z]
    {U : Matrix I J ℝ} {V : Matrix I H ℝ} {F : Matrix I I ℝ} {R : ℝ}

theorem Joint.combined {A : Matrix Z J ℝ} {B : Matrix Z H ℝ}
    {a b : ℝ} (h : Joint U V R F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Cost A a) (hB : Cost B b) :
    Cost (A * pull U R F + B * pull V R F) ((a+b) * (R/2)^2) := by
  have hi : Cost (fromCols A B)ᵀ (a+b) := by
    intro v
    rw [add_mul]
    have hh := add_le_add (hA.transp ha v) (hB.transp hb v)
    apply le_trans _ hh
    exact le_of_eq (by simp [en_sum,Matrix.mulVec,dotProduct,Fintype.sum_sum_type])
  have hj : Cost (fromCols A B) (a+b) := by
    simpa only [transpose_transpose] using hi.transp (add_nonneg ha hb)
  intro v
  let x := pull U R F *ᵥ v
  let y := pull V R F *ᵥ v
  have he : en (Sum.elim x y) = en x + en y := by
    simp [en_sum,Fintype.sum_sum_type]
  have ht := hj (Sum.elim x y)
  rw [Matrix.fromCols_mulVec,he] at ht
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left (h.pair v) (add_nonneg ha hb))

theorem Joint.apply_defect (h : Joint U V R F) {P : Matrix Z I ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hU : Cost (P * U) a) (hV : Cost (P * V) b) :
    Cost (P * F) ((a+b) * (R/2)^2) := by
  have he : P * F = (P * U) * pull U R F + (P * V) * pull V R F := by
    conv_lhs => rw [h.split]
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc]
  rw [he]
  exact h.combined ha hb hU hV

end LogRank.Flint
