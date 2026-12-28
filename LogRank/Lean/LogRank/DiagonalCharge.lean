module

public import LogRank.CompliantReadout

/-! For every low-rank matrix of compliant columns, deleting
a sparse set of cells leaves diagonal charges bounded by the trace norm.
The deleted set works for every array of test weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


variable {M : Matrix X (X × Y) ℝ}

open scoped Classical in
def leftOver (M : Matrix X (X × Y) ℝ) (E : X → Y → Prop) (w : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, if E x y then 0 else |M x (x,y) * w x y|

theorem row_bill (B : Matrix X Z ℝ) (w : X → Y → ℝ)
    (hw : ∀ x, ∑ y, (w x y)^2 ≤ 1) :
    (∑ x, ∑ y, (B x ⬝ᵥ B x) * (w x y)^2) ≤ mass B := by
  rw [mass_sum]
  apply sum_le_sum
  intro x _
  rw [← Finset.mul_sum]
  have hx : B x ⬝ᵥ B x = ∑ i, (B x i)^2 := by simp only [dotProduct,sq]
  exact (mul_le_of_le_one_right (nn _) (hw x)).trans_eq hx

theorem column_bill (C : Matrix Z (X × Y) ℝ) :
    (∑ x, ∑ y, C.col (x,y) ⬝ᵥ C.col (x,y)) = mass C := by
  rw [← mass_trans,mass_sum,Fintype.sum_prod_type]
  simp only [dotProduct,Matrix.col,transpose_apply,sq]

def Thin (u : ℕ) (E : X → Y → Prop) := 2^u * population E < Fintype.card X * Fintype.card Y

theorem charge_outside (hu : 0 < u) (hf : ¬Rich u f)
    (hc : Compliant f M) (hr : M.rank ≤ 2^u) :
    ∃ E, Thin u E ∧ ∀ w : X → Y → ℝ, (∀ x, ∑ y, (w x y)^2 ≤ 1) →
      (u:ℝ) * leftOver M E w ≤ nuclear M := by
  classical
  obtain ⟨n,hn,B,C,he,hb,hc'⟩ := nuclear_factors M
  let E := Cheap u f (unitRows B u)
  have ht : Thin u E := lt_of_not_ge (fun h =>
    hf ⟨n,_,hn.trans hr,unitRows_bound _ _,h⟩)
  refine ⟨E,ht,fun w hw => ?_⟩
  have hh : 2 * u * leftOver M E w ≤ mass B + mass C := by
    apply le_trans _ (add_le_add (row_bill B w hw) (column_bill C).le)
    rw [leftOver,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    split
    · rw [mul_zero]
      exact add_nonneg (mul_nonneg (nn _) (sq_nonneg _)) (nn _)
    rename_i h
    exact compliant_payment hu hc he h _
  linarith only [hh,hb,hc']

end LogRank.Angle
