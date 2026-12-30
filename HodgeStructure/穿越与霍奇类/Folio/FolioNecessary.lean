import FolioUpper
namespace Folio
open Finset
variable {I : Type*} [DecidableEq I]

theorem numerator_bound {U V : Finset I} {b : I → ℚ} {P : Finset I → ℚ}
    (disc : Disjoint U V) (ok : valid (U ∪ V) b P) (high : isolated P U V) :
    Whole ((weight b V)⁻¹ * (weight b U * P U)) := by
  induction V using Finset.induction_on generalizing P with
  | empty =>
    simp only [union_empty] at ok
    simpa [weight] using top_bound ok
  | @insert j V hj ih =>
    rw [union_insert] at ok
    obtain ⟨hu,hd⟩ := disjoint_insert_right.mp disc
    obtain ⟨l,r⟩ := (restrict b P (show j ∉ U ∪ V by simp [hj,hu])).mp ok
    obtain ⟨a,c,h⟩ := isolate_more b high
    have y := ih hd r c
    rw [h, mul_left_comm (weight b U) (b j),mul_left_comm ((weight b V)⁻¹) (b j)] at y
    rw [show weight b (insert j V) = den (b j)*weight b V from prod_insert hj,
      mul_inv, mul_assoc]
    exact divide (ih hd l a) y

end Folio
