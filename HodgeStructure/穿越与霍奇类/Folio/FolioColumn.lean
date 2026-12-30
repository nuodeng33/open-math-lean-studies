import FolioRatio

namespace Folio
open Finset
variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem w_weight (J : Finset I) (b : I → ℚ) : Whole (weight b J) :=
  w_prod J _ (fun _ _ => den_int _)

theorem w_restrict {J : Finset I} {i : I} (hi : i ∈ J) (b : I → ℚ) :
    Whole (weight b J * b i) := by
  have h : weight b (J.erase i)*den (b i) = weight b J :=
    prod_erase_mul J (fun j => den (b j)) hi
  rw [←h,mul_assoc]
  exact w_mul (w_weight _ _) (den_mul _)

theorem w_charge {J : Finset I} {i : I} (hi : i ∈ J)
    {b : I → ℚ} (ok : Whole (∑ j ∈ J, b j)) :
    Whole ((den (b i))⁻¹ * weight b (J.erase i)) := by
  apply divide (w_weight _ _)
  have h := w_sub (w_mul (w_weight (J.erase i) b) ok)
    (w_sum (J.erase i) (fun j => weight b (J.erase i)*b j)
      (fun j hj => w_restrict hj b))
  rw [← mul_sum, ← mul_sub, ← add_sum_erase _ b hi,add_sub_cancel_right,mul_comm] at h
  exact h

def factor (b : I → ℚ) (i j : I) : ℚ :=
  if i = j then (den (b j))⁻¹ else den (b j)

theorem column {J : Finset I} {i : I} (hi : i ∈ J)
    {b : I → ℚ} (ok : Whole (∑ j ∈ J, b j)) :
    Whole (∏ j ∈ J, factor b i j) := by
  rw [←mul_prod_erase _ (factor b i) hi]
  have he : (∏ j ∈ J.erase i, factor b i j) = weight b (J.erase i) :=
    prod_congr rfl (fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1))
  rw [he,show factor b i i = (den (b i))⁻¹ from ite_eq_left rfl]
  exact w_charge hi ok

end Folio
