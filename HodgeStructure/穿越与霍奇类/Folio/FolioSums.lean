import FolioBuild
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Folio
open Finset
variable {I L : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem w_sum (U : Finset L) (p : L → ℚ) (h : ∀ i ∈ U, Whole (p i)) :
    Whole (∑ i ∈ U, p i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using w_zero
  | @insert i U hi ih =>
    rw [sum_insert hi]
    exact w_add (h i (mem_insert_self _ _)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem tw_add (b : I → ℚ) (S : Finset L) (P : L → Finset I → ℚ)
    (a : L → ℤ) (U : Finset I) :
    twist b (fun V => ∑ i ∈ S, (a i:ℚ) * P i V) U =
       ∑ i ∈ S, (a i:ℚ) * twist b (P i) U := by
  simp only [twist,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro V _
  ring

theorem valid_sum {J : Finset I} {b : I → ℚ} (S : Finset L) (P : L → Finset I → ℚ)
    (a : L → ℤ) (ok : ∀ i ∈ S, valid J b (P i)) :
    valid J b (fun V => ∑ i ∈ S, (a i:ℚ) * P i V) := by
  intro U hu
  rw [tw_add]
  exact w_sum _ _ (fun i hi => w_mul (w_int _) (ok i hi U hu))

end Folio
