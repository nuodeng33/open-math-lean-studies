import FolioTwist
import Mathlib.Tactic.Convert
namespace Folio
open Finset
variable {I : Type*} [DecidableEq I]

def weight (b : I → ℚ) (U : Finset I) := ∏ j ∈ U, den (b j)

omit [DecidableEq I] in
theorem w_ne (b : I → ℚ) (U : Finset I) : weight b U ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => den_nonzero _)

theorem top_bound {U : Finset I} {b : I → ℚ} {P : Finset I → ℚ}
    (h : valid U b P) : Whole (weight b U * P U) := by
  induction U using Finset.induction_on generalizing P with
  | empty =>
    simpa [weight,twist_empty] using h ∅ (subset_refl _)
  | @insert j U hj ih =>
    obtain ⟨a,c⟩ := (restrict b P hj).mp h
    have hm := w_mul (den_int (b j)) (ih c)
    have hn := w_mul (den_mul (b j)) (ih a)
    have ht := w_sub hm hn
    rw [show weight b (insert j U) = den (b j)*weight b U from prod_insert hj]
    convert ht using 1
    simp only [upper]
    ring

-- U is an inclusion-maximal index. There is no degree assumption elsewhere.
def isolated (P : Finset I → ℚ) (U V : Finset I) :=
  ∀ T ⊆ V, T.Nonempty → P (U ∪ T) = 0

theorem isolate_more {U V : Finset I} {j : I} (b : I → ℚ)
    {P : Finset I → ℚ} (h : isolated P U (insert j V)) :
    isolated P U V ∧ isolated (upper j b P) U V ∧ upper j b P U = b j * P U := by
  have part : isolated P U V := fun T inc => h T (inc.trans (subset_insert _ _))
  refine ⟨part,?_,?_⟩
  · intro T inc ne
    have ht := h (insert j T) (insert_subset_insert j inc) (insert_nonempty _ _)
    rw [union_insert] at ht
    rw [upper,ht,part T inc ne,mul_zero,add_zero]
  · have ht := h {j} (singleton_subset_iff.mpr (mem_insert_self _ _)) (singleton_nonempty _)
    rw [union_singleton] at ht
    rw [upper,ht,zero_add]

end Folio
