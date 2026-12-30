import FolioFactor
namespace Folio
open Finset
variable {I : Type*} [DecidableEq I]

def step (J : Finset I) (b : I → ℚ) (U : Finset I) :=
  weight b (J \ U) * (weight b U)⁻¹

theorem step_ne (J : Finset I) (b : I → ℚ) (U : Finset I) :
    step J b U ≠ 0 :=
  mul_ne_zero (w_ne _ _) (inv_ne_zero (w_ne _ _))

theorem one_top (J : Finset I) (b : I → ℚ) (U : Finset I) :
    ∃ P : Finset I → ℚ, valid J b P ∧ P U = step J b U ∧
        ∀ V, ¬V ⊆ U → P V = 0 := by
  choose n hn en using fun j => lower (b j)
  let r := fun j => if j ∈ U then n j else den (b j)
  let p := fun j => if j ∈ U then (den (b j))⁻¹ else 0
  refine ⟨bundle J p r, bundle_valid J p r b ?_ ?_, ?_, ?_⟩
  · intro j
    by_cases h : j ∈ U
    · simpa only [r, ite_eq_left h] using hn j
    · simpa only [r,ite_eq_right h] using den_int (b j)
  · intro j
    by_cases h : j ∈ U
    · rw [add_comm]
      simpa only [p,r,ite_eq_left h] using en j
    · simp only [p,r,ite_eq_right h,add_zero,mul_comm (b j)]
      exact den_mul (b j)
  · have a : (∏ j ∈ U, p j) = (weight b U)⁻¹ := by
      unfold weight
      rw [←prod_inv_distrib]
      exact prod_congr rfl (fun j hj => ite_eq_left hj)
    have c : (∏ j ∈ J \ U, r j) = weight b (J \ U) :=
      prod_congr rfl (fun j hj => ite_eq_right (mem_sdiff.mp hj).2)
    rw [bundle, a, c, step, mul_comm]
  · intro V h
    obtain ⟨j,hj,h0⟩ := not_subset.mp h
    have e : p j = 0 := ite_eq_right h0
    rw [bundle,prod_eq_zero hj e,zero_mul]

end Folio
