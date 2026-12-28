import OrbitZeroAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The exact rows used in the two low-degree tests. -/

namespace MF25.OrbitZero
open Polynomial StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section

set_option maxHeartbeats 500000
theorem row43 {x : VectorAt 4} (h : x ∈ domain 4) (a b : ℝ) :
    (move (polynomial x) a b).coeff 3 = a^3 * (4*x 4*b+x 3) := by
  rw [move_coeff _ (polynomial_degree h).1.le]
  norm_num [Finset.sum_range_succ,Nat.choose,input_coeff (x:=x) 3 (by decide),input_coeff (x:=x) 4 (by decide)]
  left
  ring

theorem row64 {x : VectorAt 6} (h : x ∈ domain 6) (a b : ℝ) :
    (move (polynomial x) a b).coeff 4 = a^4 * (x 4+5*x 5*b+15*x 6*b^2) := by
  rw [move_coeff _ (polynomial_degree h).1.le]
  norm_num [Finset.sum_range_succ,Nat.choose,input_coeff (x:=x) 4 (by decide),input_coeff (x:=x) 5 (by decide),input_coeff (x:=x) 6 (by decide)]

theorem row65 {x : VectorAt 6} (h : x ∈ domain 6) (a b : ℝ) :
    (move (polynomial x) a b).coeff 5 = a^5 * (x 5+6*x 6*b) := by
  rw [move_coeff _ (polynomial_degree h).1.le]
  norm_num [Finset.sum_range_succ,Nat.choose,input_coeff (x:=x) 5 (by decide),input_coeff (x:=x) 6 (by decide)]

theorem row66 {x : VectorAt 6} (h : x ∈ domain 6) (a b : ℝ) :
    (move (polynomial x) a b).coeff 6 = a^6 * (x 6) := by
  rw [move_coeff _ (polynomial_degree h).1.le]
  norm_num [Finset.sum_range_succ,Nat.choose,input_coeff (x:=x) 6 (by decide)]

theorem row76 {x : VectorAt 7} (h : x ∈ domain 7) (a b : ℝ) :
    (move (polynomial x) a b).coeff 6 = a^6 * (x 6+7*x 7*b) := by
  rw [move_coeff _ (polynomial_degree h).1.le]
  norm_num [Finset.sum_range_succ,Nat.choose,input_coeff (x:=x) 6 (by decide),input_coeff (x:=x) 7 (by decide)]

theorem row86 {x : VectorAt 8} (h : x ∈ domain 8) (a b : ℝ) :
    (move (polynomial x) a b).coeff 6 = a^6 * (x 6+7*x 7*b+28*x 8*b^2) := by
  rw [move_coeff _ (polynomial_degree h).1.le]
  norm_num [Finset.sum_range_succ,Nat.choose,input_coeff (x:=x) 6 (by decide),input_coeff (x:=x) 7 (by decide),input_coeff (x:=x) 8 (by decide)]

theorem quartic : domain 4 ⊆ image B 4 := by
  intro x hx
  have nz : x 4 ≠ 0 := hx
  let b := -x 3 / (4*x 4)
  have d := (degree_move (polynomial x) one_ne_zero b).trans (polynomial_degree hx).1
  apply (possible hx).mpr
  refine ⟨1,b,one_ne_zero,by omega,?_,coeff_eq_zero_of_natDegree_lt (by omega),?_⟩
  · rw [row43 hx]
    unfold b
    field_simp
    ring
  simp (disch := omega) only [coeff_eq_zero_of_natDegree_lt,sub_zero,add_zero]

theorem septic : domain 7 ⊆ image S 7 := by
  intro x hx
  have nz : x 7 ≠ 0 := hx
  let b := -x 6 / (7*x 7)
  have d := (degree_move (polynomial x) one_ne_zero b).trans (polynomial_degree hx).1
  apply (possible hx).mpr
  refine ⟨1,b,one_ne_zero,by omega,?_,coeff_eq_zero_of_natDegree_lt (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega)⟩
  rw [row76 hx]
  unfold b
  field_simp
  ring

#print axioms quartic
#print axioms septic

end
end MF25.OrbitZero
