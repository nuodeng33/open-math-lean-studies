module

public import StructureCompetition.Physical45.CubicLayer

/-! NIL-PHYSICAL-44. The ordinary-to-cubic first variation and its explicit linear section. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

namespace Center
variable (y : Center)

def variation (P : Ambient) : ℝ[X] :=
  make P - P 44 • y.origin - (P 43 / 44) • derivative y.origin

def direction (P : Ambient) : Cubic := fun i => y.proj i (y.variation P)

theorem direction_value (P : Ambient) (i : Fin 10) :
    y.direction P i = y.proj i (make P) - if i = 0 then P 43 * y.e₄/11 else 0 := by
  rw [direction,variation,map_sub,map_sub,map_smul,map_smul,y.proj_origin,
    y.proj_derivative,smul_zero,sub_zero,smul_eq_mul]
  split <;> ring

def branch (i : Fin 10) : Ambient := coordinates 45 (y.lift i)

lemma lift_degree (i : Fin 10) : (y.lift i).natDegree ≤ 39 := by
  rw [lift,t,← row_block _ _ _ (by decide),(row_top ..).2]
  omega

lemma lift_make (i : Fin 10) : make (y.branch i) = y.lift i :=
  make_inv ((y.lift_degree i).trans_lt (by decide))

lemma lift_high (i : Fin 10) (j : Fin 45) (hj : 39 < j.val) : y.branch i j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((y.lift_degree i).trans_lt hj)

def put (w : Cubic) : Ambient := ∑ i : Fin 10, w i • y.branch i

lemma put_high (w : Cubic) (j : Fin 45) (hj : 39 < j.val) : y.put w j = 0 := by
  simp [put,Finset.sum_apply,fun i => y.lift_high i j hj]

lemma put_make (w : Cubic) : make (y.put w) = ∑ i : Fin 10, w i • y.lift i := by
  ext j
  by_cases h : j < 45
  · rw [make_get _ (⟨j,h⟩ : Fin 45)]
    simp [put,Finset.sum_apply,branch,coordinates,smul_eq_C_mul]
  rw [make_high _ (by omega),finsetSum_coeff]
  symm
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_eq_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
    ((y.lift_degree i).trans_lt (by omega)),mul_zero]

theorem right_inverse (w : Cubic) : y.direction (y.put w) = w := by
  ext j
  rw [direction_value,y.put_high w 43 (by decide),put_make,map_sum]
  simp [y.proj_lift]

theorem direction_surjective : Function.Surjective y.direction :=
  fun w => ⟨_,y.right_inverse w⟩

end Center

end
end StructureCompetition.Physical45
