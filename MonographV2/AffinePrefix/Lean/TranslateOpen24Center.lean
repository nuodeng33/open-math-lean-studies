import AffinePrefixDegree24
import AffinePrefixArmUnique
import AffinePrefixLocalCrossing
import StructureCompetition.PrefixFamilies.Domain

/-! Open translation locus in degree 24. The cubic is strictly
monotone near the chosen interval, so the local crossing uses only
continuous coefficients and the intermediate value theorem. -/
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection MF25.PrefixTwenty.Arm Set
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 900000

theorem open_arm_rows {T : Type*} [TopologicalSpace T] {H : T → ℝ[X]}
    (h : RowContinuous H) :
    Continuous (fun p => armZ (H p)) ∧ Continuous (fun p => armY (H p)) ∧
    Continuous (fun p => armL (H p)) ∧ RowContinuous (fun p => lowerRemainder (H p)) := by
  have z : Continuous (fun p => armZ (H p)) := (h 11).div_const _
  have y : Continuous (fun p => armY (H p)) := ((h 10).sub (z.pow 2)).div_const _
  have l : Continuous (fun p => armL (H p)) :=
    ((h 9).sub ((continuous_const.mul z).mul y)).div_const _
  have b : Continuous (fun p => armB (H p)) :=
    (((h 8).sub (y.pow 2)).sub ((continuous_const.mul z).mul l)).div_const _
  have c : Continuous (fun p => armC (H p)) :=
    (((h 7).sub ((continuous_const.mul z).mul b)).sub ((continuous_const.mul y).mul l)).div_const _
  have up : RowContinuous (fun p => upperArm (H p)) := by
    intro i
    simp only [upperArm,arm,coeff_add,coeff_C_mul]
    fun_prop
  have rem : RowContinuous (fun p => upperRemainder (H p)) := h.sub up.square
  refine ⟨z,y,l,rem.sub ?_⟩
  intro i
  simp only [coeff_C_mul]
  exact (rem 6).mul (up i)

/-- A whole one-parameter interval over the same centered monic target.
After removing the sextic, its remainder is exactly (t−1)X³. -/
theorem open_arm_center (θ : Parameters) :
    ∃ Y W : ℝ[X], Y.Monic ∧ Y.natDegree = 24 ∧ RootAtInfinity 12 Y W ∧ ∀ t : ℝ,
      let H := H24 Y W t
      armZ H = 0 ∧ armY H = (1+6*depressedA θ)/4 ∧ armL H = depressedB θ ∧
      lowerRemainder H = C (t-1)*X^3 := by
  let y := (1+6*depressedA θ)/4
  let n := arm 0 y (depressedB θ) 0 0
  have h6 : n.coeff 6 = 1 := by simp [n,arm,coeff_X_pow]
  have hn : n.natDegree = 6 := natDegree_eq_of_le_of_coeff_ne_zero (arm_cap ..)
    (h6.trans_ne one_ne_zero)
  have mn : n.Monic := monic_of_natDegree_le_of_coeff_eq_one _ hn.le h6
  have hz : n.coeff 0 = 0 := by simp [n,arm,coeff_X_pow]
  let W := n^2-X^3
  let Y := W^2-X^3
  have short : (X^3 : ℝ[X]).natDegree < (n^2).natDegree := by
    rw [natDegree_X_pow,natDegree_pow,hn];decide
  have hw : W.natDegree = 12 := by
    rw [show W=n^2-X^3 from rfl,natDegree_sub_eq_left_of_natDegree_lt short,natDegree_pow,hn]
  have mw : W.Monic := (mn.pow 2).sub_of_left (degree_lt_degree short)
  have sh : (X^3 : ℝ[X]).natDegree < (W^2).natDegree := by
    rw [natDegree_X_pow,natDegree_pow,hw];decide
  have hy : Y.natDegree = 24 := by
    unfold Y
    rw [natDegree_sub_eq_left_of_natDegree_lt sh,natDegree_pow,hw]
  have my : Y.Monic := (mw.pow 2).sub_of_left (degree_lt_degree sh)
  have err : W^2-Y=X^3 := by unfold Y;ring
  refine ⟨Y,W,my,hy,⟨mw,hw,by rw [err,natDegree_X_pow];decide⟩,?_⟩
  intro t
  let H := H24 Y W t
  have eq : H-n^2=C (t-1)*X^3 := by rw [show H=H24 Y W t from rfl,H24,err,map_sub,map_one]; unfold W;ring
  have cap : (H-n^2).natDegree ≤ 6 := by
    rw [eq]
    exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow];decide)
  have e : upperArm H = n := (upperArm_unique mn hn hz cap).symm
  have z : armZ H = 0 := by
    have h := congrArg (fun p : ℝ[X] => p.coeff 5) e
    simpa [upperArm,n,arm,coeff_X_pow] using h
  have yy : armY H = y := by
    have h := congrArg (fun p : ℝ[X] => p.coeff 4) e
    simpa [upperArm,n,arm,coeff_X_pow] using h
  have l : armL H = depressedB θ := by
    have h := congrArg (fun p : ℝ[X] => p.coeff 3) e
    simpa [upperArm,n,arm,coeff_X_pow] using h
  refine ⟨z,yy,l,?_⟩
  change lowerRemainder H = _
  have top : (C (t-1)*X^3).coeff 6 = 0 := by rw [coeff_C_mul,coeff_X_pow];norm_num
  rw [lowerRemainder,upperRemainder,e,eq,top,map_zero,zero_mul,sub_zero]

#print axioms open_arm_rows
#print axioms open_arm_center
end
end StructureCompetition.PrefixFamilies
