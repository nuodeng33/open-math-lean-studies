import AffinePrefixTranslate22Common
import Mathlib.Analysis.Real.Sqrt
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection MF25.PrefixTwenty.Arm
open scoped Polynomial
noncomputable section
def H24 (Y W : ℝ[X]) (t : ℝ) := W+C t*(W^2-Y)
theorem H24_head {Y W : ℝ[X]} (root : RootAtInfinity 12 Y W) (t : ℝ) :
    (H24 Y W t).Monic ∧ (H24 Y W t).natDegree=12 := by
  have hlo : (C t*(W^2-Y)).natDegree < W.natDegree := by rw [root.degree];exact (natDegree_C_mul_le ..).trans_lt root.error
  exact ⟨root.monic.add_of_left (degree_lt_degree hlo),
    (natDegree_add_eq_left_of_natDegree_lt hlo).trans root.degree⟩
theorem H24_Z (Y W : ℝ[X]) (t : ℝ) :
    armZ (H24 Y W t) = (W.coeff 11+t*(W^2-Y).coeff 11)/2 := by
  unfold armZ H24
  rw [coeff_add,coeff_C_mul]
theorem H24_correction {Y W : ℝ[X]} (root : RootAtInfinity 12 Y W) (t : ℝ) :
    Correction 12 W (upperArm (H24 Y W t)) (C (1/2)) := by
  obtain ⟨hm,hd⟩ := H24_head root t
  have cap := upperRemainder_cap (H24 Y W t) hd hm
  refine ⟨root.monic,root.degree,upperArm_monic _,upperArm_degree _,by simp,?_⟩
  intro i hi
  have e := coeff_eq_zero_of_natDegree_lt (show (upperRemainder (H24 Y W t)).natDegree < i by omega)
  change (W+C t*(W^2-Y)-(upperArm (H24 Y W t))^2).coeff i=0 at e
  rw [coeff_sub,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (root.error.trans_le hi),mul_zero,add_zero] at e
  rw [mul_comm W,coeff_C_mul]
  linarith
theorem realize24 {Y W : ℝ[X]} (root : RootAtInfinity 12 Y W)
    (dim : Y.natDegree = 24) (mon : Y.Monic) (θ' : Parameters) (t : ℝ) (ht : 0<t)
    (hF : missing θ' (upperArm (H24 Y W t))=0)
    (hG : missing θ' (lowerRemainder (H24 Y W t))=0) :
    runs θ' 2 Y := by
  let H := H24 Y W t
  let n := upperArm H
  let a := (Real.sqrt t)⁻¹
  have ha : a≠0 := inv_ne_zero (Real.sqrt_pos.mpr ht).ne'
  have hscale : (a^2)⁻¹=t := by rw [show a=(Real.sqrt t)⁻¹ from rfl,inv_pow,inv_inv,Real.sq_sqrt ht.le]
  obtain ⟨hm,hd⟩ := H24_head root t
  obtain ⟨hn,hJ⟩ := (arm_rows_iff θ' H hd hm).mpr ⟨hF,hG⟩
  have cor : Correction 12 W n (C (1/2)) := H24_correction root t
  have hs : shortComparison a Y W (C (1/2)) n=upperRemainder H := by
    have two : C (2:ℝ)*C (1/2:ℝ)=1 := by rw [←map_mul];norm_num
    have cross : C 2*W*C (1/2:ℝ)=W := by rw [show C 2*W*C (1/2:ℝ)=(C 2*C (1/2:ℝ))*W by ring,two,one_mul]
    unfold shortComparison upperRemainder
    rw [hscale,cross]
    change C t*(W^2-Y)+W-(upperArm H)^2=H-(upperArm H)^2
    unfold H H24
    ring
  have test : LowTests θ' n (discrepancy a Y W (C (1/2)) n) := by
    apply (tests_iff root (by decide) (by decide) cor).mpr
    refine ⟨hn,(omit_square cor (by decide)).mpr ?_⟩
    rwa [hs]
  exact (FilterData.mk ha cor (upperArm_zero H) test).realize (by simpa using dim) root (by decide) (by decide) mon
#print axioms realize24
end
end StructureCompetition.PrefixFamilies
