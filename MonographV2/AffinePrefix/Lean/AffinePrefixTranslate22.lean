import AffinePrefixArm
import Prefix22Ingress
import AffinePrefixProgramInverse
import StructureCompetition.PrefixFamilies.ExactFilter
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection MF25.PrefixTwenty.Arm
open scoped Polynomial
noncomputable section
def transD (W : ℝ[X]) (z : ℝ) := C (1/2:ℝ)*X+C (z-W.coeff 10/2)
def transH (Y W : ℝ[X]) (z : ℝ) := W^2-Y+C 2*W*transD W z
theorem transD_degree (W : ℝ[X]) (z : ℝ) : (transD W z).natDegree≤1 := by
  unfold transD
  compute_degree!
theorem transH_coeff (Y W : ℝ[X]) (z : ℝ) (i : ℕ) (hi : 0 < i) :
    (transH Y W z).coeff i=(W^2-Y).coeff i+W.coeff (i-1)+(2*z-W.coeff 10)*W.coeff i := by
  rw [transH,coeff_add,transD,MF25.Prefix22.Hcoeff W (z-W.coeff 10/2) i hi]
  ring
theorem transH_monic {Y W : ℝ[X]} (root : RootAtInfinity 11 Y W) (z : ℝ) :
    (transH Y W z).Monic ∧ (transH Y W z).natDegree=12 := by
  have cap : (transH Y W z).natDegree ≤12 := by
    unfold transH
    apply (natDegree_add_le ..).trans
    apply max_le (root.error.le.trans (by decide))
    apply (natDegree_mul_le ..).trans
    have hh := (natDegree_C_mul_le (2:ℝ) W).trans_eq root.degree
    have d := transD_degree W z
    omega
  have h11 : W.coeff 11=1 := by rw [←root.degree,root.monic.coeff_natDegree]
  have h12 : W.coeff 12=0 := coeff_eq_zero_of_natDegree_lt (by rw [root.degree];decide)
  have hR12 : (W^2-Y).coeff 12=0 := coeff_eq_zero_of_natDegree_lt (root.error.trans (by decide))
  have top : (transH Y W z).coeff 12=1 := by
    rw [transH_coeff _ _ _ _ (by decide),hR12,show 12-1=11 by decide,h11,h12]
    ring
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ cap top,natDegree_eq_of_le_of_coeff_ne_zero cap (top.trans_ne one_ne_zero)⟩
theorem transH_Z {Y W : ℝ[X]} (root : RootAtInfinity 11 Y W) (z : ℝ) :
    armZ (transH Y W z)=z := by
  have h11 : W.coeff 11=1 := by rw [←root.degree,root.monic.coeff_natDegree]
  rw [armZ,transH_coeff _ _ _ _ (by decide),coeff_eq_zero_of_natDegree_lt root.error,
    show 11-1=10 by decide,h11]
  ring
theorem transH_correction {Y W : ℝ[X]} (root : RootAtInfinity 11 Y W) (z : ℝ) :
    Correction 11 W (upperArm (transH Y W z)) (transD W z) := by
  let H := transH Y W z
  obtain ⟨hm,hd⟩ := transH_monic root z
  have cap := upperRemainder_cap H hd hm
  refine ⟨root.monic,root.degree,upperArm_monic _,upperArm_degree _,?_,?_⟩
  · exact transD_degree W z
  intro i hi
  have e := coeff_eq_zero_of_natDegree_lt (show (upperRemainder H).natDegree < i by omega)
  have r : (W^2-Y).coeff i=0 := coeff_eq_zero_of_natDegree_lt (root.error.trans_le hi)
  change ((W^2-Y+C 2*W*transD W z)-(upperArm H)^2).coeff i=0 at e
  rw [coeff_sub,coeff_add,r,mul_assoc,coeff_C_mul,zero_add] at e
  linarith
theorem translate22_realize {Y W : ℝ[X]} (root : RootAtInfinity 11 Y W)
    (dim : Y.natDegree=22) (mon : Y.Monic) (θ : Parameters) (z q : ℝ)
    (hF : missing (transformed θ 1 q) (upperArm (transH Y W z))=0)
    (hG : missing (transformed θ 1 q) (lowerRemainder (transH Y W z))=0) :
    runs θ 2 (taylor (q+θ.u/4) Y) := by
  let H := transH Y W z
  let n := upperArm H
  let D := transD W z
  let θ' := transformed θ 1 q
  obtain ⟨hm,hd⟩ := transH_monic root z
  obtain ⟨hn,hJ⟩ := (arm_rows_iff θ' H hd hm).mpr ⟨hF,hG⟩
  have cor : Correction 11 W n D := transH_correction root z
  have hs : shortComparison 1 Y W D n=upperRemainder H := by
    simp [shortComparison,upperRemainder,H,n,D,transH]
  have test : LowTests θ' n (discrepancy 1 Y W D n) := by
    apply (tests_iff root (by decide) (by decide) cor).mpr
    refine ⟨hn,(omit_square cor (by decide)).mpr ?_⟩
    rwa [hs]
  have f : FilterData θ' 11 Y W 1 n D :=
    ⟨one_ne_zero,cor,upperArm_zero H,test⟩
  have r := f.realize (by simpa using dim) root (by decide) (by decide) mon
  have e := runs_transformed_forward (a:=1) (q:=q) (by norm_num) r
  change runs θ 2 (Y.comp (C 1*X+C (q+1*θ.u/4))) at e
  simpa [taylor_apply] using e
#print axioms translate22_realize
end
end StructureCompetition.PrefixFamilies
