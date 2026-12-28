import AffinePrefixTransform
import PrefixTwentyPolynomial
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection MF25.PrefixTwenty.Arm
open scoped Polynomial
noncomputable section
def armZ (H : ℝ[X]) : ℝ := H.coeff 11/2
def armY (H : ℝ[X]) : ℝ := (H.coeff 10-armZ H^2)/2
def armL (H : ℝ[X]) : ℝ := (H.coeff 9-2*armZ H*armY H)/2
def armB (H : ℝ[X]) : ℝ := (H.coeff 8-armY H^2-2*armZ H*armL H)/2
def armC (H : ℝ[X]) : ℝ := (H.coeff 7-2*armZ H*armB H-2*armY H*armL H)/2
def upperArm (H : ℝ[X]) : ℝ[X] := arm (armZ H) (armY H) (armL H) (armB H) (armC H)
def upperRemainder (H : ℝ[X]) : ℝ[X] := H-(upperArm H)^2
def lowerRemainder (H : ℝ[X]) : ℝ[X] :=
  upperRemainder H-C ((upperRemainder H).coeff 6)*upperArm H
theorem upperArm_cap (H : ℝ[X]) : (upperArm H).natDegree≤6 := arm_cap ..
theorem upperArm_head (H : ℝ[X]) : (upperArm H).coeff 6=1 := by
  simp [upperArm,arm,coeff_X_pow]
theorem upperArm_zero (H : ℝ[X]) : (upperArm H).coeff 0=0 := by
  simp [upperArm,arm,coeff_X_pow,coeff_X]
theorem upperArm_degree (H : ℝ[X]) : (upperArm H).natDegree=6 :=
  natDegree_eq_of_le_of_coeff_ne_zero (upperArm_cap H) ((upperArm_head H).trans_ne one_ne_zero)
theorem upperArm_monic (H : ℝ[X]) : (upperArm H).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (upperArm_cap H) (upperArm_head H)
theorem upperRemainder_rows (H : ℝ[X]) (h : H.coeff 12=1) :
    ∀ (i : ℕ) (_ : 7 ≤ i) (_ : i ≤ 12), (upperRemainder H).coeff i=0 := by
  intro i h1 h2
  interval_cases i <;> simp only [upperRemainder,coeff_sub,upperArm,
    sq7,sq8,sq9,sq10,sq11,sq12,armC,armB,armL,armY,armZ,h] <;> ring
theorem upperRemainder_cap (H : ℝ[X]) (hd : H.natDegree=12) (hm : H.Monic) :
    (upperRemainder H).natDegree≤6 := by
  have hc : H.coeff 12=1 := by rw [←hd,hm.coeff_natDegree]
  have cap : (upperRemainder H).natDegree≤12 := by
    unfold upperRemainder
    apply (natDegree_sub_le ..).trans
    rw [hd,natDegree_pow,upperArm_degree]
    norm_num
  by_contra! hh
  have e := upperRemainder_rows H hc _ hh cap
  rw [←leadingCoeff] at e
  have eq := leadingCoeff_eq_zero.mp e
  simp [eq] at hh
theorem lowerRemainder_cap (H : ℝ[X]) (hd : H.natDegree=12) (hm : H.Monic) :
    (lowerRemainder H).natDegree≤5 := by
  have hJ := upperRemainder_cap H hd hm
  have cap : (lowerRemainder H).natDegree≤6 :=
    (natDegree_sub_le ..).trans (max_le hJ ((natDegree_C_mul_le ..).trans (upperArm_cap H)))
  by_contra! hh
  have e : (lowerRemainder H).coeff 6=0 := by
    rw [lowerRemainder,coeff_sub,coeff_C_mul,upperArm_head,mul_one,sub_self]
  have k : (lowerRemainder H).natDegree=6 := by omega
  rw [←k,←leadingCoeff] at e
  have eq := leadingCoeff_eq_zero.mp e
  simp [eq] at hh
theorem arm_rows_iff (θ : Parameters) (H : ℝ[X]) (hd : H.natDegree=12) (hm : H.Monic) :
    upperArm H ∈ space θ ∧ upperRemainder H ∈ space θ ↔
      missing θ (upperArm H)=0 ∧ missing θ (lowerRemainder H)=0 := by
  unfold lowerRemainder
  constructor
  · rintro ⟨hn,hJ⟩
    exact ⟨((mem_space _).mp hn).2,((mem_space _).mp
       ((space θ).sub_mem hJ (mul_C_mem _ hn))).2⟩
  · rintro ⟨hn,hE⟩
    have hn' : upperArm H ∈ space θ := (mem_space _).mpr ⟨upperArm_cap H,hn⟩
    have he : lowerRemainder H ∈ space θ :=
      (mem_space _).mpr ⟨(lowerRemainder_cap H hd hm).trans (by decide),hE⟩
    have s := (space θ).add_mem he (mul_C_mem ((upperRemainder H).coeff 6) hn')
    simp only [lowerRemainder,sub_add_cancel] at s
    exact ⟨hn',s⟩
#print axioms arm_rows_iff
end
end StructureCompetition.PrefixFamilies
