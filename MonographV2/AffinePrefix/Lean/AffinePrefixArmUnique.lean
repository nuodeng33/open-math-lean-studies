import AffinePrefixTranslate22
namespace StructureCompetition.PrefixFamilies
open Polynomial MF25.PrefixTwenty.Arm
open scoped Polynomial
noncomputable section
theorem upperArm_unique {H n : ℝ[X]} (hm : n.Monic) (hd : n.natDegree=6)
    (hz : n.coeff 0=0) (cap : (H-n^2).natDegree≤6) : n=upperArm H := by
  have repr := MF25.Prefix22.arm_repr hm hd hz
  have rows (i:ℕ) (hi : 6 < i) : H.coeff i=(n^2).coeff i := by
    have e := coeff_eq_zero_of_natDegree_lt (cap.trans_lt hi)
    rw [coeff_sub,sub_eq_zero] at e
    exact e
  have hz' : n.coeff 5=armZ H := by
    have r := rows 11 (by decide)
    rw [repr,sq11] at r
    unfold armZ
    linarith only [r]
  have hy' : n.coeff 4=armY H := by
    have r := rows 10 (by decide)
    rw [repr,sq10,hz'] at r
    unfold armY
    linarith only [r]
  have hl' : n.coeff 3=armL H := by
    have r := rows 9 (by decide)
    rw [repr,sq9,hz',hy'] at r
    unfold armL
    linarith only [r]
  have hb' : n.coeff 2=armB H := by
    have r := rows 8 (by decide)
    rw [repr,sq8,hz',hy',hl'] at r
    unfold armB
    linarith only [r]
  have hc' : n.coeff 1=armC H := by
    have r := rows 7 (by decide)
    rw [repr,sq7,hz',hy',hl',hb'] at r
    unfold armC
    linarith only [r]
  calc
    n = arm (n.coeff 5) (n.coeff 4) (n.coeff 3) (n.coeff 2) (n.coeff 1) := repr
    _ = upperArm H := by rw [hz',hy',hl',hb',hc'];rfl
#print axioms upperArm_unique
end
end StructureCompetition.PrefixFamilies
