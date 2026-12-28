import Ch10Closure.ODOriginalClosure
import StructureCompetition.PencilSelection.SeedRegular

/-! The centers in the two certificates have different dyadic precision.
Use the forward error of the contraction to put actual solutions strictly
inside both boxes. -/
namespace Ch10Closure.OneDirection
open Polynomial Ch10Closure.PromotionFullRank StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

set_option maxRecDepth 32000
set_option maxHeartbeats 1600000

def listSeed (z : SeedVector) : List ℝ := List.ofFn z

theorem listSeed_get (z : SeedVector) (i : ℕ) (hi : i < 43) :
    (listSeed z).getD i 0 = z ⟨i,hi⟩ := by
  have h : i < (listSeed z).length := by simpa only [listSeed,List.length_ofFn] using hi
  rw [List.getD_eq_get (listSeed z) 0 ⟨i,h⟩]
  simp only [listSeed,List.get_eq_getElem,List.getElem_ofFn]

theorem center_comparison_rat (i : Fin 43) :
    |((jetSeed[i.val]?.getD 0 : ℤ) : ℚ)/jetUnit - center.getD i.val 0| < 1/2^199 := by
  fin_cases i <;> decide +kernel

theorem center_comparison (i : Fin 43) :
    |seedCenter i - (center.getD i.val 0 : ℚ)| < 1/2^199 := by
  have h := (Rat.cast_lt (K:=ℝ)).mpr (center_comparison_rat i)
  simp only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
    Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at h
  exact h

theorem solution_near_center {B : SeedVector →ₗ[ℝ] SeedVector} {z : SeedVector}
    (s : SeedSystem seedCenter B seedMap) (hz : z ∈ jetBox seedCenter)
    (he : ‖seedMap z‖ ≤ targetRadius) :
    ‖z - seedCenter‖ < 1/2^101 := by
  have h₁ := (s.shrink (B (seedMap z)) hz (box_center seedCenter)).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) (by norm_num))
  let g := jetStep B seedMap (B (seedMap z))
  have fix : g z = z := sub_add_cancel _ _
  have h₂ : dist (g seedCenter) seedCenter ≤ 2^32*targetRadius + 1/2^160 := by
    rw [dist_eq_norm,show g seedCenter - seedCenter =
      B (seedMap z) - B (seedMap seedCenter) by unfold g jetStep; abel]
    exact (norm_sub_le ..).trans (add_le_add
      ((s.bound _).trans (mul_le_mul_of_nonneg_left he (by positivity))) s.small)
  rw [← dist_eq_norm]
  calc
    _ = dist (g z) seedCenter := by rw [fix]
    _ ≤ dist (g z) (g seedCenter) + dist (g seedCenter) seedCenter := dist_triangle ..
    _ ≤ 1/4*jetRadius + (2^32*targetRadius + 1/2^160) := add_le_add h₁ h₂
    _ < _ := by norm_num [targetRadius,jetRadius]

theorem original_box_of_solution {B : SeedVector →ₗ[ℝ] SeedVector} {z : SeedVector}
    (s : SeedSystem seedCenter B seedMap) (hz : z ∈ jetBox seedCenter)
    (he : ‖seedMap z‖ ≤ targetRadius) :
    OriginalBox (listSeed z) := by
  refine ⟨by simp [listSeed],?_⟩
  intro i hi
  let j : Fin 43 := ⟨i,hi⟩
  have d := (norm_le_pi_norm (z - seedCenter) j).trans_lt (solution_near_center s hz he)
  rw [Real.norm_eq_abs,Pi.sub_apply] at d
  rw [listSeed_get z i hi]
  exact (abs_sub_le (z j) (seedCenter j) ((center.getD j.val 0:ℚ):ℝ)).trans
    ((add_lt_add d (center_comparison j)).le.trans (by norm_num))

end
end Ch10Closure.OneDirection
