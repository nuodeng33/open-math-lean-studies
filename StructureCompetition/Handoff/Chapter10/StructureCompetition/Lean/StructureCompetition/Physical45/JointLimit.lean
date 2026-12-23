module

public import StructureCompetition.Physical45.Continuity
public import StructureCompetition.Physical45.Variation

/-! NIL-PHYSICAL-44. Joint continuity of the exact first-order quotient in all ordinary directions and in scale. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Filter
open scoped Polynomial
noncomputable section

abbrev Data := Ambient × ℝ

lemma lead_continuous : Continuous (fun z : Data => lead z.1 z.2) := by
  unfold lead
  fun_prop

lemma data_at (P : Ambient) (i : Fin 45) :
    ContinuousAt (fun z : Data => z.1 i) (P,0) :=
  (continuous_apply i).continuousAt.comp continuousAt_fst

lemma shift_continuous (P : Ambient) :
    ContinuousAt (fun z : Data => shift z.1 z.2) (P,0) := by
  unfold shift
  exact (data_at P 43).neg.div
    (continuousAt_const.mul lead_continuous.continuousAt) (by norm_num [lead])

namespace Center
variable (y : Center)

theorem change_continuous (P : Ambient) (D : ℝ[X] →ₗ[ℝ] ℝ) :
    ContinuousAt (fun z : Data => D (y.change z.1 z.2)) (P,0) := by
  have hs := shift_continuous P
  have hu := continuousAt_snd.mul hs
  have hl := (lead_continuous.continuousAt (x := (P,0))).inv₀ (by simp [lead])
  simp only [change,map_smul,map_add,map_sub,smul_eq_mul]
  exact hl.mul (((continuous_shifted D hu continuousAt_fst).add
    (hs.mul (continuous_inc _ _ hu))).sub
      ((data_at P 44).mul continuousAt_const))

theorem direction_continuous : Continuous y.direction := by
  apply continuous_iff_continuousAt.mpr
  intro P
  apply continuousAt_pi.mpr
  intro i
  simp only [direction_value]
  by_cases h : i = 0
  · simp only [h,ite_true]
    exact (continuous_entry _ continuousAt_id).sub
      (((continuous_apply _).continuousAt.mul continuousAt_const).div_const _)
  simp only [h,ite_false,sub_zero]
  exact continuous_entry _ continuousAt_id

end Center

end
end StructureCompetition.Physical45
