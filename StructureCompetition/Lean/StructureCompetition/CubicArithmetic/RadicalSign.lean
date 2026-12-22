module

public import StructureCompetition.CubicArithmetic.DyadicLoop

/-! The complete integer sign test for rational sums of integer square roots, including exact cancellation. -/
@[expose] public section
namespace StructureCompetition.CubicArithmetic

open Filter Topology

namespace DyadicTest

def radicalSign (l : List Term) : Ordering :=
  if h : ∀ a ∈ group l, a.1 = 0 then .eq
  else loop (prepare l) (prepare_nonzero l h) 0

theorem sign_correct (l : List Term) :
    radicalSign l = if readQ l = 0 then .eq else if 0 < readQ l then .gt else .lt := by
  rw [radicalSign]
  split
  next h => rw [ite_eq_left ((group_zero l).mp h)]
  next h =>
    rw [ite_eq_right (mt (group_zero l).mpr h),loop_correct,prepare_value]
    have hd : (0:ℝ) < (denominator (group l):ℝ) := by exact_mod_cast denominator_pos (group l)
    simp only [mul_pos_iff_of_pos_left hd]

theorem sign_zero (l : List Term) : radicalSign l = .eq ↔ readQ l = 0 := by
  rw [sign_correct]
  split_ifs <;> simp_all

theorem sign_pos (l : List Term) : radicalSign l = .gt ↔ 0 < readQ l := by
  rw [sign_correct]
  split_ifs <;> simp_all

theorem sign_neg (l : List Term) : radicalSign l = .lt ↔ readQ l < 0 := by
  rw [sign_correct]
  split_ifs <;> simp_all <;> order

end DyadicTest

end StructureCompetition.CubicArithmetic
