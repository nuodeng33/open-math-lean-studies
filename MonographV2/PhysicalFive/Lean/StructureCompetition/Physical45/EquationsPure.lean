module

public import StructureCompetition.Physical45.PackedSystem

/-! The target equations in layer 0 written without sums. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

variable {u : Eleven} {f g : ℕ → ℝ} {w : Cubic}

set_option maxHeartbeats 800000 in
lemma Rows.r8 (h : Rows u f g w) :
    f 0 * g 2 + f 1 * g 1 + f 2 * g 0 +
      (u 10) = 0 := by
  have e := h 2 0 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r12 (h : Rows u f g w) :
    f 0 * g 3 + f 1 * g 2 + f 2 * g 1 + f 3 * g 0 +
      (u 9) = 0 := by
  have e := h 3 0 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r16 (h : Rows u f g w) :
    f 0 * g 4 + f 1 * g 3 + f 2 * g 2 + f 3 * g 1 +
      f 4 * g 0 = 0 := by
  have e := h 4 0 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r20 (h : Rows u f g w) :
    f 0 * g 5 + f 1 * g 4 + f 2 * g 3 + f 3 * g 2 +
      f 4 * g 1 + f 5 * g 0 = 0 := by
  have e := h 5 0 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r24 (h : Rows u f g w) :
    f 1 * g 5 + f 2 * g 4 + f 3 * g 3 + f 4 * g 2 +
      f 5 * g 1 + f 6 * g 0 = 0 := by
  have e := h 6 0 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r28 (h : Rows u f g w) :
    f 2 * g 5 + f 3 * g 4 + f 4 * g 3 + f 5 * g 2 +
      f 6 * g 1 = 0 := by
  have e := h 7 0 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r32 (h : Rows u f g w) :
    f 3 * g 5 + f 4 * g 4 + f 5 * g 3 + f 6 * g 2 = 0 := by
  have e := h 8 0 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r36 (h : Rows u f g w) :
    f 4 * g 5 + f 5 * g 4 + f 6 * g 3 = 0 := by
  have e := h 9 0 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r40 (h : Rows u f g w) :
    f 5 * g 5 + f 6 * g 4 = 0 := by
  have e := h 10 0 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

end
end StructureCompetition.Physical45.Radial
