module

public import StructureCompetition.Physical45.PackedSystem

/-! The target equations in layer 1 written without sums. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

variable {u : Eleven} {f g : ℕ → ℝ} {w : Cubic}

set_option maxHeartbeats 800000 in
lemma Rows.r5 (h : Rows u f g w) :
    f 0 * g 13 + f 1 * g 12 + f 12 * g 1 + f 13 * g 0 +
      (u 9 * (u 2) + u 10 * (u 0)) = 0 := by
  have e := h 1 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r9 (h : Rows u f g w) :
    f 0 * g 14 + f 1 * g 13 + f 2 * g 12 + f 12 * g 2 +
      f 13 * g 1 + f 14 * g 0 +
      (u 9 * (u 1)) = 0 := by
  have e := h 2 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r13 (h : Rows u f g w) :
    f 0 * g 15 + f 1 * g 14 + f 2 * g 13 + f 3 * g 12 +
      f 12 * g 3 + f 13 * g 2 + f 14 * g 1 + f 15 * g 0 = 0 := by
  have e := h 3 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r17 (h : Rows u f g w) :
    f 0 * g 16 + f 1 * g 15 + f 2 * g 14 + f 3 * g 13 +
      f 4 * g 12 + f 12 * g 4 + f 13 * g 3 + f 14 * g 2 +
      f 15 * g 1 + f 16 * g 0 = 0 := by
  have e := h 4 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r21 (h : Rows u f g w) :
    f 1 * g 16 + f 2 * g 15 + f 3 * g 14 + f 4 * g 13 +
      f 5 * g 12 + f 12 * g 5 + f 13 * g 4 + f 14 * g 3 +
      f 15 * g 2 + f 16 * g 1 + f 17 * g 0 = 0 := by
  have e := h 5 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r25 (h : Rows u f g w) :
    f 2 * g 16 + f 3 * g 15 + f 4 * g 14 + f 5 * g 13 +
      f 6 * g 12 + f 13 * g 5 + f 14 * g 4 + f 15 * g 3 +
      f 16 * g 2 + f 17 * g 1 = 0 := by
  have e := h 6 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r29 (h : Rows u f g w) :
    f 3 * g 16 + f 4 * g 15 + f 5 * g 14 + f 6 * g 13 +
      f 14 * g 5 + f 15 * g 4 + f 16 * g 3 + f 17 * g 2 = 0 := by
  have e := h 7 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r33 (h : Rows u f g w) :
    f 4 * g 16 + f 5 * g 15 + f 6 * g 14 + f 15 * g 5 +
      f 16 * g 4 + f 17 * g 3 = 0 := by
  have e := h 8 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r37 (h : Rows u f g w) :
    f 5 * g 16 + f 6 * g 15 + f 16 * g 5 + f 17 * g 4 = 0 := by
  have e := h 9 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r41 (h : Rows u f g w) :
    f 6 * g 16 + f 17 * g 5 = 0 := by
  have e := h 10 1 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

end
end StructureCompetition.Physical45.Radial
