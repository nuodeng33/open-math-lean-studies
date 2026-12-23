module

public import StructureCompetition.Physical45.PackedSystem

/-! The target equations in layer 2 written without sums. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

variable {u : Eleven} {f g : ℕ → ℝ} {w : Cubic}

set_option maxHeartbeats 800000 in
lemma Rows.r6 (h : Rows u f g w) :
    f 0 * g 25 + f 1 * g 24 + f 12 * g 13 + f 13 * g 12 +
      f 24 * g 1 + f 25 * g 0 +
      (u 9 * (u 5) + u 10 * (u 3)) = 0 := by
  have e := h 1 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r10 (h : Rows u f g w) :
    f 0 * g 26 + f 1 * g 25 + f 2 * g 24 + f 12 * g 14 +
      f 13 * g 13 + f 14 * g 12 + f 24 * g 2 + f 25 * g 1 +
      f 26 * g 0 +
      (u 9 * (u 4)) = 0 := by
  have e := h 2 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r14 (h : Rows u f g w) :
    f 0 * g 27 + f 1 * g 26 + f 2 * g 25 + f 3 * g 24 +
      f 12 * g 15 + f 13 * g 14 + f 14 * g 13 + f 15 * g 12 +
      f 24 * g 3 + f 25 * g 2 + f 26 * g 1 + f 27 * g 0 = 0 := by
  have e := h 3 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r18 (h : Rows u f g w) :
    f 0 * g 28 + f 1 * g 27 + f 2 * g 26 + f 3 * g 25 +
      f 4 * g 24 + f 12 * g 16 + f 13 * g 15 + f 14 * g 14 +
      f 15 * g 13 + f 16 * g 12 + f 24 * g 4 + f 25 * g 3 +
      f 26 * g 2 + f 27 * g 1 + f 28 * g 0 = 0 := by
  have e := h 4 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r22 (h : Rows u f g w) :
    f 1 * g 28 + f 2 * g 27 + f 3 * g 26 + f 4 * g 25 +
      f 5 * g 24 + f 13 * g 16 + f 14 * g 15 + f 15 * g 14 +
      f 16 * g 13 + f 17 * g 12 + f 24 * g 5 + f 25 * g 4 +
      f 26 * g 3 + f 27 * g 2 + f 28 * g 1 + f 29 * g 0 = 0 := by
  have e := h 5 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r26 (h : Rows u f g w) :
    f 2 * g 28 + f 3 * g 27 + f 4 * g 26 + f 5 * g 25 +
      f 6 * g 24 + f 14 * g 16 + f 15 * g 15 + f 16 * g 14 +
      f 17 * g 13 + f 25 * g 5 + f 26 * g 4 + f 27 * g 3 +
      f 28 * g 2 + f 29 * g 1 = 0 := by
  have e := h 6 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r30 (h : Rows u f g w) :
    f 3 * g 28 + f 4 * g 27 + f 5 * g 26 + f 6 * g 25 +
      f 15 * g 16 + f 16 * g 15 + f 17 * g 14 + f 26 * g 5 +
      f 27 * g 4 + f 28 * g 3 + f 29 * g 2 = 0 := by
  have e := h 7 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r34 (h : Rows u f g w) :
    f 4 * g 28 + f 5 * g 27 + f 6 * g 26 + f 16 * g 16 +
      f 17 * g 15 + f 27 * g 5 + f 28 * g 4 + f 29 * g 3 = 0 := by
  have e := h 8 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r38 (h : Rows u f g w) :
    f 5 * g 28 + f 6 * g 27 + f 17 * g 16 + f 28 * g 5 +
      f 29 * g 4 = 0 := by
  have e := h 9 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r42 (h : Rows u f g w) :
    f 6 * g 28 + f 29 * g 5 = 0 := by
  have e := h 10 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

end
end StructureCompetition.Physical45.Radial
