module

public import StructureCompetition.Physical45.PackedSystem

/-! The target equations in layer 3 written without sums. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

variable {u : Eleven} {f g : ℕ → ℝ} {w : Cubic}

set_option maxHeartbeats 800000 in
lemma Rows.r3 (h : Rows u f g w) :
    f 0 * g 36 + f 12 * g 24 + f 24 * g 12 + f 36 * g 0 +
      (u 9 * (u 7) + u 10 * (u 6)) = w 0 := by
  have e := h 0 3 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r7 (h : Rows u f g w) :
    f 0 * g 37 + f 1 * g 36 + f 12 * g 25 + f 13 * g 24 +
      f 24 * g 13 + f 25 * g 12 + f 36 * g 1 + f 37 * g 0 +
      (u 9 * (u 6 + u 3 * u 1 + u 0 * u 4 - 2 * u 0 * u 3)) = w 1 := by
  have e := h 1 3 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r11 (h : Rows u f g w) :
    f 0 * g 38 + f 1 * g 37 + f 2 * g 36 + f 12 * g 26 +
      f 13 * g 25 + f 14 * g 24 + f 24 * g 14 + f 25 * g 13 +
      f 26 * g 12 + f 36 * g 2 + f 37 * g 1 + f 38 * g 0 = w 2 := by
  have e := h 2 3 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r15 (h : Rows u f g w) :
    f 0 * g 39 + f 1 * g 38 + f 2 * g 37 + f 3 * g 36 +
      f 12 * g 27 + f 13 * g 26 + f 14 * g 25 + f 15 * g 24 +
      f 24 * g 15 + f 25 * g 14 + f 26 * g 13 + f 27 * g 12 +
      f 36 * g 3 + f 37 * g 2 + f 38 * g 1 + f 39 * g 0 = w 3 := by
  have e := h 3 3 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r19 (h : Rows u f g w) :
    f 0 * g 40 + f 1 * g 39 + f 2 * g 38 + f 3 * g 37 +
      f 4 * g 36 + f 12 * g 28 + f 13 * g 27 + f 14 * g 26 +
      f 15 * g 25 + f 16 * g 24 + f 24 * g 16 + f 25 * g 15 +
      f 26 * g 14 + f 27 * g 13 + f 28 * g 12 + f 36 * g 4 +
      f 37 * g 3 + f 38 * g 2 + f 39 * g 1 + f 40 * g 0 = w 4 := by
  have e := h 4 3 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r23 (h : Rows u f g w) :
    f 1 * g 40 + f 2 * g 39 + f 3 * g 38 + f 4 * g 37 +
      f 5 * g 36 + f 13 * g 28 + f 14 * g 27 + f 15 * g 26 +
      f 16 * g 25 + f 17 * g 24 + f 25 * g 16 + f 26 * g 15 +
      f 27 * g 14 + f 28 * g 13 + f 29 * g 12 + f 36 * g 5 +
      f 37 * g 4 + f 38 * g 3 + f 39 * g 2 + f 40 * g 1 +
      f 41 * g 0 = w 5 := by
  have e := h 5 3 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r27 (h : Rows u f g w) :
    f 2 * g 40 + f 3 * g 39 + f 4 * g 38 + f 5 * g 37 +
      f 6 * g 36 + f 14 * g 28 + f 15 * g 27 + f 16 * g 26 +
      f 17 * g 25 + f 26 * g 16 + f 27 * g 15 + f 28 * g 14 +
      f 29 * g 13 + f 37 * g 5 + f 38 * g 4 + f 39 * g 3 +
      f 40 * g 2 + f 41 * g 1 = w 6 := by
  have e := h 6 3 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r31 (h : Rows u f g w) :
    f 3 * g 40 + f 4 * g 39 + f 5 * g 38 + f 6 * g 37 +
      f 15 * g 28 + f 16 * g 27 + f 17 * g 26 + f 27 * g 16 +
      f 28 * g 15 + f 29 * g 14 + f 38 * g 5 + f 39 * g 4 +
      f 40 * g 3 + f 41 * g 2 = w 7 := by
  have e := h 7 3 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r35 (h : Rows u f g w) :
    f 4 * g 40 + f 5 * g 39 + f 6 * g 38 + f 16 * g 28 +
      f 17 * g 27 + f 28 * g 16 + f 29 * g 15 + f 39 * g 5 +
      f 40 * g 4 + f 41 * g 3 = w 8 := by
  have e := h 8 3 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

set_option maxHeartbeats 800000 in
lemma Rows.r39 (h : Rows u f g w) :
    f 5 * g 40 + f 6 * g 39 + f 17 * g 28 + f 29 * g 16 +
      f 40 * g 5 + f 41 * g 4 = w 9 := by
  have e := h 9 3 (by decide) (by decide) (by decide) (by decide)
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT] at e
  exact e

end
end StructureCompetition.Physical45.Radial
