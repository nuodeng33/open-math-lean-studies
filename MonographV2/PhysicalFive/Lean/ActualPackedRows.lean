import StructureCompetition.Physical45.EquationsPure
import StructureCompetition.Physical45.EquationsFirst
import StructureCompetition.Physical45.EquationsSecond
import StructureCompetition.Physical45.EquationsThird
open Set Filter Topology
noncomputable section
namespace StructureCompetition.Physical45.Radial
open Marks45
set_option maxHeartbeats 2000000
lemma actual_row_8 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (2+12*0) = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 +
      (u 10) := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_12 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (3+12*0) = f 0 * g 3 + f 1 * g 2 + f 2 * g 1 + f 3 * g 0 +
      (u 9) := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_16 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (4+12*0) = f 0 * g 4 + f 1 * g 3 + f 2 * g 2 + f 3 * g 1 +
      f 4 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_20 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (5+12*0) = f 0 * g 5 + f 1 * g 4 + f 2 * g 3 + f 3 * g 2 +
      f 4 * g 1 + f 5 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_24 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (6+12*0) = f 1 * g 5 + f 2 * g 4 + f 3 * g 3 + f 4 * g 2 +
      f 5 * g 1 + f 6 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_28 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (7+12*0) = f 2 * g 5 + f 3 * g 4 + f 4 * g 3 + f 5 * g 2 +
      f 6 * g 1 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_32 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (8+12*0) = f 3 * g 5 + f 4 * g 4 + f 5 * g 3 + f 6 * g 2 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_36 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (9+12*0) = f 4 * g 5 + f 5 * g 4 + f 6 * g 3 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_40 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (10+12*0) = f 5 * g 5 + f 6 * g 4 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_5 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (1+12*1) = f 0 * g 13 + f 1 * g 12 + f 12 * g 1 + f 13 * g 0 +
      (u 9 * (u 2) + u 10 * (u 0)) := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_9 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (2+12*1) = f 0 * g 14 + f 1 * g 13 + f 2 * g 12 + f 12 * g 2 +
      f 13 * g 1 + f 14 * g 0 +
      (u 9 * (u 1)) := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_13 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (3+12*1) = f 0 * g 15 + f 1 * g 14 + f 2 * g 13 + f 3 * g 12 +
      f 12 * g 3 + f 13 * g 2 + f 14 * g 1 + f 15 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_17 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (4+12*1) = f 0 * g 16 + f 1 * g 15 + f 2 * g 14 + f 3 * g 13 +
      f 4 * g 12 + f 12 * g 4 + f 13 * g 3 + f 14 * g 2 +
      f 15 * g 1 + f 16 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_21 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (5+12*1) = f 1 * g 16 + f 2 * g 15 + f 3 * g 14 + f 4 * g 13 +
      f 5 * g 12 + f 12 * g 5 + f 13 * g 4 + f 14 * g 3 +
      f 15 * g 2 + f 16 * g 1 + f 17 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_25 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (6+12*1) = f 2 * g 16 + f 3 * g 15 + f 4 * g 14 + f 5 * g 13 +
      f 6 * g 12 + f 13 * g 5 + f 14 * g 4 + f 15 * g 3 +
      f 16 * g 2 + f 17 * g 1 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_29 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (7+12*1) = f 3 * g 16 + f 4 * g 15 + f 5 * g 14 + f 6 * g 13 +
      f 14 * g 5 + f 15 * g 4 + f 16 * g 3 + f 17 * g 2 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_33 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (8+12*1) = f 4 * g 16 + f 5 * g 15 + f 6 * g 14 + f 15 * g 5 +
      f 16 * g 4 + f 17 * g 3 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_37 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (9+12*1) = f 5 * g 16 + f 6 * g 15 + f 16 * g 5 + f 17 * g 4 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_41 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (10+12*1) = f 6 * g 16 + f 17 * g 5 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_6 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (1+12*2) = f 0 * g 25 + f 1 * g 24 + f 12 * g 13 + f 13 * g 12 +
      f 24 * g 1 + f 25 * g 0 +
      (u 9 * (u 5) + u 10 * (u 3)) := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_10 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (2+12*2) = f 0 * g 26 + f 1 * g 25 + f 2 * g 24 + f 12 * g 14 +
      f 13 * g 13 + f 14 * g 12 + f 24 * g 2 + f 25 * g 1 +
      f 26 * g 0 +
      (u 9 * (u 4)) := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_14 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (3+12*2) = f 0 * g 27 + f 1 * g 26 + f 2 * g 25 + f 3 * g 24 +
      f 12 * g 15 + f 13 * g 14 + f 14 * g 13 + f 15 * g 12 +
      f 24 * g 3 + f 25 * g 2 + f 26 * g 1 + f 27 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_18 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (4+12*2) = f 0 * g 28 + f 1 * g 27 + f 2 * g 26 + f 3 * g 25 +
      f 4 * g 24 + f 12 * g 16 + f 13 * g 15 + f 14 * g 14 +
      f 15 * g 13 + f 16 * g 12 + f 24 * g 4 + f 25 * g 3 +
      f 26 * g 2 + f 27 * g 1 + f 28 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_22 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (5+12*2) = f 1 * g 28 + f 2 * g 27 + f 3 * g 26 + f 4 * g 25 +
      f 5 * g 24 + f 13 * g 16 + f 14 * g 15 + f 15 * g 14 +
      f 16 * g 13 + f 17 * g 12 + f 24 * g 5 + f 25 * g 4 +
      f 26 * g 3 + f 27 * g 2 + f 28 * g 1 + f 29 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_26 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (6+12*2) = f 2 * g 28 + f 3 * g 27 + f 4 * g 26 + f 5 * g 25 +
      f 6 * g 24 + f 14 * g 16 + f 15 * g 15 + f 16 * g 14 +
      f 17 * g 13 + f 25 * g 5 + f 26 * g 4 + f 27 * g 3 +
      f 28 * g 2 + f 29 * g 1 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_30 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (7+12*2) = f 3 * g 28 + f 4 * g 27 + f 5 * g 26 + f 6 * g 25 +
      f 15 * g 16 + f 16 * g 15 + f 17 * g 14 + f 26 * g 5 +
      f 27 * g 4 + f 28 * g 3 + f 29 * g 2 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_34 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (8+12*2) = f 4 * g 28 + f 5 * g 27 + f 6 * g 26 + f 16 * g 16 +
      f 17 * g 15 + f 27 * g 5 + f 28 * g 4 + f 29 * g 3 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_38 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (9+12*2) = f 5 * g 28 + f 6 * g 27 + f 17 * g 16 + f 28 * g 5 +
      f 29 * g 4 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_42 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (10+12*2) = f 6 * g 28 + f 29 * g 5 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_3 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (0+12*3) = f 0 * g 36 + f 12 * g 24 + f 24 * g 12 + f 36 * g 0 +
      (u 9 * (u 7) + u 10 * (u 6)) := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_7 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (1+12*3) = f 0 * g 37 + f 1 * g 36 + f 12 * g 25 + f 13 * g 24 +
      f 24 * g 13 + f 25 * g 12 + f 36 * g 1 + f 37 * g 0 +
      (u 9 * (u 6 + u 3 * u 1 + u 0 * u 4 - 2 * u 0 * u 3)) := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_11 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (2+12*3) = f 0 * g 38 + f 1 * g 37 + f 2 * g 36 + f 12 * g 26 +
      f 13 * g 25 + f 14 * g 24 + f 24 * g 14 + f 25 * g 13 +
      f 26 * g 12 + f 36 * g 2 + f 37 * g 1 + f 38 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_15 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (3+12*3) = f 0 * g 39 + f 1 * g 38 + f 2 * g 37 + f 3 * g 36 +
      f 12 * g 27 + f 13 * g 26 + f 14 * g 25 + f 15 * g 24 +
      f 24 * g 15 + f 25 * g 14 + f 26 * g 13 + f 27 * g 12 +
      f 36 * g 3 + f 37 * g 2 + f 38 * g 1 + f 39 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_19 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (4+12*3) = f 0 * g 40 + f 1 * g 39 + f 2 * g 38 + f 3 * g 37 +
      f 4 * g 36 + f 12 * g 28 + f 13 * g 27 + f 14 * g 26 +
      f 15 * g 25 + f 16 * g 24 + f 24 * g 16 + f 25 * g 15 +
      f 26 * g 14 + f 27 * g 13 + f 28 * g 12 + f 36 * g 4 +
      f 37 * g 3 + f 38 * g 2 + f 39 * g 1 + f 40 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_23 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (5+12*3) = f 1 * g 40 + f 2 * g 39 + f 3 * g 38 + f 4 * g 37 +
      f 5 * g 36 + f 13 * g 28 + f 14 * g 27 + f 15 * g 26 +
      f 16 * g 25 + f 17 * g 24 + f 25 * g 16 + f 26 * g 15 +
      f 27 * g 14 + f 28 * g 13 + f 29 * g 12 + f 36 * g 5 +
      f 37 * g 4 + f 38 * g 3 + f 39 * g 2 + f 40 * g 1 +
      f 41 * g 0 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_27 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (6+12*3) = f 2 * g 40 + f 3 * g 39 + f 4 * g 38 + f 5 * g 37 +
      f 6 * g 36 + f 14 * g 28 + f 15 * g 27 + f 16 * g 26 +
      f 17 * g 25 + f 26 * g 16 + f 27 * g 15 + f 28 * g 14 +
      f 29 * g 13 + f 37 * g 5 + f 38 * g 4 + f 39 * g 3 +
      f 40 * g 2 + f 41 * g 1 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_31 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (7+12*3) = f 3 * g 40 + f 4 * g 39 + f 5 * g 38 + f 6 * g 37 +
      f 15 * g 28 + f 16 * g 27 + f 17 * g 26 + f 27 * g 16 +
      f 28 * g 15 + f 29 * g 14 + f 38 * g 5 + f 39 * g 4 +
      f 40 * g 3 + f 41 * g 2 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_35 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (8+12*3) = f 4 * g 40 + f 5 * g 39 + f 6 * g 38 + f 16 * g 28 +
      f 17 * g 27 + f 28 * g 16 + f 29 * g 15 + f 39 * g 5 +
      f 40 * g 4 + f 41 * g 3 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
lemma actual_row_39 (u : Eleven) (f g : ℕ → ℝ) :
    target u f g (9+12*3) = f 5 * g 40 + f 6 * g 39 + f 17 * g 28 + f 29 * g 16 +
      f 40 * g 5 + f 41 * g 4 := by
  norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT]
end StructureCompetition.Physical45.Radial
