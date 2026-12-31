import SymSixLabels

namespace SymCost
open Finset

theorem use_zero : Possible 0 0 0 := by
  have hl : Closed ∅ := ⟨by simp,by simp⟩
  exact from_labels (J:=∅) hl rfl (empty_subset _) rfl (by simp)

def rows_two : Finset (Point 6) :=
   {{0},{1},{2},{0,1,2,4,5},{0,1,2,3,5},{0,1,2,3,4}}

theorem use_two : Possible 2 6 6 := by
  have hs : rows_two ⊆ flanks := by
    simp only [rows_two,insert_subset_iff,singleton_subset_iff,flanks,mem_union,cloud_iff]
    decide
  exact from_labels closed_flanks flank_size hs (by decide) (by decide)

def rows_three : Finset (Point 6) :=
   {{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,5},{1,2,4},{1,2,5}}

theorem use_three : Possible 3 10 7 := by
  have hs : rows_three ⊆ (cloud 6 3) := by
    simp only [rows_three,insert_subset_iff,singleton_subset_iff,cloud_iff]
    decide
  exact from_labels closed_centre (by rw [cloud_size];decide) hs (by decide) (by decide)

def rows_four : Finset (Point 6) :=
   {{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{1,2,3},{1,2,4},{1,2,5}}

theorem use_four : Possible 4 10 10 := by
  have hs : rows_four ⊆ (cloud 6 3) := by
    simp only [rows_four,insert_subset_iff,singleton_subset_iff,cloud_iff]
    decide
  exact from_labels closed_centre (by rw [cloud_size];decide) hs (by decide) (by decide)

def rows_five : Finset (Point 6) :=
   {{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{1,2,3},{1,2,4},{1},{2},{0,1,2,4,5},{0,1,2,3,5}}

theorem use_five : Possible 5 16 13 := by
  have hs : rows_five ⊆ oddLevels := by
    simp only [rows_five,insert_subset_iff,singleton_subset_iff,oddLevels,flanks,mem_union,cloud_iff]
    decide
  exact from_labels closed_odd odd_size hs (by decide) (by decide)

end SymCost
