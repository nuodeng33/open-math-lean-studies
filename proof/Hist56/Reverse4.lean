module
public import Hist56.BasisData
public import Hist56.Words4
public import Hist56.Words5

@[expose] public section

-- ReverseComplete49.lean
section
namespace MF25.ChapterSix.HistoryJets.Tilt49
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem free_columns_eq (v : Params) : freeOutput strictWord v = output v ∧ freeRows strictWord v 2 = (quad v) ∧ freeRows strictWord v 4 = (quart v) ∧ freeRows strictWord v 6 = (p6 v) ∧ freeRows strictWord v 8 = (p8 v) ∧ freeRows strictWord v 14 = (p14 v) ∧ freeRows strictWord v 28 = (p28 v) ∧ freeRows strictWord v 22 = (p22 v) ∧ freeRows strictWord v 56 = (p56 v) := by
  have b0_0 : freeRows [] v 0 = (1 : Pol) := rfl
  have b0_1 : freeRows [] v 1 = (X : Pol) := rfl
  have s1_0 : combination (gatePivots []) (freeRows [] v) 1 (v 1 0) = (C (v 1 0 0) * (1 : Pol)) := by
    unfold combination
    rw [sum_list [0] (by decide +kernel) (by decide +kernel) (fun i => C (v 1 0 i) * freeRows [] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0_0]
  have s1_1 : combination (gatePivots []) (freeRows [] v) 1 (v 1 1) = (C (v 1 1 0) * (1 : Pol)) := by
    unfold combination
    rw [sum_list [0] (by decide +kernel) (by decide +kernel) (fun i => C (v 1 1 i) * freeRows [] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0_0]
  have b1_2 : freeRows [(1,1,2)] v 2 = (quad v) := by
    rw [new_row]
    change (freeRows [] v 1 + combination (gatePivots []) (freeRows [] v) 1 (v 1 0)) * (freeRows [] v 1 + combination (gatePivots []) (freeRows [] v) 1 (v 1 1)) = (quad v)
    rw [s1_0, s1_1, b0_1]
    unfold quad
    ring
  have b1_0 : freeRows [(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=1) (b:=1) (z:=2) [] v (i:=0) (by decide)).trans b0_0
  have b1_1 : freeRows [(1,1,2)] v 1 = (X : Pol) := (old_row (a:=1) (b:=1) (z:=2) [] v (i:=1) (by decide)).trans b0_1
  have s2_0 : combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 0) = (C (v 2 0 0) * (1 : Pol) + C (v 2 0 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 2 0 i) * freeRows [(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b1_0, b1_1]
  have s2_1 : combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 1) = (C (v 2 1 0) * (1 : Pol) + C (v 2 1 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 2 1 i) * freeRows [(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b1_0, b1_1]
  have b2_4 : freeRows [(2,2,4),(1,1,2)] v 4 = (quart v) := by
    rw [new_row]
    change (freeRows [(1,1,2)] v 2 + combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 0)) * (freeRows [(1,1,2)] v 2 + combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 1)) = (quart v)
    rw [s2_0, s2_1, b1_2]
    unfold quart affine
    ring
  have b2_0 : freeRows [(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=0) (by decide)).trans b1_0
  have b2_1 : freeRows [(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=1) (by decide)).trans b1_1
  have b2_2 : freeRows [(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=2) (by decide)).trans b1_2
  have s3_0 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0) = (C (v 3 0 0) * (1 : Pol) + C (v 3 0 1) * (X : Pol) + C (v 3 0 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 0 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1, b2_2]
    abel
  have s3_1 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 2 (v 3 1) = (C (v 3 1 0) * (1 : Pol) + C (v 3 1 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 1 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1]
  have b3_6 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := by
    rw [new_row]
    change (freeRows [(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0)) * (freeRows [(2,2,4),(1,1,2)] v 2 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 2 (v 3 1)) = (p6 v)
    rw [s3_0, s3_1, b2_4, b2_2]
    unfold p6
    rfl
  have b3_0 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b2_0
  have b3_1 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b2_1
  have b3_2 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b2_2
  have b3_4 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b2_4
  have s4_0 : combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 6 (v 4 0) = (C (v 4 0 0) * (1 : Pol) + C (v 4 0 1) * (X : Pol) + C (v 4 0 2) * (quad v) + C (v 4 0 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 0 i) * freeRows [(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2, b3_4]
    abel
  have s4_1 : combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 2 (v 4 1) = (C (v 4 1 0) * (1 : Pol) + C (v 4 1 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 1 i) * freeRows [(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1]
  have b4_8 : freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 = (p8 v) := by
    rw [new_row]
    change (freeRows [(4,2,6),(2,2,4),(1,1,2)] v 6 + combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 6 (v 4 0)) * (freeRows [(4,2,6),(2,2,4),(1,1,2)] v 2 + combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 2 (v 4 1)) = (p8 v)
    rw [s4_0, s4_1, b3_6, b3_2]
    unfold p8
    rfl
  have b4_0 : freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=6) (b:=2) (z:=8) [(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b3_0
  have b4_1 : freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=6) (b:=2) (z:=8) [(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b3_1
  have b4_2 : freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=6) (b:=2) (z:=8) [(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b3_2
  have b4_4 : freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=6) (b:=2) (z:=8) [(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b3_4
  have b4_6 : freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=6) (b:=2) (z:=8) [(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b3_6
  have s5_0 : combination (gatePivots [(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 8 (v 5 0) = (C (v 5 0 0) * (1 : Pol) + C (v 5 0 1) * (X : Pol) + C (v 5 0 2) * (quad v) + C (v 5 0 4) * (quart v) + C (v 5 0 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 0 i) * freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_6]
    abel
  have s5_1 : combination (gatePivots [(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 6 (v 5 1) = (C (v 5 1 0) * (1 : Pol) + C (v 5 1 1) * (X : Pol) + C (v 5 1 2) * (quad v) + C (v 5 1 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 1 i) * freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4]
    abel
  have b5_14 : freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 14 = (p14 v) := by
    rw [new_row]
    change (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 + combination (gatePivots [(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 8 (v 5 0)) * (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 6 + combination (gatePivots [(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 6 (v 5 1)) = (p14 v)
    rw [s5_0, s5_1, b4_8, b4_6]
    unfold p14
    rfl
  have b5_0 : freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=8) (b:=6) (z:=14) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b4_0
  have b5_1 : freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=8) (b:=6) (z:=14) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b4_1
  have b5_2 : freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=8) (b:=6) (z:=14) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b4_2
  have b5_4 : freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=8) (b:=6) (z:=14) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b4_4
  have b5_6 : freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=8) (b:=6) (z:=14) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b4_6
  have b5_8 : freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=8) (b:=6) (z:=14) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b4_8
  have s6_0 : combination (gatePivots [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 6 0) = (C (v 6 0 0) * (1 : Pol) + C (v 6 0 1) * (X : Pol) + C (v 6 0 2) * (quad v) + C (v 6 0 4) * (quart v) + C (v 6 0 6) * (p6 v) + C (v 6 0 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 0 i) * freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_6, b5_8]
    abel
  have s6_1 : combination (gatePivots [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 6 1) = (C (v 6 1 0) * (1 : Pol) + C (v 6 1 1) * (X : Pol) + C (v 6 1 2) * (quad v) + C (v 6 1 4) * (quart v) + C (v 6 1 6) * (p6 v) + C (v 6 1 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 1 i) * freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_6, b5_8]
    abel
  have b6_28 : freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 28 = (p28 v) := by
    rw [new_row]
    change (freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 14 + combination (gatePivots [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 6 0)) * (freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 14 + combination (gatePivots [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 6 1)) = (p28 v)
    rw [s6_0, s6_1, b5_14]
    unfold p28
    rfl
  have b6_0 : freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=14) (b:=14) (z:=28) [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b5_0
  have b6_1 : freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=14) (b:=14) (z:=28) [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b5_1
  have b6_2 : freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=14) (b:=14) (z:=28) [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b5_2
  have b6_4 : freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=14) (b:=14) (z:=28) [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b5_4
  have b6_6 : freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=14) (b:=14) (z:=28) [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b5_6
  have b6_8 : freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=14) (b:=14) (z:=28) [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b5_8
  have b6_14 : freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 14 = (p14 v) := (old_row (a:=14) (b:=14) (z:=28) [(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=14) (by decide)).trans b5_14
  have s7_0 : combination (gatePivots [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 7 0) = (C (v 7 0 0) * (1 : Pol) + C (v 7 0 1) * (X : Pol) + C (v 7 0 2) * (quad v) + C (v 7 0 4) * (quart v) + C (v 7 0 6) * (p6 v) + C (v 7 0 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 0 i) * freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_6, b6_8]
    abel
  have s7_1 : combination (gatePivots [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 7 1) = (C (v 7 1 0) * (1 : Pol) + C (v 7 1 1) * (X : Pol) + C (v 7 1 2) * (quad v) + C (v 7 1 4) * (quart v) + C (v 7 1 6) * (p6 v) + C (v 7 1 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 1 i) * freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_6, b6_8]
    abel
  have b7_22 : freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 22 = (p22 v) := by
    rw [new_row]
    change (freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 14 + combination (gatePivots [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 7 0)) * (freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 14 + combination (gatePivots [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 7 1)) - (freeRows [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 28) = (p22 v)
    rw [s7_0, s7_1, b6_14, b6_28]
    unfold p22
    rfl
  have b7_0 : freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=14) (b:=14) (z:=22) [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b6_0
  have b7_1 : freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=14) (b:=14) (z:=22) [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b6_1
  have b7_2 : freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=14) (b:=14) (z:=22) [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b6_2
  have b7_4 : freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=14) (b:=14) (z:=22) [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b6_4
  have b7_6 : freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=14) (b:=14) (z:=22) [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b6_6
  have b7_8 : freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=14) (b:=14) (z:=22) [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b6_8
  have b7_14 : freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 14 = (p14 v) := (old_row (a:=14) (b:=14) (z:=22) [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=14) (by decide)).trans b6_14
  have b7_28 : freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 28 = (p28 v) := (old_row (a:=14) (b:=14) (z:=22) [(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=28) (by decide)).trans b6_28
  have s8_0 : combination (gatePivots [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 28 (v 8 0) = (C (v 8 0 0) * (1 : Pol) + C (v 8 0 1) * (X : Pol) + C (v 8 0 2) * (quad v) + C (v 8 0 4) * (quart v) + C (v 8 0 6) * (p6 v) + C (v 8 0 8) * (p8 v) + C (v 8 0 14) * (p14 v) + C (v 8 0 22) * (p22 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8,14,22] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 0 i) * freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_6, b7_8, b7_14, b7_22]
    abel
  have s8_1 : combination (gatePivots [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 28 (v 8 1) = (C (v 8 1 0) * (1 : Pol) + C (v 8 1 1) * (X : Pol) + C (v 8 1 2) * (quad v) + C (v 8 1 4) * (quart v) + C (v 8 1 6) * (p6 v) + C (v 8 1 8) * (p8 v) + C (v 8 1 14) * (p14 v) + C (v 8 1 22) * (p22 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8,14,22] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 1 i) * freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_6, b7_8, b7_14, b7_22]
    abel
  have b8_56 : freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 56 = (p56 v) := by
    rw [new_row]
    change (freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 28 + combination (gatePivots [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 28 (v 8 0)) * (freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 28 + combination (gatePivots [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 28 (v 8 1)) = (p56 v)
    rw [s8_0, s8_1, b7_28]
    unfold p56
    rfl
  have b8_0 : freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b7_0
  have b8_1 : freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b7_1
  have b8_2 : freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b7_2
  have b8_4 : freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b7_4
  have b8_6 : freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b7_6
  have b8_8 : freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b7_8
  have b8_14 : freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 14 = (p14 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=14) (by decide)).trans b7_14
  have b8_22 : freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 22 = (p22 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=22) (by decide)).trans b7_22
  have b8_28 : freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 28 = (p28 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=28) (by decide)).trans b7_28
  have out : freeOutput strictWord v = (C (v 9 0 0) * (1 : Pol) + C (v 9 0 1) * (X : Pol) + C (v 9 0 2) * (quad v) + C (v 9 0 4) * (quart v) + C (v 9 0 6) * (p6 v) + C (v 9 0 8) * (p8 v) + C (v 9 0 14) * (p14 v) + C (v 9 0 22) * (p22 v) + C (v 9 0 28) * (p28 v) + C (v 9 0 56) * (p56 v)) := by
    change ∑ i ∈ gatePivots [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)], (fun i => C (v 9 0 i) * freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i) i = _
    rw [sum_list [0,1,2,4,6,8,14,22,28,56] (by decide +kernel) (by decide +kernel) (fun i => C (v 9 0 i) * freeRows [(28,28,56),(14,14,22),(14,14,28),(8,6,14),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b8_0, b8_1, b8_2, b8_4, b8_6, b8_8, b8_14, b8_22, b8_28, b8_56]
    abel
  exact ⟨out.trans (by unfold output; rfl), b8_2, b8_4, b8_6, b8_8, b8_14, b8_28, b8_22, b8_56⟩
theorem any_realization_exact {V : Reg} (h : GateHistory strictWord V) {p : Pol} (hp : p ∈ V) :
    ∃ v : Params, output v = p ∧ (quad v).natDegree=2 ∧ (quart v).natDegree=4 ∧ (p6 v).natDegree=6 ∧ (p8 v).natDegree=8 ∧ (p14 v).natDegree=14 ∧ (p28 v).natDegree=28 ∧ (p22 v).natDegree=22 ∧ (p56 v).natDegree=56 := by
  obtain ⟨v,hr,he⟩ := word_lifts_to_free h (by decide +kernel) hp
  obtain ⟨ho, hx2, hx4, hx6, hx8, hx14, hx28, hx22, hx56⟩ := free_columns_eq v
  refine ⟨v,ho.symm.trans he, (hx2 ▸ (hr 2 (by decide +kernel)).2.2), (hx4 ▸ (hr 4 (by decide +kernel)).2.2), (hx6 ▸ (hr 6 (by decide +kernel)).2.2), (hx8 ▸ (hr 8 (by decide +kernel)).2.2), (hx14 ▸ (hr 14 (by decide +kernel)).2.2), (hx28 ▸ (hr 28 (by decide +kernel)).2.2), (hx22 ▸ (hr 22 (by decide +kernel)).2.2), (hx56 ▸ (hr 56 (by decide +kernel)).2.2)⟩
#print axioms any_realization_exact
end
end MF25.ChapterSix.HistoryJets.Tilt49
end

-- ReverseComplete52.lean
section
namespace MF25.ChapterSix.HistoryJets.Tilt52
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem free_columns_eq (v : Params) : freeOutput strictWord v = output v ∧ freeRows strictWord v 2 = (quad v) ∧ freeRows strictWord v 4 = (quart v) ∧ freeRows strictWord v 6 = (p6 v) ∧ freeRows strictWord v 10 = (p10 v) ∧ freeRows strictWord v 20 = (p20 v) ∧ freeRows strictWord v 16 = (p16 v) ∧ freeRows strictWord v 40 = (p40 v) ∧ freeRows strictWord v 56 = (p56 v) := by
  have b0_0 : freeRows [] v 0 = (1 : Pol) := rfl
  have b0_1 : freeRows [] v 1 = (X : Pol) := rfl
  have s1_0 : combination (gatePivots []) (freeRows [] v) 1 (v 1 0) = (C (v 1 0 0) * (1 : Pol)) := by
    unfold combination
    rw [sum_list [0] (by decide +kernel) (by decide +kernel) (fun i => C (v 1 0 i) * freeRows [] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0_0]
  have s1_1 : combination (gatePivots []) (freeRows [] v) 1 (v 1 1) = (C (v 1 1 0) * (1 : Pol)) := by
    unfold combination
    rw [sum_list [0] (by decide +kernel) (by decide +kernel) (fun i => C (v 1 1 i) * freeRows [] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0_0]
  have b1_2 : freeRows [(1,1,2)] v 2 = (quad v) := by
    rw [new_row]
    change (freeRows [] v 1 + combination (gatePivots []) (freeRows [] v) 1 (v 1 0)) * (freeRows [] v 1 + combination (gatePivots []) (freeRows [] v) 1 (v 1 1)) = (quad v)
    rw [s1_0, s1_1, b0_1]
    unfold quad
    ring
  have b1_0 : freeRows [(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=1) (b:=1) (z:=2) [] v (i:=0) (by decide)).trans b0_0
  have b1_1 : freeRows [(1,1,2)] v 1 = (X : Pol) := (old_row (a:=1) (b:=1) (z:=2) [] v (i:=1) (by decide)).trans b0_1
  have s2_0 : combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 0) = (C (v 2 0 0) * (1 : Pol) + C (v 2 0 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 2 0 i) * freeRows [(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b1_0, b1_1]
  have s2_1 : combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 1) = (C (v 2 1 0) * (1 : Pol) + C (v 2 1 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 2 1 i) * freeRows [(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b1_0, b1_1]
  have b2_4 : freeRows [(2,2,4),(1,1,2)] v 4 = (quart v) := by
    rw [new_row]
    change (freeRows [(1,1,2)] v 2 + combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 0)) * (freeRows [(1,1,2)] v 2 + combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 1)) = (quart v)
    rw [s2_0, s2_1, b1_2]
    unfold quart affine
    ring
  have b2_0 : freeRows [(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=0) (by decide)).trans b1_0
  have b2_1 : freeRows [(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=1) (by decide)).trans b1_1
  have b2_2 : freeRows [(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=2) (by decide)).trans b1_2
  have s3_0 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0) = (C (v 3 0 0) * (1 : Pol) + C (v 3 0 1) * (X : Pol) + C (v 3 0 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 0 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1, b2_2]
    abel
  have s3_1 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 2 (v 3 1) = (C (v 3 1 0) * (1 : Pol) + C (v 3 1 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 1 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1]
  have b3_6 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := by
    rw [new_row]
    change (freeRows [(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0)) * (freeRows [(2,2,4),(1,1,2)] v 2 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 2 (v 3 1)) = (p6 v)
    rw [s3_0, s3_1, b2_4, b2_2]
    unfold p6
    rfl
  have b3_0 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b2_0
  have b3_1 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b2_1
  have b3_2 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b2_2
  have b3_4 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b2_4
  have s4_0 : combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 6 (v 4 0) = (C (v 4 0 0) * (1 : Pol) + C (v 4 0 1) * (X : Pol) + C (v 4 0 2) * (quad v) + C (v 4 0 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 0 i) * freeRows [(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2, b3_4]
    abel
  have s4_1 : combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 4 (v 4 1) = (C (v 4 1 0) * (1 : Pol) + C (v 4 1 1) * (X : Pol) + C (v 4 1 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 1 i) * freeRows [(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2]
    abel
  have b4_10 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := by
    rw [new_row]
    change (freeRows [(4,2,6),(2,2,4),(1,1,2)] v 6 + combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 6 (v 4 0)) * (freeRows [(4,2,6),(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 4 (v 4 1)) = (p10 v)
    rw [s4_0, s4_1, b3_6, b3_4]
    unfold p10
    rfl
  have b4_0 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b3_0
  have b4_1 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b3_1
  have b4_2 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b3_2
  have b4_4 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b3_4
  have b4_6 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b3_6
  have s5_0 : combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 5 0) = (C (v 5 0 0) * (1 : Pol) + C (v 5 0 1) * (X : Pol) + C (v 5 0 2) * (quad v) + C (v 5 0 4) * (quart v) + C (v 5 0 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 0 i) * freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_6]
    abel
  have s5_1 : combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 5 1) = (C (v 5 1 0) * (1 : Pol) + C (v 5 1 1) * (X : Pol) + C (v 5 1 2) * (quad v) + C (v 5 1 4) * (quart v) + C (v 5 1 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 1 i) * freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_6]
    abel
  have b5_20 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 = (p20 v) := by
    rw [new_row]
    change (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 + combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 5 0)) * (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 + combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 5 1)) = (p20 v)
    rw [s5_0, s5_1, b4_10]
    unfold p20
    rfl
  have b5_0 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b4_0
  have b5_1 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b4_1
  have b5_2 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b4_2
  have b5_4 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b4_4
  have b5_6 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b4_6
  have b5_10 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b4_10
  have s6_0 : combination (gatePivots [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 6 0) = (C (v 6 0 0) * (1 : Pol) + C (v 6 0 1) * (X : Pol) + C (v 6 0 2) * (quad v) + C (v 6 0 4) * (quart v) + C (v 6 0 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 0 i) * freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_6]
    abel
  have s6_1 : combination (gatePivots [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 6 1) = (C (v 6 1 0) * (1 : Pol) + C (v 6 1 1) * (X : Pol) + C (v 6 1 2) * (quad v) + C (v 6 1 4) * (quart v) + C (v 6 1 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 1 i) * freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_6]
    abel
  have b6_16 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 16 = (p16 v) := by
    rw [new_row]
    change (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 + combination (gatePivots [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 6 0)) * (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 + combination (gatePivots [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 6 1)) - (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20) = (p16 v)
    rw [s6_0, s6_1, b5_10, b5_20]
    unfold p16
    rfl
  have b6_0 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b5_0
  have b6_1 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b5_1
  have b6_2 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b5_2
  have b6_4 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b5_4
  have b6_6 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b5_6
  have b6_10 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b5_10
  have b6_20 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b5_20
  have s7_0 : combination (gatePivots [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 20 (v 7 0) = (C (v 7 0 0) * (1 : Pol) + C (v 7 0 1) * (X : Pol) + C (v 7 0 2) * (quad v) + C (v 7 0 4) * (quart v) + C (v 7 0 6) * (p6 v) + C (v 7 0 10) * (p10 v) + C (v 7 0 16) * (p16 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10,16] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 0 i) * freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_6, b6_10, b6_16]
    abel
  have s7_1 : combination (gatePivots [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 20 (v 7 1) = (C (v 7 1 0) * (1 : Pol) + C (v 7 1 1) * (X : Pol) + C (v 7 1 2) * (quad v) + C (v 7 1 4) * (quart v) + C (v 7 1 6) * (p6 v) + C (v 7 1 10) * (p10 v) + C (v 7 1 16) * (p16 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10,16] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 1 i) * freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_6, b6_10, b6_16]
    abel
  have b7_40 : freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 40 = (p40 v) := by
    rw [new_row]
    change (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 + combination (gatePivots [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 20 (v 7 0)) * (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 + combination (gatePivots [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 20 (v 7 1)) = (p40 v)
    rw [s7_0, s7_1, b6_20]
    unfold p40
    rfl
  have b7_0 : freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=20) (b:=20) (z:=40) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b6_0
  have b7_1 : freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=20) (b:=20) (z:=40) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b6_1
  have b7_2 : freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=20) (b:=20) (z:=40) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b6_2
  have b7_4 : freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=20) (b:=20) (z:=40) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b6_4
  have b7_6 : freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=20) (b:=20) (z:=40) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b6_6
  have b7_10 : freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=20) (b:=20) (z:=40) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b6_10
  have b7_16 : freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 16 = (p16 v) := (old_row (a:=20) (b:=20) (z:=40) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=16) (by decide)).trans b6_16
  have b7_20 : freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=20) (b:=20) (z:=40) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b6_20
  have s8_0 : combination (gatePivots [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 40 (v 8 0) = (C (v 8 0 0) * (1 : Pol) + C (v 8 0 1) * (X : Pol) + C (v 8 0 2) * (quad v) + C (v 8 0 4) * (quart v) + C (v 8 0 6) * (p6 v) + C (v 8 0 10) * (p10 v) + C (v 8 0 16) * (p16 v) + C (v 8 0 20) * (p20 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10,16,20] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 0 i) * freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_6, b7_10, b7_16, b7_20]
    abel
  have s8_1 : combination (gatePivots [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 8 1) = (C (v 8 1 0) * (1 : Pol) + C (v 8 1 1) * (X : Pol) + C (v 8 1 2) * (quad v) + C (v 8 1 4) * (quart v) + C (v 8 1 6) * (p6 v) + C (v 8 1 10) * (p10 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 1 i) * freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_6, b7_10]
    abel
  have b8_56 : freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 56 = (p56 v) := by
    rw [new_row]
    change (freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 40 + combination (gatePivots [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 40 (v 8 0)) * (freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 16 + combination (gatePivots [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 8 1)) = (p56 v)
    rw [s8_0, s8_1, b7_40, b7_16]
    unfold p56
    rfl
  have b8_0 : freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=40) (b:=16) (z:=56) [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b7_0
  have b8_1 : freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=40) (b:=16) (z:=56) [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b7_1
  have b8_2 : freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=40) (b:=16) (z:=56) [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b7_2
  have b8_4 : freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=40) (b:=16) (z:=56) [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b7_4
  have b8_6 : freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=40) (b:=16) (z:=56) [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b7_6
  have b8_10 : freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=40) (b:=16) (z:=56) [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b7_10
  have b8_16 : freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 16 = (p16 v) := (old_row (a:=40) (b:=16) (z:=56) [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=16) (by decide)).trans b7_16
  have b8_20 : freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=40) (b:=16) (z:=56) [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b7_20
  have b8_40 : freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 40 = (p40 v) := (old_row (a:=40) (b:=16) (z:=56) [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=40) (by decide)).trans b7_40
  have out : freeOutput strictWord v = (C (v 9 0 0) * (1 : Pol) + C (v 9 0 1) * (X : Pol) + C (v 9 0 2) * (quad v) + C (v 9 0 4) * (quart v) + C (v 9 0 6) * (p6 v) + C (v 9 0 10) * (p10 v) + C (v 9 0 16) * (p16 v) + C (v 9 0 20) * (p20 v) + C (v 9 0 40) * (p40 v) + C (v 9 0 56) * (p56 v)) := by
    change ∑ i ∈ gatePivots [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)], (fun i => C (v 9 0 i) * freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i) i = _
    rw [sum_list [0,1,2,4,6,10,16,20,40,56] (by decide +kernel) (by decide +kernel) (fun i => C (v 9 0 i) * freeRows [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b8_0, b8_1, b8_2, b8_4, b8_6, b8_10, b8_16, b8_20, b8_40, b8_56]
    abel
  exact ⟨out.trans (by unfold output; rfl), b8_2, b8_4, b8_6, b8_10, b8_20, b8_16, b8_40, b8_56⟩
theorem any_realization_exact {V : Reg} (h : GateHistory strictWord V) {p : Pol} (hp : p ∈ V) :
    ∃ v : Params, output v = p ∧ (quad v).natDegree=2 ∧ (quart v).natDegree=4 ∧ (p6 v).natDegree=6 ∧ (p10 v).natDegree=10 ∧ (p20 v).natDegree=20 ∧ (p16 v).natDegree=16 ∧ (p40 v).natDegree=40 ∧ (p56 v).natDegree=56 := by
  obtain ⟨v,hr,he⟩ := word_lifts_to_free h (by decide +kernel) hp
  obtain ⟨ho, hx2, hx4, hx6, hx10, hx20, hx16, hx40, hx56⟩ := free_columns_eq v
  refine ⟨v,ho.symm.trans he, (hx2 ▸ (hr 2 (by decide +kernel)).2.2), (hx4 ▸ (hr 4 (by decide +kernel)).2.2), (hx6 ▸ (hr 6 (by decide +kernel)).2.2), (hx10 ▸ (hr 10 (by decide +kernel)).2.2), (hx20 ▸ (hr 20 (by decide +kernel)).2.2), (hx16 ▸ (hr 16 (by decide +kernel)).2.2), (hx40 ▸ (hr 40 (by decide +kernel)).2.2), (hx56 ▸ (hr 56 (by decide +kernel)).2.2)⟩
#print axioms any_realization_exact
end
end MF25.ChapterSix.HistoryJets.Tilt52
end

-- ReverseComplete53.lean
section
namespace MF25.ChapterSix.HistoryJets.Tilt53
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem free_columns_eq (v : Params) : freeOutput strictWord v = output v ∧ freeRows strictWord v 2 = (quad v) ∧ freeRows strictWord v 4 = (quart v) ∧ freeRows strictWord v 6 = (p6 v) ∧ freeRows strictWord v 10 = (p10 v) ∧ freeRows strictWord v 20 = (p20 v) ∧ freeRows strictWord v 16 = (p16 v) ∧ freeRows strictWord v 36 = (p36 v) ∧ freeRows strictWord v 56 = (p56 v) := by
  have b0_0 : freeRows [] v 0 = (1 : Pol) := rfl
  have b0_1 : freeRows [] v 1 = (X : Pol) := rfl
  have s1_0 : combination (gatePivots []) (freeRows [] v) 1 (v 1 0) = (C (v 1 0 0) * (1 : Pol)) := by
    unfold combination
    rw [sum_list [0] (by decide +kernel) (by decide +kernel) (fun i => C (v 1 0 i) * freeRows [] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0_0]
  have s1_1 : combination (gatePivots []) (freeRows [] v) 1 (v 1 1) = (C (v 1 1 0) * (1 : Pol)) := by
    unfold combination
    rw [sum_list [0] (by decide +kernel) (by decide +kernel) (fun i => C (v 1 1 i) * freeRows [] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0_0]
  have b1_2 : freeRows [(1,1,2)] v 2 = (quad v) := by
    rw [new_row]
    change (freeRows [] v 1 + combination (gatePivots []) (freeRows [] v) 1 (v 1 0)) * (freeRows [] v 1 + combination (gatePivots []) (freeRows [] v) 1 (v 1 1)) = (quad v)
    rw [s1_0, s1_1, b0_1]
    unfold quad
    ring
  have b1_0 : freeRows [(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=1) (b:=1) (z:=2) [] v (i:=0) (by decide)).trans b0_0
  have b1_1 : freeRows [(1,1,2)] v 1 = (X : Pol) := (old_row (a:=1) (b:=1) (z:=2) [] v (i:=1) (by decide)).trans b0_1
  have s2_0 : combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 0) = (C (v 2 0 0) * (1 : Pol) + C (v 2 0 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 2 0 i) * freeRows [(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b1_0, b1_1]
  have s2_1 : combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 1) = (C (v 2 1 0) * (1 : Pol) + C (v 2 1 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 2 1 i) * freeRows [(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b1_0, b1_1]
  have b2_4 : freeRows [(2,2,4),(1,1,2)] v 4 = (quart v) := by
    rw [new_row]
    change (freeRows [(1,1,2)] v 2 + combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 0)) * (freeRows [(1,1,2)] v 2 + combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 1)) = (quart v)
    rw [s2_0, s2_1, b1_2]
    unfold quart affine
    ring
  have b2_0 : freeRows [(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=0) (by decide)).trans b1_0
  have b2_1 : freeRows [(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=1) (by decide)).trans b1_1
  have b2_2 : freeRows [(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=2) (by decide)).trans b1_2
  have s3_0 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0) = (C (v 3 0 0) * (1 : Pol) + C (v 3 0 1) * (X : Pol) + C (v 3 0 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 0 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1, b2_2]
    abel
  have s3_1 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 2 (v 3 1) = (C (v 3 1 0) * (1 : Pol) + C (v 3 1 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 1 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1]
  have b3_6 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := by
    rw [new_row]
    change (freeRows [(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0)) * (freeRows [(2,2,4),(1,1,2)] v 2 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 2 (v 3 1)) = (p6 v)
    rw [s3_0, s3_1, b2_4, b2_2]
    unfold p6
    rfl
  have b3_0 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b2_0
  have b3_1 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b2_1
  have b3_2 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b2_2
  have b3_4 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b2_4
  have s4_0 : combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 6 (v 4 0) = (C (v 4 0 0) * (1 : Pol) + C (v 4 0 1) * (X : Pol) + C (v 4 0 2) * (quad v) + C (v 4 0 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 0 i) * freeRows [(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2, b3_4]
    abel
  have s4_1 : combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 4 (v 4 1) = (C (v 4 1 0) * (1 : Pol) + C (v 4 1 1) * (X : Pol) + C (v 4 1 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 1 i) * freeRows [(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2]
    abel
  have b4_10 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := by
    rw [new_row]
    change (freeRows [(4,2,6),(2,2,4),(1,1,2)] v 6 + combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 6 (v 4 0)) * (freeRows [(4,2,6),(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 4 (v 4 1)) = (p10 v)
    rw [s4_0, s4_1, b3_6, b3_4]
    unfold p10
    rfl
  have b4_0 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b3_0
  have b4_1 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b3_1
  have b4_2 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b3_2
  have b4_4 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b3_4
  have b4_6 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b3_6
  have s5_0 : combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 5 0) = (C (v 5 0 0) * (1 : Pol) + C (v 5 0 1) * (X : Pol) + C (v 5 0 2) * (quad v) + C (v 5 0 4) * (quart v) + C (v 5 0 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 0 i) * freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_6]
    abel
  have s5_1 : combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 5 1) = (C (v 5 1 0) * (1 : Pol) + C (v 5 1 1) * (X : Pol) + C (v 5 1 2) * (quad v) + C (v 5 1 4) * (quart v) + C (v 5 1 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 1 i) * freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_6]
    abel
  have b5_20 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 = (p20 v) := by
    rw [new_row]
    change (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 + combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 5 0)) * (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 + combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 5 1)) = (p20 v)
    rw [s5_0, s5_1, b4_10]
    unfold p20
    rfl
  have b5_0 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b4_0
  have b5_1 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b4_1
  have b5_2 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b4_2
  have b5_4 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b4_4
  have b5_6 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b4_6
  have b5_10 : freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=10) (b:=10) (z:=20) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b4_10
  have s6_0 : combination (gatePivots [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 6 0) = (C (v 6 0 0) * (1 : Pol) + C (v 6 0 1) * (X : Pol) + C (v 6 0 2) * (quad v) + C (v 6 0 4) * (quart v) + C (v 6 0 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 0 i) * freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_6]
    abel
  have s6_1 : combination (gatePivots [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 6 1) = (C (v 6 1 0) * (1 : Pol) + C (v 6 1 1) * (X : Pol) + C (v 6 1 2) * (quad v) + C (v 6 1 4) * (quart v) + C (v 6 1 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 1 i) * freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_6]
    abel
  have b6_16 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 16 = (p16 v) := by
    rw [new_row]
    change (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 + combination (gatePivots [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 6 0)) * (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 + combination (gatePivots [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 6 1)) - (freeRows [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20) = (p16 v)
    rw [s6_0, s6_1, b5_10, b5_20]
    unfold p16
    rfl
  have b6_0 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b5_0
  have b6_1 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b5_1
  have b6_2 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b5_2
  have b6_4 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b5_4
  have b6_6 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b5_6
  have b6_10 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b5_10
  have b6_20 : freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=10) (b:=10) (z:=16) [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b5_20
  have s7_0 : combination (gatePivots [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 20 (v 7 0) = (C (v 7 0 0) * (1 : Pol) + C (v 7 0 1) * (X : Pol) + C (v 7 0 2) * (quad v) + C (v 7 0 4) * (quart v) + C (v 7 0 6) * (p6 v) + C (v 7 0 10) * (p10 v) + C (v 7 0 16) * (p16 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10,16] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 0 i) * freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_6, b6_10, b6_16]
    abel
  have s7_1 : combination (gatePivots [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 7 1) = (C (v 7 1 0) * (1 : Pol) + C (v 7 1 1) * (X : Pol) + C (v 7 1 2) * (quad v) + C (v 7 1 4) * (quart v) + C (v 7 1 6) * (p6 v) + C (v 7 1 10) * (p10 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 1 i) * freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_6, b6_10]
    abel
  have b7_36 : freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 36 = (p36 v) := by
    rw [new_row]
    change (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 + combination (gatePivots [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 20 (v 7 0)) * (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 16 + combination (gatePivots [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 7 1)) = (p36 v)
    rw [s7_0, s7_1, b6_20, b6_16]
    unfold p36
    rfl
  have b7_0 : freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=20) (b:=16) (z:=36) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b6_0
  have b7_1 : freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=20) (b:=16) (z:=36) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b6_1
  have b7_2 : freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=20) (b:=16) (z:=36) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b6_2
  have b7_4 : freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=20) (b:=16) (z:=36) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b6_4
  have b7_6 : freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=20) (b:=16) (z:=36) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b6_6
  have b7_10 : freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=20) (b:=16) (z:=36) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b6_10
  have b7_16 : freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 16 = (p16 v) := (old_row (a:=20) (b:=16) (z:=36) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=16) (by decide)).trans b6_16
  have b7_20 : freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=20) (b:=16) (z:=36) [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b6_20
  have s8_0 : combination (gatePivots [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 36 (v 8 0) = (C (v 8 0 0) * (1 : Pol) + C (v 8 0 1) * (X : Pol) + C (v 8 0 2) * (quad v) + C (v 8 0 4) * (quart v) + C (v 8 0 6) * (p6 v) + C (v 8 0 10) * (p10 v) + C (v 8 0 16) * (p16 v) + C (v 8 0 20) * (p20 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10,16,20] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 0 i) * freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_6, b7_10, b7_16, b7_20]
    abel
  have s8_1 : combination (gatePivots [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 20 (v 8 1) = (C (v 8 1 0) * (1 : Pol) + C (v 8 1 1) * (X : Pol) + C (v 8 1 2) * (quad v) + C (v 8 1 4) * (quart v) + C (v 8 1 6) * (p6 v) + C (v 8 1 10) * (p10 v) + C (v 8 1 16) * (p16 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10,16] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 1 i) * freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_6, b7_10, b7_16]
    abel
  have b8_56 : freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 56 = (p56 v) := by
    rw [new_row]
    change (freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 36 + combination (gatePivots [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 36 (v 8 0)) * (freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 + combination (gatePivots [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 20 (v 8 1)) = (p56 v)
    rw [s8_0, s8_1, b7_36, b7_20]
    unfold p56
    rfl
  have b8_0 : freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b7_0
  have b8_1 : freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b7_1
  have b8_2 : freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b7_2
  have b8_4 : freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b7_4
  have b8_6 : freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b7_6
  have b8_10 : freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b7_10
  have b8_16 : freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 16 = (p16 v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=16) (by decide)).trans b7_16
  have b8_20 : freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b7_20
  have b8_36 : freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 36 = (p36 v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=36) (by decide)).trans b7_36
  have out : freeOutput strictWord v = (C (v 9 0 0) * (1 : Pol) + C (v 9 0 1) * (X : Pol) + C (v 9 0 2) * (quad v) + C (v 9 0 4) * (quart v) + C (v 9 0 6) * (p6 v) + C (v 9 0 10) * (p10 v) + C (v 9 0 16) * (p16 v) + C (v 9 0 20) * (p20 v) + C (v 9 0 36) * (p36 v) + C (v 9 0 56) * (p56 v)) := by
    change ∑ i ∈ gatePivots [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)], (fun i => C (v 9 0 i) * freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i) i = _
    rw [sum_list [0,1,2,4,6,10,16,20,36,56] (by decide +kernel) (by decide +kernel) (fun i => C (v 9 0 i) * freeRows [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b8_0, b8_1, b8_2, b8_4, b8_6, b8_10, b8_16, b8_20, b8_36, b8_56]
    abel
  exact ⟨out.trans (by unfold output; rfl), b8_2, b8_4, b8_6, b8_10, b8_20, b8_16, b8_36, b8_56⟩
theorem any_realization_exact {V : Reg} (h : GateHistory strictWord V) {p : Pol} (hp : p ∈ V) :
    ∃ v : Params, output v = p ∧ (quad v).natDegree=2 ∧ (quart v).natDegree=4 ∧ (p6 v).natDegree=6 ∧ (p10 v).natDegree=10 ∧ (p20 v).natDegree=20 ∧ (p16 v).natDegree=16 ∧ (p36 v).natDegree=36 ∧ (p56 v).natDegree=56 := by
  obtain ⟨v,hr,he⟩ := word_lifts_to_free h (by decide +kernel) hp
  obtain ⟨ho, hx2, hx4, hx6, hx10, hx20, hx16, hx36, hx56⟩ := free_columns_eq v
  refine ⟨v,ho.symm.trans he, (hx2 ▸ (hr 2 (by decide +kernel)).2.2), (hx4 ▸ (hr 4 (by decide +kernel)).2.2), (hx6 ▸ (hr 6 (by decide +kernel)).2.2), (hx10 ▸ (hr 10 (by decide +kernel)).2.2), (hx20 ▸ (hr 20 (by decide +kernel)).2.2), (hx16 ▸ (hr 16 (by decide +kernel)).2.2), (hx36 ▸ (hr 36 (by decide +kernel)).2.2), (hx56 ▸ (hr 56 (by decide +kernel)).2.2)⟩
#print axioms any_realization_exact
end
end MF25.ChapterSix.HistoryJets.Tilt53
end

-- ReverseComplete54.lean
section
namespace MF25.ChapterSix.HistoryJets.Tilt54
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem free_columns_eq (v : Params) : freeOutput strictWord v = output v ∧ freeRows strictWord v 2 = (quad v) ∧ freeRows strictWord v 4 = (quart v) ∧ freeRows strictWord v 6 = (p6 v) ∧ freeRows strictWord v 10 = (p10 v) ∧ freeRows strictWord v 14 = (p14 v) ∧ freeRows strictWord v 28 = (p28 v) ∧ freeRows strictWord v 24 = (p24 v) ∧ freeRows strictWord v 56 = (p56 v) := by
  have b0_0 : freeRows [] v 0 = (1 : Pol) := rfl
  have b0_1 : freeRows [] v 1 = (X : Pol) := rfl
  have s1_0 : combination (gatePivots []) (freeRows [] v) 1 (v 1 0) = (C (v 1 0 0) * (1 : Pol)) := by
    unfold combination
    rw [sum_list [0] (by decide +kernel) (by decide +kernel) (fun i => C (v 1 0 i) * freeRows [] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0_0]
  have s1_1 : combination (gatePivots []) (freeRows [] v) 1 (v 1 1) = (C (v 1 1 0) * (1 : Pol)) := by
    unfold combination
    rw [sum_list [0] (by decide +kernel) (by decide +kernel) (fun i => C (v 1 1 i) * freeRows [] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0_0]
  have b1_2 : freeRows [(1,1,2)] v 2 = (quad v) := by
    rw [new_row]
    change (freeRows [] v 1 + combination (gatePivots []) (freeRows [] v) 1 (v 1 0)) * (freeRows [] v 1 + combination (gatePivots []) (freeRows [] v) 1 (v 1 1)) = (quad v)
    rw [s1_0, s1_1, b0_1]
    unfold quad
    ring
  have b1_0 : freeRows [(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=1) (b:=1) (z:=2) [] v (i:=0) (by decide)).trans b0_0
  have b1_1 : freeRows [(1,1,2)] v 1 = (X : Pol) := (old_row (a:=1) (b:=1) (z:=2) [] v (i:=1) (by decide)).trans b0_1
  have s2_0 : combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 0) = (C (v 2 0 0) * (1 : Pol) + C (v 2 0 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 2 0 i) * freeRows [(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b1_0, b1_1]
  have s2_1 : combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 1) = (C (v 2 1 0) * (1 : Pol) + C (v 2 1 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 2 1 i) * freeRows [(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b1_0, b1_1]
  have b2_4 : freeRows [(2,2,4),(1,1,2)] v 4 = (quart v) := by
    rw [new_row]
    change (freeRows [(1,1,2)] v 2 + combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 0)) * (freeRows [(1,1,2)] v 2 + combination (gatePivots [(1,1,2)]) (freeRows [(1,1,2)] v) 2 (v 2 1)) = (quart v)
    rw [s2_0, s2_1, b1_2]
    unfold quart affine
    ring
  have b2_0 : freeRows [(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=0) (by decide)).trans b1_0
  have b2_1 : freeRows [(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=1) (by decide)).trans b1_1
  have b2_2 : freeRows [(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=2) (b:=2) (z:=4) [(1,1,2)] v (i:=2) (by decide)).trans b1_2
  have s3_0 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0) = (C (v 3 0 0) * (1 : Pol) + C (v 3 0 1) * (X : Pol) + C (v 3 0 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 0 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1, b2_2]
    abel
  have s3_1 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 2 (v 3 1) = (C (v 3 1 0) * (1 : Pol) + C (v 3 1 1) * (X : Pol)) := by
    unfold combination
    rw [sum_list [0,1] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 1 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1]
  have b3_6 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := by
    rw [new_row]
    change (freeRows [(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0)) * (freeRows [(2,2,4),(1,1,2)] v 2 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 2 (v 3 1)) = (p6 v)
    rw [s3_0, s3_1, b2_4, b2_2]
    unfold p6
    rfl
  have b3_0 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b2_0
  have b3_1 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b2_1
  have b3_2 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b2_2
  have b3_4 : freeRows [(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=4) (b:=2) (z:=6) [(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b2_4
  have s4_0 : combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 6 (v 4 0) = (C (v 4 0 0) * (1 : Pol) + C (v 4 0 1) * (X : Pol) + C (v 4 0 2) * (quad v) + C (v 4 0 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 0 i) * freeRows [(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2, b3_4]
    abel
  have s4_1 : combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 4 (v 4 1) = (C (v 4 1 0) * (1 : Pol) + C (v 4 1 1) * (X : Pol) + C (v 4 1 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 1 i) * freeRows [(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2]
    abel
  have b4_10 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := by
    rw [new_row]
    change (freeRows [(4,2,6),(2,2,4),(1,1,2)] v 6 + combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 6 (v 4 0)) * (freeRows [(4,2,6),(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(4,2,6),(2,2,4),(1,1,2)] v) 4 (v 4 1)) = (p10 v)
    rw [s4_0, s4_1, b3_6, b3_4]
    unfold p10
    rfl
  have b4_0 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b3_0
  have b4_1 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b3_1
  have b4_2 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b3_2
  have b4_4 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b3_4
  have b4_6 : freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=6) (b:=4) (z:=10) [(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b3_6
  have s5_0 : combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 5 0) = (C (v 5 0 0) * (1 : Pol) + C (v 5 0 1) * (X : Pol) + C (v 5 0 2) * (quad v) + C (v 5 0 4) * (quart v) + C (v 5 0 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 0 i) * freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_6]
    abel
  have s5_1 : combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 4 (v 5 1) = (C (v 5 1 0) * (1 : Pol) + C (v 5 1 1) * (X : Pol) + C (v 5 1 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 1 i) * freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2]
    abel
  have b5_14 : freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 14 = (p14 v) := by
    rw [new_row]
    change (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 + combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 10 (v 5 0)) * (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 4 (v 5 1)) = (p14 v)
    rw [s5_0, s5_1, b4_10, b4_4]
    unfold p14
    rfl
  have b5_0 : freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=10) (b:=4) (z:=14) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b4_0
  have b5_1 : freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=10) (b:=4) (z:=14) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b4_1
  have b5_2 : freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=10) (b:=4) (z:=14) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b4_2
  have b5_4 : freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=10) (b:=4) (z:=14) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b4_4
  have b5_6 : freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=10) (b:=4) (z:=14) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b4_6
  have b5_10 : freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=10) (b:=4) (z:=14) [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b4_10
  have s6_0 : combination (gatePivots [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 6 0) = (C (v 6 0 0) * (1 : Pol) + C (v 6 0 1) * (X : Pol) + C (v 6 0 2) * (quad v) + C (v 6 0 4) * (quart v) + C (v 6 0 6) * (p6 v) + C (v 6 0 10) * (p10 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 0 i) * freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_6, b5_10]
    abel
  have s6_1 : combination (gatePivots [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 6 1) = (C (v 6 1 0) * (1 : Pol) + C (v 6 1 1) * (X : Pol) + C (v 6 1 2) * (quad v) + C (v 6 1 4) * (quart v) + C (v 6 1 6) * (p6 v) + C (v 6 1 10) * (p10 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 1 i) * freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_6, b5_10]
    abel
  have b6_28 : freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 28 = (p28 v) := by
    rw [new_row]
    change (freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 14 + combination (gatePivots [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 6 0)) * (freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 14 + combination (gatePivots [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 6 1)) = (p28 v)
    rw [s6_0, s6_1, b5_14]
    unfold p28
    rfl
  have b6_0 : freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=14) (b:=14) (z:=28) [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b5_0
  have b6_1 : freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=14) (b:=14) (z:=28) [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b5_1
  have b6_2 : freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=14) (b:=14) (z:=28) [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b5_2
  have b6_4 : freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=14) (b:=14) (z:=28) [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b5_4
  have b6_6 : freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=14) (b:=14) (z:=28) [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b5_6
  have b6_10 : freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=14) (b:=14) (z:=28) [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b5_10
  have b6_14 : freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 14 = (p14 v) := (old_row (a:=14) (b:=14) (z:=28) [(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=14) (by decide)).trans b5_14
  have s7_0 : combination (gatePivots [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 7 0) = (C (v 7 0 0) * (1 : Pol) + C (v 7 0 1) * (X : Pol) + C (v 7 0 2) * (quad v) + C (v 7 0 4) * (quart v) + C (v 7 0 6) * (p6 v) + C (v 7 0 10) * (p10 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 0 i) * freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_6, b6_10]
    abel
  have s7_1 : combination (gatePivots [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 7 1) = (C (v 7 1 0) * (1 : Pol) + C (v 7 1 1) * (X : Pol) + C (v 7 1 2) * (quad v) + C (v 7 1 4) * (quart v) + C (v 7 1 6) * (p6 v) + C (v 7 1 10) * (p10 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 1 i) * freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_6, b6_10]
    abel
  have b7_24 : freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 24 = (p24 v) := by
    rw [new_row]
    change (freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 14 + combination (gatePivots [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 7 0)) * (freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 14 + combination (gatePivots [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 14 (v 7 1)) - (freeRows [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 28) = (p24 v)
    rw [s7_0, s7_1, b6_14, b6_28]
    unfold p24
    rfl
  have b7_0 : freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=14) (b:=14) (z:=24) [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b6_0
  have b7_1 : freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=14) (b:=14) (z:=24) [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b6_1
  have b7_2 : freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=14) (b:=14) (z:=24) [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b6_2
  have b7_4 : freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=14) (b:=14) (z:=24) [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b6_4
  have b7_6 : freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=14) (b:=14) (z:=24) [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b6_6
  have b7_10 : freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=14) (b:=14) (z:=24) [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b6_10
  have b7_14 : freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 14 = (p14 v) := (old_row (a:=14) (b:=14) (z:=24) [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=14) (by decide)).trans b6_14
  have b7_28 : freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 28 = (p28 v) := (old_row (a:=14) (b:=14) (z:=24) [(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=28) (by decide)).trans b6_28
  have s8_0 : combination (gatePivots [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 28 (v 8 0) = (C (v 8 0 0) * (1 : Pol) + C (v 8 0 1) * (X : Pol) + C (v 8 0 2) * (quad v) + C (v 8 0 4) * (quart v) + C (v 8 0 6) * (p6 v) + C (v 8 0 10) * (p10 v) + C (v 8 0 14) * (p14 v) + C (v 8 0 24) * (p24 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10,14,24] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 0 i) * freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_6, b7_10, b7_14, b7_24]
    abel
  have s8_1 : combination (gatePivots [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 28 (v 8 1) = (C (v 8 1 0) * (1 : Pol) + C (v 8 1 1) * (X : Pol) + C (v 8 1 2) * (quad v) + C (v 8 1 4) * (quart v) + C (v 8 1 6) * (p6 v) + C (v 8 1 10) * (p10 v) + C (v 8 1 14) * (p14 v) + C (v 8 1 24) * (p24 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,10,14,24] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 1 i) * freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_6, b7_10, b7_14, b7_24]
    abel
  have b8_56 : freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 56 = (p56 v) := by
    rw [new_row]
    change (freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 28 + combination (gatePivots [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 28 (v 8 0)) * (freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 28 + combination (gatePivots [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v) 28 (v 8 1)) = (p56 v)
    rw [s8_0, s8_1, b7_28]
    unfold p56
    rfl
  have b8_0 : freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b7_0
  have b8_1 : freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b7_1
  have b8_2 : freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b7_2
  have b8_4 : freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b7_4
  have b8_6 : freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b7_6
  have b8_10 : freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 10 = (p10 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=10) (by decide)).trans b7_10
  have b8_14 : freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 14 = (p14 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=14) (by decide)).trans b7_14
  have b8_24 : freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b7_24
  have b8_28 : freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v 28 = (p28 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v (i:=28) (by decide)).trans b7_28
  have out : freeOutput strictWord v = (C (v 9 0 0) * (1 : Pol) + C (v 9 0 1) * (X : Pol) + C (v 9 0 2) * (quad v) + C (v 9 0 4) * (quart v) + C (v 9 0 6) * (p6 v) + C (v 9 0 10) * (p10 v) + C (v 9 0 14) * (p14 v) + C (v 9 0 24) * (p24 v) + C (v 9 0 28) * (p28 v) + C (v 9 0 56) * (p56 v)) := by
    change ∑ i ∈ gatePivots [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)], (fun i => C (v 9 0 i) * freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i) i = _
    rw [sum_list [0,1,2,4,6,10,14,24,28,56] (by decide +kernel) (by decide +kernel) (fun i => C (v 9 0 i) * freeRows [(28,28,56),(14,14,24),(14,14,28),(10,4,14),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b8_0, b8_1, b8_2, b8_4, b8_6, b8_10, b8_14, b8_24, b8_28, b8_56]
    abel
  exact ⟨out.trans (by unfold output; rfl), b8_2, b8_4, b8_6, b8_10, b8_14, b8_28, b8_24, b8_56⟩
theorem any_realization_exact {V : Reg} (h : GateHistory strictWord V) {p : Pol} (hp : p ∈ V) :
    ∃ v : Params, output v = p ∧ (quad v).natDegree=2 ∧ (quart v).natDegree=4 ∧ (p6 v).natDegree=6 ∧ (p10 v).natDegree=10 ∧ (p14 v).natDegree=14 ∧ (p28 v).natDegree=28 ∧ (p24 v).natDegree=24 ∧ (p56 v).natDegree=56 := by
  obtain ⟨v,hr,he⟩ := word_lifts_to_free h (by decide +kernel) hp
  obtain ⟨ho, hx2, hx4, hx6, hx10, hx14, hx28, hx24, hx56⟩ := free_columns_eq v
  refine ⟨v,ho.symm.trans he, (hx2 ▸ (hr 2 (by decide +kernel)).2.2), (hx4 ▸ (hr 4 (by decide +kernel)).2.2), (hx6 ▸ (hr 6 (by decide +kernel)).2.2), (hx10 ▸ (hr 10 (by decide +kernel)).2.2), (hx14 ▸ (hr 14 (by decide +kernel)).2.2), (hx28 ▸ (hr 28 (by decide +kernel)).2.2), (hx24 ▸ (hr 24 (by decide +kernel)).2.2), (hx56 ▸ (hr 56 (by decide +kernel)).2.2)⟩
#print axioms any_realization_exact
end
end MF25.ChapterSix.HistoryJets.Tilt54
end
