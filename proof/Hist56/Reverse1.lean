module
public import Hist56.BasisData
public import Hist56.Words2
public import Hist56.Words0
public import Hist56.Words3

@[expose] public section

-- ReverseComplete31.lean
section
namespace MF25.ChapterSix.HistoryJets.Path31
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem free_columns_eq (v : Params) : freeOutput strictWord v = output v ∧ freeRows strictWord v 2 = (quad v) ∧ freeRows strictWord v 4 = (quart v) ∧ freeRows strictWord v 8 = (p8 v) ∧ freeRows strictWord v 12 = (p12 v) ∧ freeRows strictWord v 20 = (p20 v) ∧ freeRows strictWord v 16 = (p16 v) ∧ freeRows strictWord v 36 = (p36 v) ∧ freeRows strictWord v 56 = (p56 v) := by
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
  have s3_1 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 1) = (C (v 3 1 0) * (1 : Pol) + C (v 3 1 1) * (X : Pol) + C (v 3 1 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 1 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1, b2_2]
    abel
  have b3_8 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := by
    rw [new_row]
    change (freeRows [(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0)) * (freeRows [(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 1)) = (p8 v)
    rw [s3_0, s3_1, b2_4]
    unfold p8 l3 r3
    rfl
  have b3_0 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b2_0
  have b3_1 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b2_1
  have b3_2 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b2_2
  have b3_4 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b2_4
  have s4_0 : combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 4 0) = (C (v 4 0 0) * (1 : Pol) + C (v 4 0 1) * (X : Pol) + C (v 4 0 2) * (quad v) + C (v 4 0 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 0 i) * freeRows [(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2, b3_4]
    abel
  have s4_1 : combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 4 (v 4 1) = (C (v 4 1 0) * (1 : Pol) + C (v 4 1 1) * (X : Pol) + C (v 4 1 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 1 i) * freeRows [(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2]
    abel
  have b4_12 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := by
    rw [new_row]
    change (freeRows [(4,4,8),(2,2,4),(1,1,2)] v 8 + combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 4 0)) * (freeRows [(4,4,8),(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 4 (v 4 1)) = (p12 v)
    rw [s4_0, s4_1, b3_8, b3_4]
    unfold p12 l4 r4
    rfl
  have b4_0 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b3_0
  have b4_1 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b3_1
  have b4_2 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b3_2
  have b4_4 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b3_4
  have b4_8 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b3_8
  have s5_0 : combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 5 0) = (C (v 5 0 0) * (1 : Pol) + C (v 5 0 1) * (X : Pol) + C (v 5 0 2) * (quad v) + C (v 5 0 4) * (quart v) + C (v 5 0 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 0 i) * freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_8]
    abel
  have s5_1 : combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 5 1) = (C (v 5 1 0) * (1 : Pol) + C (v 5 1 1) * (X : Pol) + C (v 5 1 2) * (quad v) + C (v 5 1 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 1 i) * freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4]
    abel
  have b5_20 : freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 20 = (p20 v) := by
    rw [new_row]
    change (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 + combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 5 0)) * (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 + combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 5 1)) = (p20 v)
    rw [s5_0, s5_1, b4_12, b4_8]
    unfold p20 l5 r5
    rfl
  have b5_0 : freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=12) (b:=8) (z:=20) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b4_0
  have b5_1 : freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=12) (b:=8) (z:=20) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b4_1
  have b5_2 : freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=12) (b:=8) (z:=20) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b4_2
  have b5_4 : freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=12) (b:=8) (z:=20) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b4_4
  have b5_8 : freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=12) (b:=8) (z:=20) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b4_8
  have b5_12 : freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=12) (b:=8) (z:=20) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b4_12
  have s6_0 : combination (gatePivots [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 6 0) = (C (v 6 0 0) * (1 : Pol) + C (v 6 0 1) * (X : Pol) + C (v 6 0 2) * (quad v) + C (v 6 0 4) * (quart v) + C (v 6 0 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 0 i) * freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_8]
    abel
  have s6_1 : combination (gatePivots [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 6 1) = (C (v 6 1 0) * (1 : Pol) + C (v 6 1 1) * (X : Pol) + C (v 6 1 2) * (quad v) + C (v 6 1 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 1 i) * freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4]
    abel
  have b6_16 : freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 16 = (p16 v) := by
    rw [new_row]
    change (freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 + combination (gatePivots [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 6 0)) * (freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 + combination (gatePivots [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 6 1)) - (freeRows [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 20) = (p16 v)
    rw [s6_0, s6_1, b5_12, b5_8, b5_20]
    unfold p16 l6 r6
    rfl
  have b6_0 : freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=12) (b:=8) (z:=16) [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b5_0
  have b6_1 : freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=12) (b:=8) (z:=16) [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b5_1
  have b6_2 : freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=12) (b:=8) (z:=16) [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b5_2
  have b6_4 : freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=12) (b:=8) (z:=16) [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b5_4
  have b6_8 : freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=12) (b:=8) (z:=16) [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b5_8
  have b6_12 : freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=12) (b:=8) (z:=16) [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b5_12
  have b6_20 : freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=12) (b:=8) (z:=16) [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b5_20
  have s7_0 : combination (gatePivots [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 20 (v 7 0) = (C (v 7 0 0) * (1 : Pol) + C (v 7 0 1) * (X : Pol) + C (v 7 0 2) * (quad v) + C (v 7 0 4) * (quart v) + C (v 7 0 8) * (p8 v) + C (v 7 0 12) * (p12 v) + C (v 7 0 16) * (p16 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12,16] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 0 i) * freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_8, b6_12, b6_16]
    abel
  have s7_1 : combination (gatePivots [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 16 (v 7 1) = (C (v 7 1 0) * (1 : Pol) + C (v 7 1 1) * (X : Pol) + C (v 7 1 2) * (quad v) + C (v 7 1 4) * (quart v) + C (v 7 1 8) * (p8 v) + C (v 7 1 12) * (p12 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 1 i) * freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_8, b6_12]
    abel
  have b7_36 : freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 36 = (p36 v) := by
    rw [new_row]
    change (freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 20 + combination (gatePivots [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 20 (v 7 0)) * (freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 16 + combination (gatePivots [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 16 (v 7 1)) = (p36 v)
    rw [s7_0, s7_1, b6_20, b6_16]
    unfold p36 l7 r7
    rfl
  have b7_0 : freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=20) (b:=16) (z:=36) [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b6_0
  have b7_1 : freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=20) (b:=16) (z:=36) [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b6_1
  have b7_2 : freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=20) (b:=16) (z:=36) [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b6_2
  have b7_4 : freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=20) (b:=16) (z:=36) [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b6_4
  have b7_8 : freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=20) (b:=16) (z:=36) [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b6_8
  have b7_12 : freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=20) (b:=16) (z:=36) [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b6_12
  have b7_16 : freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 16 = (p16 v) := (old_row (a:=20) (b:=16) (z:=36) [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=16) (by decide)).trans b6_16
  have b7_20 : freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=20) (b:=16) (z:=36) [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b6_20
  have s8_0 : combination (gatePivots [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 36 (v 8 0) = (C (v 8 0 0) * (1 : Pol) + C (v 8 0 1) * (X : Pol) + C (v 8 0 2) * (quad v) + C (v 8 0 4) * (quart v) + C (v 8 0 8) * (p8 v) + C (v 8 0 12) * (p12 v) + C (v 8 0 16) * (p16 v) + C (v 8 0 20) * (p20 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12,16,20] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 0 i) * freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_8, b7_12, b7_16, b7_20]
    abel
  have s8_1 : combination (gatePivots [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 20 (v 8 1) = (C (v 8 1 0) * (1 : Pol) + C (v 8 1 1) * (X : Pol) + C (v 8 1 2) * (quad v) + C (v 8 1 4) * (quart v) + C (v 8 1 8) * (p8 v) + C (v 8 1 12) * (p12 v) + C (v 8 1 16) * (p16 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12,16] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 1 i) * freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_8, b7_12, b7_16]
    abel
  have b8_56 : freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 56 = (p56 v) := by
    rw [new_row]
    change (freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 36 + combination (gatePivots [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 36 (v 8 0)) * (freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 20 + combination (gatePivots [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 20 (v 8 1)) = (p56 v)
    rw [s8_0, s8_1, b7_36, b7_20]
    unfold p56 l8 r8
    rfl
  have b8_0 : freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b7_0
  have b8_1 : freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b7_1
  have b8_2 : freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b7_2
  have b8_4 : freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b7_4
  have b8_8 : freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b7_8
  have b8_12 : freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b7_12
  have b8_16 : freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 16 = (p16 v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=16) (by decide)).trans b7_16
  have b8_20 : freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b7_20
  have b8_36 : freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 36 = (p36 v) := (old_row (a:=36) (b:=20) (z:=56) [(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=36) (by decide)).trans b7_36
  have out : freeOutput strictWord v = (C (v 9 0 0) * (1 : Pol) + C (v 9 0 1) * (X : Pol) + C (v 9 0 2) * (quad v) + C (v 9 0 4) * (quart v) + C (v 9 0 8) * (p8 v) + C (v 9 0 12) * (p12 v) + C (v 9 0 16) * (p16 v) + C (v 9 0 20) * (p20 v) + C (v 9 0 36) * (p36 v) + C (v 9 0 56) * (p56 v)) := by
    change ∑ i ∈ gatePivots [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)], (fun i => C (v 9 0 i) * freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i) i = _
    rw [sum_list [0,1,2,4,8,12,16,20,36,56] (by decide +kernel) (by decide +kernel) (fun i => C (v 9 0 i) * freeRows [(36,20,56),(20,16,36),(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b8_0, b8_1, b8_2, b8_4, b8_8, b8_12, b8_16, b8_20, b8_36, b8_56]
    abel
  exact ⟨out.trans (by unfold output; rfl), b8_2, b8_4, b8_8, b8_12, b8_20, b8_16, b8_36, b8_56⟩
theorem any_realization_exact {V : Reg} (h : GateHistory strictWord V) {p : Pol} (hp : p ∈ V) :
    ∃ v : Params, output v = p ∧ (quad v).natDegree=2 ∧ (quart v).natDegree=4 ∧ (p8 v).natDegree=8 ∧ (p12 v).natDegree=12 ∧ (p20 v).natDegree=20 ∧ (p16 v).natDegree=16 ∧ (p36 v).natDegree=36 ∧ (p56 v).natDegree=56 := by
  obtain ⟨v,hr,he⟩ := word_lifts_to_free h (by decide +kernel) hp
  obtain ⟨ho, hx2, hx4, hx8, hx12, hx20, hx16, hx36, hx56⟩ := free_columns_eq v
  refine ⟨v,ho.symm.trans he, (hx2 ▸ (hr 2 (by decide +kernel)).2.2), (hx4 ▸ (hr 4 (by decide +kernel)).2.2), (hx8 ▸ (hr 8 (by decide +kernel)).2.2), (hx12 ▸ (hr 12 (by decide +kernel)).2.2), (hx20 ▸ (hr 20 (by decide +kernel)).2.2), (hx16 ▸ (hr 16 (by decide +kernel)).2.2), (hx36 ▸ (hr 36 (by decide +kernel)).2.2), (hx56 ▸ (hr 56 (by decide +kernel)).2.2)⟩
#print axioms any_realization_exact
end
end MF25.ChapterSix.HistoryJets.Path31
end

-- ReverseComplete32.lean
section
namespace MF25.ChapterSix.HistoryJets.Tilt32
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem free_columns_eq (v : Params) : freeOutput strictWord v = output v ∧ freeRows strictWord v 2 = (quad v) ∧ freeRows strictWord v 4 = (quart v) ∧ freeRows strictWord v 6 = (p6 v) ∧ freeRows strictWord v 8 = (p8 v) ∧ freeRows strictWord v 16 = (p16 v) ∧ freeRows strictWord v 32 = (p32 v) ∧ freeRows strictWord v 24 = (p24 v) ∧ freeRows strictWord v 56 = (p56 v) := by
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
  have s5_1 : combination (gatePivots [(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 8 (v 5 1) = (C (v 5 1 0) * (1 : Pol) + C (v 5 1 1) * (X : Pol) + C (v 5 1 2) * (quad v) + C (v 5 1 4) * (quart v) + C (v 5 1 6) * (p6 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 1 i) * freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_6]
    abel
  have b5_16 : freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 16 = (p16 v) := by
    rw [new_row]
    change (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 + combination (gatePivots [(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 8 (v 5 0)) * (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 + combination (gatePivots [(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 8 (v 5 1)) = (p16 v)
    rw [s5_0, s5_1, b4_8]
    unfold p16
    rfl
  have b5_0 : freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=8) (b:=8) (z:=16) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b4_0
  have b5_1 : freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=8) (b:=8) (z:=16) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b4_1
  have b5_2 : freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=8) (b:=8) (z:=16) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b4_2
  have b5_4 : freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=8) (b:=8) (z:=16) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b4_4
  have b5_6 : freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=8) (b:=8) (z:=16) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b4_6
  have b5_8 : freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=8) (b:=8) (z:=16) [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b4_8
  have s6_0 : combination (gatePivots [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 6 0) = (C (v 6 0 0) * (1 : Pol) + C (v 6 0 1) * (X : Pol) + C (v 6 0 2) * (quad v) + C (v 6 0 4) * (quart v) + C (v 6 0 6) * (p6 v) + C (v 6 0 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 0 i) * freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_6, b5_8]
    abel
  have s6_1 : combination (gatePivots [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 6 1) = (C (v 6 1 0) * (1 : Pol) + C (v 6 1 1) * (X : Pol) + C (v 6 1 2) * (quad v) + C (v 6 1 4) * (quart v) + C (v 6 1 6) * (p6 v) + C (v 6 1 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 1 i) * freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_6, b5_8]
    abel
  have b6_32 : freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 32 = (p32 v) := by
    rw [new_row]
    change (freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 16 + combination (gatePivots [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 6 0)) * (freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 16 + combination (gatePivots [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 6 1)) = (p32 v)
    rw [s6_0, s6_1, b5_16]
    unfold p32
    rfl
  have b6_0 : freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=16) (b:=16) (z:=32) [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b5_0
  have b6_1 : freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=16) (b:=16) (z:=32) [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b5_1
  have b6_2 : freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=16) (b:=16) (z:=32) [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b5_2
  have b6_4 : freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=16) (b:=16) (z:=32) [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b5_4
  have b6_6 : freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=16) (b:=16) (z:=32) [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b5_6
  have b6_8 : freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=16) (b:=16) (z:=32) [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b5_8
  have b6_16 : freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 16 = (p16 v) := (old_row (a:=16) (b:=16) (z:=32) [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=16) (by decide)).trans b5_16
  have s7_0 : combination (gatePivots [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 7 0) = (C (v 7 0 0) * (1 : Pol) + C (v 7 0 1) * (X : Pol) + C (v 7 0 2) * (quad v) + C (v 7 0 4) * (quart v) + C (v 7 0 6) * (p6 v) + C (v 7 0 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 0 i) * freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_6, b6_8]
    abel
  have s7_1 : combination (gatePivots [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 7 1) = (C (v 7 1 0) * (1 : Pol) + C (v 7 1 1) * (X : Pol) + C (v 7 1 2) * (quad v) + C (v 7 1 4) * (quart v) + C (v 7 1 6) * (p6 v) + C (v 7 1 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 1 i) * freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_6, b6_8]
    abel
  have b7_24 : freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 24 = (p24 v) := by
    rw [new_row]
    change (freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 16 + combination (gatePivots [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 7 0)) * (freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 16 + combination (gatePivots [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 16 (v 7 1)) - (freeRows [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 32) = (p24 v)
    rw [s7_0, s7_1, b6_16, b6_32]
    unfold p24
    rfl
  have b7_0 : freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=16) (b:=16) (z:=24) [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b6_0
  have b7_1 : freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=16) (b:=16) (z:=24) [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b6_1
  have b7_2 : freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=16) (b:=16) (z:=24) [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b6_2
  have b7_4 : freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=16) (b:=16) (z:=24) [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b6_4
  have b7_6 : freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=16) (b:=16) (z:=24) [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b6_6
  have b7_8 : freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=16) (b:=16) (z:=24) [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b6_8
  have b7_16 : freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 16 = (p16 v) := (old_row (a:=16) (b:=16) (z:=24) [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=16) (by decide)).trans b6_16
  have b7_32 : freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 32 = (p32 v) := (old_row (a:=16) (b:=16) (z:=24) [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=32) (by decide)).trans b6_32
  have s8_0 : combination (gatePivots [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 32 (v 8 0) = (C (v 8 0 0) * (1 : Pol) + C (v 8 0 1) * (X : Pol) + C (v 8 0 2) * (quad v) + C (v 8 0 4) * (quart v) + C (v 8 0 6) * (p6 v) + C (v 8 0 8) * (p8 v) + C (v 8 0 16) * (p16 v) + C (v 8 0 24) * (p24 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8,16,24] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 0 i) * freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_6, b7_8, b7_16, b7_24]
    abel
  have s8_1 : combination (gatePivots [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 24 (v 8 1) = (C (v 8 1 0) * (1 : Pol) + C (v 8 1 1) * (X : Pol) + C (v 8 1 2) * (quad v) + C (v 8 1 4) * (quart v) + C (v 8 1 6) * (p6 v) + C (v 8 1 8) * (p8 v) + C (v 8 1 16) * (p16 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,6,8,16] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 1 i) * freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_6, b7_8, b7_16]
    abel
  have b8_56 : freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 56 = (p56 v) := by
    rw [new_row]
    change (freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 32 + combination (gatePivots [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 32 (v 8 0)) * (freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 24 + combination (gatePivots [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]) (freeRows [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v) 24 (v 8 1)) = (p56 v)
    rw [s8_0, s8_1, b7_32, b7_24]
    unfold p56
    rfl
  have b8_0 : freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=32) (b:=24) (z:=56) [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b7_0
  have b8_1 : freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=32) (b:=24) (z:=56) [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b7_1
  have b8_2 : freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=32) (b:=24) (z:=56) [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b7_2
  have b8_4 : freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=32) (b:=24) (z:=56) [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b7_4
  have b8_6 : freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 6 = (p6 v) := (old_row (a:=32) (b:=24) (z:=56) [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=6) (by decide)).trans b7_6
  have b8_8 : freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=32) (b:=24) (z:=56) [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b7_8
  have b8_16 : freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 16 = (p16 v) := (old_row (a:=32) (b:=24) (z:=56) [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=16) (by decide)).trans b7_16
  have b8_24 : freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=32) (b:=24) (z:=56) [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b7_24
  have b8_32 : freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v 32 = (p32 v) := (old_row (a:=32) (b:=24) (z:=56) [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v (i:=32) (by decide)).trans b7_32
  have out : freeOutput strictWord v = (C (v 9 0 0) * (1 : Pol) + C (v 9 0 1) * (X : Pol) + C (v 9 0 2) * (quad v) + C (v 9 0 4) * (quart v) + C (v 9 0 6) * (p6 v) + C (v 9 0 8) * (p8 v) + C (v 9 0 16) * (p16 v) + C (v 9 0 24) * (p24 v) + C (v 9 0 32) * (p32 v) + C (v 9 0 56) * (p56 v)) := by
    change ∑ i ∈ gatePivots [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)], (fun i => C (v 9 0 i) * freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i) i = _
    rw [sum_list [0,1,2,4,6,8,16,24,32,56] (by decide +kernel) (by decide +kernel) (fun i => C (v 9 0 i) * freeRows [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b8_0, b8_1, b8_2, b8_4, b8_6, b8_8, b8_16, b8_24, b8_32, b8_56]
    abel
  exact ⟨out.trans (by unfold output; rfl), b8_2, b8_4, b8_6, b8_8, b8_16, b8_32, b8_24, b8_56⟩
theorem any_realization_exact {V : Reg} (h : GateHistory strictWord V) {p : Pol} (hp : p ∈ V) :
    ∃ v : Params, output v = p ∧ (quad v).natDegree=2 ∧ (quart v).natDegree=4 ∧ (p6 v).natDegree=6 ∧ (p8 v).natDegree=8 ∧ (p16 v).natDegree=16 ∧ (p32 v).natDegree=32 ∧ (p24 v).natDegree=24 ∧ (p56 v).natDegree=56 := by
  obtain ⟨v,hr,he⟩ := word_lifts_to_free h (by decide +kernel) hp
  obtain ⟨ho, hx2, hx4, hx6, hx8, hx16, hx32, hx24, hx56⟩ := free_columns_eq v
  refine ⟨v,ho.symm.trans he, (hx2 ▸ (hr 2 (by decide +kernel)).2.2), (hx4 ▸ (hr 4 (by decide +kernel)).2.2), (hx6 ▸ (hr 6 (by decide +kernel)).2.2), (hx8 ▸ (hr 8 (by decide +kernel)).2.2), (hx16 ▸ (hr 16 (by decide +kernel)).2.2), (hx32 ▸ (hr 32 (by decide +kernel)).2.2), (hx24 ▸ (hr 24 (by decide +kernel)).2.2), (hx56 ▸ (hr 56 (by decide +kernel)).2.2)⟩
#print axioms any_realization_exact
end
end MF25.ChapterSix.HistoryJets.Tilt32
end

-- ReverseComplete35.lean
section
namespace MF25.ChapterSix.HistoryJets.Path35
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem free_columns_eq (v : Params) : freeOutput strictWord v = output v ∧ freeRows strictWord v 2 = (quad v) ∧ freeRows strictWord v 4 = (quart v) ∧ freeRows strictWord v 8 = (p8 v) ∧ freeRows strictWord v 12 = (p12 v) ∧ freeRows strictWord v 24 = (p24 v) ∧ freeRows strictWord v 48 = (p48 v) ∧ freeRows strictWord v 36 = (p36 v) ∧ freeRows strictWord v 56 = (p56 v) := by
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
  have s3_1 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 1) = (C (v 3 1 0) * (1 : Pol) + C (v 3 1 1) * (X : Pol) + C (v 3 1 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 1 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1, b2_2]
    abel
  have b3_8 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := by
    rw [new_row]
    change (freeRows [(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0)) * (freeRows [(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 1)) = (p8 v)
    rw [s3_0, s3_1, b2_4]
    unfold p8 l3 r3
    rfl
  have b3_0 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b2_0
  have b3_1 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b2_1
  have b3_2 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b2_2
  have b3_4 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b2_4
  have s4_0 : combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 4 0) = (C (v 4 0 0) * (1 : Pol) + C (v 4 0 1) * (X : Pol) + C (v 4 0 2) * (quad v) + C (v 4 0 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 0 i) * freeRows [(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2, b3_4]
    abel
  have s4_1 : combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 4 (v 4 1) = (C (v 4 1 0) * (1 : Pol) + C (v 4 1 1) * (X : Pol) + C (v 4 1 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 1 i) * freeRows [(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2]
    abel
  have b4_12 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := by
    rw [new_row]
    change (freeRows [(4,4,8),(2,2,4),(1,1,2)] v 8 + combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 4 0)) * (freeRows [(4,4,8),(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 4 (v 4 1)) = (p12 v)
    rw [s4_0, s4_1, b3_8, b3_4]
    unfold p12 l4 r4
    rfl
  have b4_0 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b3_0
  have b4_1 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b3_1
  have b4_2 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b3_2
  have b4_4 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b3_4
  have b4_8 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b3_8
  have s5_0 : combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 5 0) = (C (v 5 0 0) * (1 : Pol) + C (v 5 0 1) * (X : Pol) + C (v 5 0 2) * (quad v) + C (v 5 0 4) * (quart v) + C (v 5 0 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 0 i) * freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_8]
    abel
  have s5_1 : combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 5 1) = (C (v 5 1 0) * (1 : Pol) + C (v 5 1 1) * (X : Pol) + C (v 5 1 2) * (quad v) + C (v 5 1 4) * (quart v) + C (v 5 1 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 1 i) * freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_8]
    abel
  have b5_24 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := by
    rw [new_row]
    change (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 + combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 5 0)) * (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 + combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 5 1)) = (p24 v)
    rw [s5_0, s5_1, b4_12]
    unfold p24 l5 r5
    rfl
  have b5_0 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b4_0
  have b5_1 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b4_1
  have b5_2 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b4_2
  have b5_4 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b4_4
  have b5_8 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b4_8
  have b5_12 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b4_12
  have s6_0 : combination (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 6 0) = (C (v 6 0 0) * (1 : Pol) + C (v 6 0 1) * (X : Pol) + C (v 6 0 2) * (quad v) + C (v 6 0 4) * (quart v) + C (v 6 0 8) * (p8 v) + C (v 6 0 12) * (p12 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 0 i) * freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_8, b5_12]
    abel
  have s6_1 : combination (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 6 1) = (C (v 6 1 0) * (1 : Pol) + C (v 6 1 1) * (X : Pol) + C (v 6 1 2) * (quad v) + C (v 6 1 4) * (quart v) + C (v 6 1 8) * (p8 v) + C (v 6 1 12) * (p12 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 1 i) * freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_8, b5_12]
    abel
  have b6_48 : freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 48 = (p48 v) := by
    rw [new_row]
    change (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 + combination (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 6 0)) * (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 + combination (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 6 1)) = (p48 v)
    rw [s6_0, s6_1, b5_24]
    unfold p48 l6 r6
    rfl
  have b6_0 : freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b5_0
  have b6_1 : freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b5_1
  have b6_2 : freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b5_2
  have b6_4 : freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b5_4
  have b6_8 : freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b5_8
  have b6_12 : freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b5_12
  have b6_24 : freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b5_24
  have s7_0 : combination (gatePivots [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 7 0) = (C (v 7 0 0) * (1 : Pol) + C (v 7 0 1) * (X : Pol) + C (v 7 0 2) * (quad v) + C (v 7 0 4) * (quart v) + C (v 7 0 8) * (p8 v) + C (v 7 0 12) * (p12 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 0 i) * freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_8, b6_12]
    abel
  have s7_1 : combination (gatePivots [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 7 1) = (C (v 7 1 0) * (1 : Pol) + C (v 7 1 1) * (X : Pol) + C (v 7 1 2) * (quad v) + C (v 7 1 4) * (quart v) + C (v 7 1 8) * (p8 v) + C (v 7 1 12) * (p12 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 1 i) * freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_8, b6_12]
    abel
  have b7_36 : freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 36 = (p36 v) := by
    rw [new_row]
    change (freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 + combination (gatePivots [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 7 0)) * (freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 + combination (gatePivots [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 7 1)) - (freeRows [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 48) = (p36 v)
    rw [s7_0, s7_1, b6_24, b6_48]
    unfold p36 l7 r7
    rfl
  have b7_0 : freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=24) (b:=24) (z:=36) [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b6_0
  have b7_1 : freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=24) (b:=24) (z:=36) [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b6_1
  have b7_2 : freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=24) (b:=24) (z:=36) [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b6_2
  have b7_4 : freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=24) (b:=24) (z:=36) [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b6_4
  have b7_8 : freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=24) (b:=24) (z:=36) [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b6_8
  have b7_12 : freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=24) (b:=24) (z:=36) [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b6_12
  have b7_24 : freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=24) (b:=24) (z:=36) [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b6_24
  have b7_48 : freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 48 = (p48 v) := (old_row (a:=24) (b:=24) (z:=36) [(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=48) (by decide)).trans b6_48
  have s8_0 : combination (gatePivots [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 48 (v 8 0) = (C (v 8 0 0) * (1 : Pol) + C (v 8 0 1) * (X : Pol) + C (v 8 0 2) * (quad v) + C (v 8 0 4) * (quart v) + C (v 8 0 8) * (p8 v) + C (v 8 0 12) * (p12 v) + C (v 8 0 24) * (p24 v) + C (v 8 0 36) * (p36 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12,24,36] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 0 i) * freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_8, b7_12, b7_24, b7_36]
    abel
  have s8_1 : combination (gatePivots [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 8 1) = (C (v 8 1 0) * (1 : Pol) + C (v 8 1 1) * (X : Pol) + C (v 8 1 2) * (quad v) + C (v 8 1 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 1 i) * freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4]
    abel
  have b8_56 : freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 56 = (p56 v) := by
    rw [new_row]
    change (freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 48 + combination (gatePivots [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 48 (v 8 0)) * (freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 + combination (gatePivots [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 8 1)) = (p56 v)
    rw [s8_0, s8_1, b7_48, b7_8]
    unfold p56 l8 r8
    rfl
  have b8_0 : freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b7_0
  have b8_1 : freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b7_1
  have b8_2 : freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b7_2
  have b8_4 : freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b7_4
  have b8_8 : freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b7_8
  have b8_12 : freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b7_12
  have b8_24 : freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b7_24
  have b8_36 : freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 36 = (p36 v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=36) (by decide)).trans b7_36
  have b8_48 : freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 48 = (p48 v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=48) (by decide)).trans b7_48
  have out : freeOutput strictWord v = (C (v 9 0 0) * (1 : Pol) + C (v 9 0 1) * (X : Pol) + C (v 9 0 2) * (quad v) + C (v 9 0 4) * (quart v) + C (v 9 0 8) * (p8 v) + C (v 9 0 12) * (p12 v) + C (v 9 0 24) * (p24 v) + C (v 9 0 36) * (p36 v) + C (v 9 0 48) * (p48 v) + C (v 9 0 56) * (p56 v)) := by
    change ∑ i ∈ gatePivots [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)], (fun i => C (v 9 0 i) * freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i) i = _
    rw [sum_list [0,1,2,4,8,12,24,36,48,56] (by decide +kernel) (by decide +kernel) (fun i => C (v 9 0 i) * freeRows [(48,8,56),(24,24,36),(24,24,48),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b8_0, b8_1, b8_2, b8_4, b8_8, b8_12, b8_24, b8_36, b8_48, b8_56]
    abel
  exact ⟨out.trans (by unfold output; rfl), b8_2, b8_4, b8_8, b8_12, b8_24, b8_48, b8_36, b8_56⟩
theorem any_realization_exact {V : Reg} (h : GateHistory strictWord V) {p : Pol} (hp : p ∈ V) :
    ∃ v : Params, output v = p ∧ (quad v).natDegree=2 ∧ (quart v).natDegree=4 ∧ (p8 v).natDegree=8 ∧ (p12 v).natDegree=12 ∧ (p24 v).natDegree=24 ∧ (p48 v).natDegree=48 ∧ (p36 v).natDegree=36 ∧ (p56 v).natDegree=56 := by
  obtain ⟨v,hr,he⟩ := word_lifts_to_free h (by decide +kernel) hp
  obtain ⟨ho, hx2, hx4, hx8, hx12, hx24, hx48, hx36, hx56⟩ := free_columns_eq v
  refine ⟨v,ho.symm.trans he, (hx2 ▸ (hr 2 (by decide +kernel)).2.2), (hx4 ▸ (hr 4 (by decide +kernel)).2.2), (hx8 ▸ (hr 8 (by decide +kernel)).2.2), (hx12 ▸ (hr 12 (by decide +kernel)).2.2), (hx24 ▸ (hr 24 (by decide +kernel)).2.2), (hx48 ▸ (hr 48 (by decide +kernel)).2.2), (hx36 ▸ (hr 36 (by decide +kernel)).2.2), (hx56 ▸ (hr 56 (by decide +kernel)).2.2)⟩
#print axioms any_realization_exact
end
end MF25.ChapterSix.HistoryJets.Path35
end

-- ReverseComplete38.lean
section
namespace MF25.ChapterSix.HistoryJets.Path38
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem free_columns_eq (v : Params) : freeOutput strictWord v = output v ∧ freeRows strictWord v 2 = (quad v) ∧ freeRows strictWord v 4 = (quart v) ∧ freeRows strictWord v 8 = (p8 v) ∧ freeRows strictWord v 12 = (p12 v) ∧ freeRows strictWord v 24 = (p24 v) ∧ freeRows strictWord v 20 = (p20 v) ∧ freeRows strictWord v 48 = (p48 v) ∧ freeRows strictWord v 56 = (p56 v) := by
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
  have s3_1 : combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 1) = (C (v 3 1 0) * (1 : Pol) + C (v 3 1 1) * (X : Pol) + C (v 3 1 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 3 1 i) * freeRows [(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b2_0, b2_1, b2_2]
    abel
  have b3_8 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := by
    rw [new_row]
    change (freeRows [(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 0)) * (freeRows [(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(2,2,4),(1,1,2)]) (freeRows [(2,2,4),(1,1,2)] v) 4 (v 3 1)) = (p8 v)
    rw [s3_0, s3_1, b2_4]
    unfold p8 l3 r3
    rfl
  have b3_0 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b2_0
  have b3_1 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b2_1
  have b3_2 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b2_2
  have b3_4 : freeRows [(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=4) (b:=4) (z:=8) [(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b2_4
  have s4_0 : combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 4 0) = (C (v 4 0 0) * (1 : Pol) + C (v 4 0 1) * (X : Pol) + C (v 4 0 2) * (quad v) + C (v 4 0 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 0 i) * freeRows [(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2, b3_4]
    abel
  have s4_1 : combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 4 (v 4 1) = (C (v 4 1 0) * (1 : Pol) + C (v 4 1 1) * (X : Pol) + C (v 4 1 2) * (quad v)) := by
    unfold combination
    rw [sum_list [0,1,2] (by decide +kernel) (by decide +kernel) (fun i => C (v 4 1 i) * freeRows [(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b3_0, b3_1, b3_2]
    abel
  have b4_12 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := by
    rw [new_row]
    change (freeRows [(4,4,8),(2,2,4),(1,1,2)] v 8 + combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 4 0)) * (freeRows [(4,4,8),(2,2,4),(1,1,2)] v 4 + combination (gatePivots [(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(4,4,8),(2,2,4),(1,1,2)] v) 4 (v 4 1)) = (p12 v)
    rw [s4_0, s4_1, b3_8, b3_4]
    unfold p12 l4 r4
    rfl
  have b4_0 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b3_0
  have b4_1 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b3_1
  have b4_2 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b3_2
  have b4_4 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b3_4
  have b4_8 : freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=8) (b:=4) (z:=12) [(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b3_8
  have s5_0 : combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 5 0) = (C (v 5 0 0) * (1 : Pol) + C (v 5 0 1) * (X : Pol) + C (v 5 0 2) * (quad v) + C (v 5 0 4) * (quart v) + C (v 5 0 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 0 i) * freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_8]
    abel
  have s5_1 : combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 5 1) = (C (v 5 1 0) * (1 : Pol) + C (v 5 1 1) * (X : Pol) + C (v 5 1 2) * (quad v) + C (v 5 1 4) * (quart v) + C (v 5 1 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 5 1 i) * freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b4_0, b4_1, b4_2, b4_4, b4_8]
    abel
  have b5_24 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := by
    rw [new_row]
    change (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 + combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 5 0)) * (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 + combination (gatePivots [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 5 1)) = (p24 v)
    rw [s5_0, s5_1, b4_12]
    unfold p24 l5 r5
    rfl
  have b5_0 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b4_0
  have b5_1 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b4_1
  have b5_2 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b4_2
  have b5_4 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b4_4
  have b5_8 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b4_8
  have b5_12 : freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=12) (b:=12) (z:=24) [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b4_12
  have s6_0 : combination (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 6 0) = (C (v 6 0 0) * (1 : Pol) + C (v 6 0 1) * (X : Pol) + C (v 6 0 2) * (quad v) + C (v 6 0 4) * (quart v) + C (v 6 0 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 0 i) * freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_8]
    abel
  have s6_1 : combination (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 6 1) = (C (v 6 1 0) * (1 : Pol) + C (v 6 1 1) * (X : Pol) + C (v 6 1 2) * (quad v) + C (v 6 1 4) * (quart v) + C (v 6 1 8) * (p8 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8] (by decide +kernel) (by decide +kernel) (fun i => C (v 6 1 i) * freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b5_0, b5_1, b5_2, b5_4, b5_8]
    abel
  have b6_20 : freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 20 = (p20 v) := by
    rw [new_row]
    change (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 + combination (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 6 0)) * (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 + combination (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 6 1)) - (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24) = (p20 v)
    rw [s6_0, s6_1, b5_12, b5_24]
    unfold p20 l6 r6
    rfl
  have b6_0 : freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=12) (b:=12) (z:=20) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b5_0
  have b6_1 : freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=12) (b:=12) (z:=20) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b5_1
  have b6_2 : freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=12) (b:=12) (z:=20) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b5_2
  have b6_4 : freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=12) (b:=12) (z:=20) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b5_4
  have b6_8 : freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=12) (b:=12) (z:=20) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b5_8
  have b6_12 : freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=12) (b:=12) (z:=20) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b5_12
  have b6_24 : freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=12) (b:=12) (z:=20) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b5_24
  have s7_0 : combination (gatePivots [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 7 0) = (C (v 7 0 0) * (1 : Pol) + C (v 7 0 1) * (X : Pol) + C (v 7 0 2) * (quad v) + C (v 7 0 4) * (quart v) + C (v 7 0 8) * (p8 v) + C (v 7 0 12) * (p12 v) + C (v 7 0 20) * (p20 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12,20] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 0 i) * freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_8, b6_12, b6_20]
    abel
  have s7_1 : combination (gatePivots [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 7 1) = (C (v 7 1 0) * (1 : Pol) + C (v 7 1 1) * (X : Pol) + C (v 7 1 2) * (quad v) + C (v 7 1 4) * (quart v) + C (v 7 1 8) * (p8 v) + C (v 7 1 12) * (p12 v) + C (v 7 1 20) * (p20 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12,20] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 1 i) * freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_8, b6_12, b6_20]
    abel
  have b7_48 : freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 48 = (p48 v) := by
    rw [new_row]
    change (freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 + combination (gatePivots [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 7 0)) * (freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 + combination (gatePivots [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 24 (v 7 1)) = (p48 v)
    rw [s7_0, s7_1, b6_24]
    unfold p48 l7 r7
    rfl
  have b7_0 : freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b6_0
  have b7_1 : freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b6_1
  have b7_2 : freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b6_2
  have b7_4 : freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b6_4
  have b7_8 : freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b6_8
  have b7_12 : freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b6_12
  have b7_20 : freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b6_20
  have b7_24 : freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=24) (b:=24) (z:=48) [(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b6_24
  have s8_0 : combination (gatePivots [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 48 (v 8 0) = (C (v 8 0 0) * (1 : Pol) + C (v 8 0 1) * (X : Pol) + C (v 8 0 2) * (quad v) + C (v 8 0 4) * (quart v) + C (v 8 0 8) * (p8 v) + C (v 8 0 12) * (p12 v) + C (v 8 0 20) * (p20 v) + C (v 8 0 24) * (p24 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12,20,24] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 0 i) * freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_8, b7_12, b7_20, b7_24]
    abel
  have s8_1 : combination (gatePivots [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 8 1) = (C (v 8 1 0) * (1 : Pol) + C (v 8 1 1) * (X : Pol) + C (v 8 1 2) * (quad v) + C (v 8 1 4) * (quart v)) := by
    unfold combination
    rw [sum_list [0,1,2,4] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 1 i) * freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4]
    abel
  have b8_56 : freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 56 = (p56 v) := by
    rw [new_row]
    change (freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 48 + combination (gatePivots [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 48 (v 8 0)) * (freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 + combination (gatePivots [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 8 (v 8 1)) = (p56 v)
    rw [s8_0, s8_1, b7_48, b7_8]
    unfold p56 l8 r8
    rfl
  have b8_0 : freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b7_0
  have b8_1 : freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b7_1
  have b8_2 : freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b7_2
  have b8_4 : freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b7_4
  have b8_8 : freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b7_8
  have b8_12 : freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b7_12
  have b8_20 : freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 20 = (p20 v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=20) (by decide)).trans b7_20
  have b8_24 : freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b7_24
  have b8_48 : freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 48 = (p48 v) := (old_row (a:=48) (b:=8) (z:=56) [(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=48) (by decide)).trans b7_48
  have out : freeOutput strictWord v = (C (v 9 0 0) * (1 : Pol) + C (v 9 0 1) * (X : Pol) + C (v 9 0 2) * (quad v) + C (v 9 0 4) * (quart v) + C (v 9 0 8) * (p8 v) + C (v 9 0 12) * (p12 v) + C (v 9 0 20) * (p20 v) + C (v 9 0 24) * (p24 v) + C (v 9 0 48) * (p48 v) + C (v 9 0 56) * (p56 v)) := by
    change ∑ i ∈ gatePivots [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)], (fun i => C (v 9 0 i) * freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i) i = _
    rw [sum_list [0,1,2,4,8,12,20,24,48,56] (by decide +kernel) (by decide +kernel) (fun i => C (v 9 0 i) * freeRows [(48,8,56),(24,24,48),(12,12,20),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b8_0, b8_1, b8_2, b8_4, b8_8, b8_12, b8_20, b8_24, b8_48, b8_56]
    abel
  exact ⟨out.trans (by unfold output; rfl), b8_2, b8_4, b8_8, b8_12, b8_24, b8_20, b8_48, b8_56⟩
theorem any_realization_exact {V : Reg} (h : GateHistory strictWord V) {p : Pol} (hp : p ∈ V) :
    ∃ v : Params, output v = p ∧ (quad v).natDegree=2 ∧ (quart v).natDegree=4 ∧ (p8 v).natDegree=8 ∧ (p12 v).natDegree=12 ∧ (p24 v).natDegree=24 ∧ (p20 v).natDegree=20 ∧ (p48 v).natDegree=48 ∧ (p56 v).natDegree=56 := by
  obtain ⟨v,hr,he⟩ := word_lifts_to_free h (by decide +kernel) hp
  obtain ⟨ho, hx2, hx4, hx8, hx12, hx24, hx20, hx48, hx56⟩ := free_columns_eq v
  refine ⟨v,ho.symm.trans he, (hx2 ▸ (hr 2 (by decide +kernel)).2.2), (hx4 ▸ (hr 4 (by decide +kernel)).2.2), (hx8 ▸ (hr 8 (by decide +kernel)).2.2), (hx12 ▸ (hr 12 (by decide +kernel)).2.2), (hx24 ▸ (hr 24 (by decide +kernel)).2.2), (hx20 ▸ (hr 20 (by decide +kernel)).2.2), (hx48 ▸ (hr 48 (by decide +kernel)).2.2), (hx56 ▸ (hr 56 (by decide +kernel)).2.2)⟩
#print axioms any_realization_exact
end
end MF25.ChapterSix.HistoryJets.Path38
end
