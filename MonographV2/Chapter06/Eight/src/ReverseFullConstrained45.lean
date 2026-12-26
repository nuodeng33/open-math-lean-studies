import ReverseSumList
import GateTailTools
import StrictPaths4
namespace MF25.ChapterSix.HistoryJets.Tilt45
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem free_columns_eq (v : Params) {V : Reg} (hv : represents V (gatePivots strictWord) (freeRows strictWord v)) : freeOutput strictWord v = output v ∧ freeRows strictWord v 2 = (quad v) ∧ freeRows strictWord v 4 = (quart v) ∧ freeRows strictWord v 8 = (p8 v) ∧ freeRows strictWord v 12 = (p12 v) ∧ freeRows strictWord v 24 = (p24 v) ∧ freeRows strictWord v 14 = (p14 v) ∧ freeRows strictWord v 28 = (p28 v) ∧ freeRows strictWord v 56 = (p56 v) := by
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
    unfold p8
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
    unfold p12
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
    unfold p24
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
  have b6_14 : freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 14 = (p14 v) := by
    have q8 : represents V (gatePivots [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) := hv
    have q7 : represents V (gatePivots [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) := MF25.ChapterSix.InverseNine.tail_rep q8 (by decide +kernel)
    have q6 : represents V (gatePivots [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) := MF25.ChapterSix.InverseNine.tail_rep q7 (by decide +kernel)
    have q5 : represents V (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) := MF25.ChapterSix.InverseNine.tail_rep q6 (by decide +kernel)
    have pr := q5
    let L : Pol := head (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 6 0)
    have dL : L.natDegree=12 := head_at pr (by decide +kernel) (by decide) _
    have dU : (freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 14).natDegree=14 := (q6 14 (by decide +kernel)).2.2
    have dR4 : (quart v).natDegree=4 := b5_4 ▸ (pr 4 (by decide +kernel)).2.2
    let d4 : ℝ := v 6 1 4 - (v 5 0 4 + v 5 1 4 - v 6 0 4 + (v 5 0 8 * v 5 1 8 - v 6 0 8 * (v 5 0 8 + v 5 1 8 - v 6 0 8)))
    have dR8 : (p8 v).natDegree=8 := b5_8 ▸ (pr 8 (by decide +kernel)).2.2
    let d8 : ℝ := v 6 1 8 - (v 5 0 8 + v 5 1 8 - v 6 0 8)
    have e : freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 14 = L * (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 + combination (gatePivots [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 12 (v 6 1)) - freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 := MF25.ChapterSix.InverseNine.raw_drop 12 12 14 [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (by decide)
    let M : Pol := C (v 6 1 0) * (1 : Pol) + C (v 6 1 1) * (X : Pol) + C (v 6 1 2) * (quad v) + C (v 5 0 4 + v 5 1 4 - v 6 0 4 + (v 5 0 8 * v 5 1 8 - v 6 0 8 * (v 5 0 8 + v 5 1 8 - v 6 0 8))) * (quart v) + C (v 5 0 8 + v 5 1 8 - v 6 0 8) * (p8 v)
    have eW : p14 v = L*(freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12+M)-freeRows [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 := by
      unfold L head; rw [s6_0,b5_12,b5_24]
      unfold p14 M
      rfl
    have diff : freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 14 - (p14 v) = L * (C d4 * (quart v) + C d8 * (p8 v)) := by
      rw [e,eW,MF25.ChapterSix.InverseNine.diff_factors]
      congr 1
      rw [s6_1]
      dsimp only [M,d4,d8]
      simp only [map_sub, map_add, map_mul]
      ring
    have forced := MF25.ChapterSix.InverseNine.high_two (i:=4) (j:=8) (a:=12) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) dR4 dR8 dL dU.le (capp14 v) diff
    exact forced.2.2
  have b6_0 : freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=12) (b:=12) (z:=14) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b5_0
  have b6_1 : freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=12) (b:=12) (z:=14) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b5_1
  have b6_2 : freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=12) (b:=12) (z:=14) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b5_2
  have b6_4 : freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=12) (b:=12) (z:=14) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b5_4
  have b6_8 : freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=12) (b:=12) (z:=14) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b5_8
  have b6_12 : freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=12) (b:=12) (z:=14) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b5_12
  have b6_24 : freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=12) (b:=12) (z:=14) [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b5_24
  have s7_0 : combination (gatePivots [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 14 (v 7 0) = (C (v 7 0 0) * (1 : Pol) + C (v 7 0 1) * (X : Pol) + C (v 7 0 2) * (quad v) + C (v 7 0 4) * (quart v) + C (v 7 0 8) * (p8 v) + C (v 7 0 12) * (p12 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 0 i) * freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_8, b6_12]
    abel
  have s7_1 : combination (gatePivots [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 14 (v 7 1) = (C (v 7 1 0) * (1 : Pol) + C (v 7 1 1) * (X : Pol) + C (v 7 1 2) * (quad v) + C (v 7 1 4) * (quart v) + C (v 7 1 8) * (p8 v) + C (v 7 1 12) * (p12 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12] (by decide +kernel) (by decide +kernel) (fun i => C (v 7 1 i) * freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b6_0, b6_1, b6_2, b6_4, b6_8, b6_12]
    abel
  have b7_28 : freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 28 = (p28 v) := by
    rw [new_row]
    change (freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 14 + combination (gatePivots [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 14 (v 7 0)) * (freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 14 + combination (gatePivots [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 14 (v 7 1)) = (p28 v)
    rw [s7_0, s7_1, b6_14]
    unfold p28
    rfl
  have b7_0 : freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=14) (b:=14) (z:=28) [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b6_0
  have b7_1 : freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=14) (b:=14) (z:=28) [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b6_1
  have b7_2 : freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=14) (b:=14) (z:=28) [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b6_2
  have b7_4 : freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=14) (b:=14) (z:=28) [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b6_4
  have b7_8 : freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=14) (b:=14) (z:=28) [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b6_8
  have b7_12 : freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=14) (b:=14) (z:=28) [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b6_12
  have b7_14 : freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 14 = (p14 v) := (old_row (a:=14) (b:=14) (z:=28) [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=14) (by decide)).trans b6_14
  have b7_24 : freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=14) (b:=14) (z:=28) [(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b6_24
  have s8_0 : combination (gatePivots [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 28 (v 8 0) = (C (v 8 0 0) * (1 : Pol) + C (v 8 0 1) * (X : Pol) + C (v 8 0 2) * (quad v) + C (v 8 0 4) * (quart v) + C (v 8 0 8) * (p8 v) + C (v 8 0 12) * (p12 v) + C (v 8 0 14) * (p14 v) + C (v 8 0 24) * (p24 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12,14,24] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 0 i) * freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_8, b7_12, b7_14, b7_24]
    abel
  have s8_1 : combination (gatePivots [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 28 (v 8 1) = (C (v 8 1 0) * (1 : Pol) + C (v 8 1 1) * (X : Pol) + C (v 8 1 2) * (quad v) + C (v 8 1 4) * (quart v) + C (v 8 1 8) * (p8 v) + C (v 8 1 12) * (p12 v) + C (v 8 1 14) * (p14 v) + C (v 8 1 24) * (p24 v)) := by
    unfold combination
    rw [sum_list [0,1,2,4,8,12,14,24] (by decide +kernel) (by decide +kernel) (fun i => C (v 8 1 i) * freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b7_0, b7_1, b7_2, b7_4, b7_8, b7_12, b7_14, b7_24]
    abel
  have b8_56 : freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 56 = (p56 v) := by
    rw [new_row]
    change (freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 28 + combination (gatePivots [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 28 (v 8 0)) * (freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 28 + combination (gatePivots [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]) (freeRows [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v) 28 (v 8 1)) = (p56 v)
    rw [s8_0, s8_1, b7_28]
    unfold p56
    rfl
  have b8_0 : freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 0 = (1 : Pol) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=0) (by decide)).trans b7_0
  have b8_1 : freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 1 = (X : Pol) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=1) (by decide)).trans b7_1
  have b8_2 : freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 2 = (quad v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=2) (by decide)).trans b7_2
  have b8_4 : freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 4 = (quart v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=4) (by decide)).trans b7_4
  have b8_8 : freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 8 = (p8 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=8) (by decide)).trans b7_8
  have b8_12 : freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 12 = (p12 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=12) (by decide)).trans b7_12
  have b8_14 : freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 14 = (p14 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=14) (by decide)).trans b7_14
  have b8_24 : freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 24 = (p24 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=24) (by decide)).trans b7_24
  have b8_28 : freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v 28 = (p28 v) := (old_row (a:=28) (b:=28) (z:=56) [(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v (i:=28) (by decide)).trans b7_28
  have out : freeOutput strictWord v = (C (v 9 0 0) * (1 : Pol) + C (v 9 0 1) * (X : Pol) + C (v 9 0 2) * (quad v) + C (v 9 0 4) * (quart v) + C (v 9 0 8) * (p8 v) + C (v 9 0 12) * (p12 v) + C (v 9 0 14) * (p14 v) + C (v 9 0 24) * (p24 v) + C (v 9 0 28) * (p28 v) + C (v 9 0 56) * (p56 v)) := by
    change ∑ i ∈ gatePivots [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)], (fun i => C (v 9 0 i) * freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i) i = _
    rw [sum_list [0,1,2,4,8,12,14,24,28,56] (by decide +kernel) (by decide +kernel) (fun i => C (v 9 0 i) * freeRows [(28,28,56),(14,14,28),(12,12,14),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] v i)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b8_0, b8_1, b8_2, b8_4, b8_8, b8_12, b8_14, b8_24, b8_28, b8_56]
    abel
  exact ⟨out.trans (by unfold output; rfl), b8_2, b8_4, b8_8, b8_12, b8_24, b8_14, b8_28, b8_56⟩
theorem any_realization_exact {V : Reg} (h : GateHistory strictWord V) {p : Pol} (hp : p ∈ V) :
    ∃ v : Params, output v = p ∧ (quad v).natDegree=2 ∧ (quart v).natDegree=4 ∧ (p8 v).natDegree=8 ∧ (p12 v).natDegree=12 ∧ (p24 v).natDegree=24 ∧ (p14 v).natDegree=14 ∧ (p28 v).natDegree=28 ∧ (p56 v).natDegree=56 := by
  obtain ⟨v,hr,he⟩ := word_lifts_to_free h (by decide +kernel) hp
  obtain ⟨ho, hx2, hx4, hx8, hx12, hx24, hx14, hx28, hx56⟩ := free_columns_eq v hr
  refine ⟨v,ho.symm.trans he, (hx2 ▸ (hr 2 (by decide +kernel)).2.2), (hx4 ▸ (hr 4 (by decide +kernel)).2.2), (hx8 ▸ (hr 8 (by decide +kernel)).2.2), (hx12 ▸ (hr 12 (by decide +kernel)).2.2), (hx24 ▸ (hr 24 (by decide +kernel)).2.2), (hx14 ▸ (hr 14 (by decide +kernel)).2.2), (hx28 ▸ (hr 28 (by decide +kernel)).2.2), (hx56 ▸ (hr 56 (by decide +kernel)).2.2)⟩
#print axioms any_realization_exact
end
end MF25.ChapterSix.HistoryJets.Tilt45
