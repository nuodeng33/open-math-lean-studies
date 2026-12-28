import ChamberLift
namespace Perturbed.Chamber
open Perturbed.Five
noncomputable section
def minor3 (a b c:Fin 5→ℝ) (q:Fin 3) : ℝ :=
 det3 (fun i => a (cols q i)) (fun i => b (cols q i)) (fun i => c (cols q i))
def sub4 {A : Type*} (v : Fin 4 → A) (p:Fin 4) : Fin 3 → A :=
 ![![v 0,v 1,v 2],![v 0,v 1,v 3],![v 0,v 2,v 3],![v 1,v 2,v 3]] p
def fourNormal (v:Fin 4 → Fin 5→ℝ) (p:Fin 4) := minor3 (sub4 v p 0) (sub4 v p 1) (sub4 v p 2)
set_option maxHeartbeats 5000000 in
theorem relation0 (v:Fin 4→Fin 5→ℝ) : det3 (sub4 (fourNormal v) 0 0) (sub4 (fourNormal v) 0 1) (sub4 (fourNormal v) 0 2) = 0 := by
  simp [sub4,fourNormal,minor3,det3,cols]
  ring
set_option maxHeartbeats 5000000 in
theorem relation1 (v:Fin 4→Fin 5→ℝ) : det3 (sub4 (fourNormal v) 1 0) (sub4 (fourNormal v) 1 1) (sub4 (fourNormal v) 1 2) = 0 := by
  simp [sub4,fourNormal,minor3,det3,cols]
  ring
set_option maxHeartbeats 5000000 in
theorem relation2 (v:Fin 4→Fin 5→ℝ) : det3 (sub4 (fourNormal v) 2 0) (sub4 (fourNormal v) 2 1) (sub4 (fourNormal v) 2 2) = 0 := by
  simp [sub4,fourNormal,minor3,det3,cols]
  ring
set_option maxHeartbeats 5000000 in
theorem relation3 (v:Fin 4→Fin 5→ℝ) : det3 (sub4 (fourNormal v) 3 0) (sub4 (fourNormal v) 3 1) (sub4 (fourNormal v) 3 2) = 0 := by
  simp [sub4,fourNormal,minor3,det3,cols]
  ring
theorem four_relation (v:Fin 4→Fin 5→ℝ) (p:Fin 4) : det3 (sub4 (fourNormal v) p 0) (sub4 (fourNormal v) p 1) (sub4 (fourNormal v) p 2) = 0 := by
  fin_cases p
  · exact relation0 v
  · exact relation1 v
  · exact relation2 v
  · exact relation3 v
end
end Perturbed.Chamber
