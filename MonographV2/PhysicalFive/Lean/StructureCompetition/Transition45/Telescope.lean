module

public import StructureCompetition.Transition45.Secant

/-! Replacing one input at a time removes exactly one vertical factor. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {p : P} {z : P × ℝ} {f : P × ℝ → ℝ}
    {A : FormalMultilinearSeries ℝ (P × ℝ) ℝ}

theorem horizontal_eval (i : Fin (n+1)) (z : P × ℝ) :
    z.2 * horizontal A i (fun _ => z) =
      A (n+1) (spine z (i.val+1)) - A (n+1) (spine z i.val) := by
  rw [spine_before,spine_after i]
  have sub : z - flatten P z = z.2 • ((0,1) : P × ℝ) := by
    ext <;> simp [flatten_apply]
  let m := fun j => switchAt i j z
  let L := (A (n+1)).curryMid i
  change z.2 * L (0,1) m = L z m - L (flatten P z) m
  rw [← sub_apply,←map_sub,sub,map_smul]
  rfl

theorem telescoping (A : FormalMultilinearSeries ℝ (P × ℝ) ℝ) (n : ℕ) (z : P × ℝ) :
    z.2 * divided A n (fun _ => z) =
      A (n+1) (fun _ => z) - A (n+1) (fun _ => flatten P z) := by
  let g := fun i => A (n+1) (spine z i)
  have low : spine (n := n) z 0 = fun _ => flatten P z := by funext j;simp [spine]
  have high : spine (n := n) z (n+1) = fun _ => z := by
    funext j
    exact ite_eq_left j.isLt
  rw [divided,sum_apply,Finset.mul_sum]
  simp_rw [horizontal_eval]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1)-g i),Finset.sum_range_sub]
  unfold g
  rw [high,low]

end
end StructureCompetition.Transition45
