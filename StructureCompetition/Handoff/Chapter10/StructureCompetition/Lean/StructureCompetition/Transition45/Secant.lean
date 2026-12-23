module

public import StructureCompetition.Transition45.Eleven

/-! Divide an analytic function difference by the last coordinate using telescoping multilinear terms. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {p : P} {z : P × ℝ} {f : P × ℝ → ℝ}
    {A : FormalMultilinearSeries ℝ (P × ℝ) ℝ}

def flatten (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    P × ℝ →L[ℝ] P × ℝ :=
  (ContinuousLinearMap.fst ℝ P ℝ).prod 0

theorem flatten_apply (z : P × ℝ) : flatten P z = (z.1,0) := rfl

def switchAt (i : Fin (n+1)) (j : Fin n) : P × ℝ →L[ℝ] P × ℝ :=
  if i.succAbove j < i then ContinuousLinearMap.id ℝ _ else flatten P

def spine (z : P × ℝ) (k : ℕ) (j : Fin (n+1)) :=
  if j.val < k then z else flatten P z

def horizontal (A : FormalMultilinearSeries ℝ (P × ℝ) ℝ) (i : Fin (n+1)) :=
  (((A (n+1)).curryMid i) ((0,1) : P × ℝ)).compContinuousLinearMap (switchAt (P := P) i)

def divided (A : FormalMultilinearSeries ℝ (P × ℝ) ℝ) :
    FormalMultilinearSeries ℝ (P × ℝ) ℝ := fun n => ∑ i : Fin (n+1), horizontal A i

theorem switch_apply (i : Fin (n+1)) (j : Fin n) (z : P × ℝ) :
    switchAt i j z = spine z i.val (i.succAbove j) := by
  unfold switchAt spine
  split_ifs <;> first | rfl | omega

theorem spine_before (i : Fin (n+1)) (z : P × ℝ) :
    spine z i.val = i.insertNth (α := fun _ => P × ℝ) (flatten P z) (fun j => switchAt i j z) := by
  rw [Fin.eq_insertNth_iff]
  refine ⟨by simp [spine],funext fun j => ?_⟩
  exact (switch_apply i j z).symm

theorem spine_after (i : Fin (n+1)) (z : P × ℝ) :
    spine z (i.val+1) = i.insertNth (α := fun _ => P × ℝ) z (fun j => switchAt i j z) := by
  rw [Fin.eq_insertNth_iff]
  refine ⟨by simp [spine],funext fun j => ?_⟩
  change spine z _ (i.succAbove j) = _
  rw [switch_apply]
  have := i.succAbove_ne j
  unfold spine
  split_ifs <;> first | rfl | omega

end
end StructureCompetition.Transition45
