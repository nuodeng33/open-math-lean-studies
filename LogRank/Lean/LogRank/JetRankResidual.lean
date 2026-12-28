module

public import LogRank.JetRankSquare

/-! Splitting the prefix and subtracting its new projection do not enlarge the coefficient span. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {K I L Y : Type} [Fintype K] [Fintype I]

theorem stack_flat (D : Matrix L K ℝ) (M : Matrix K I ℝ) :
    stack D I *ᵥ flat M = flat (D * M) := by
  classical
  funext ⟨a,i⟩
  simp [stack,mulVec,dotProduct,flat,Fintype.sum_prod_type,ite_mul,Matrix.mul_apply]

theorem listRank_matrix (D : Matrix L K ℝ) (P : Y → Matrix K I ℝ) :
    listRank (fun y => flat (D * P y)) ≤ listRank (fun y => flat (P y)) := by
  simpa only [stack_flat] using listRank_mulVec (stack D I) (fun y => flat (P y))

variable [Fintype Z]

theorem listRank_spread (P : Y → Matrix (Key Z d) I ℝ) :
    listRank (fun y => flat (spread (P y))) ≤ listRank (fun y => flat (P y)) := by
  let f (u : Key Z d × (Key Z d × I)) := ((u.2.1,u.1),u.2.2)
  exact (listRank_reindex f (fun y => flat (cut Z d * P y))).trans
    (listRank_matrix _ _)

theorem listRank_residual [Fintype L] (P : Y → Matrix (Key Z d) I ℝ)
    (D : Matrix L (Key Z d) ℝ) (G : Matrix L L ℝ) (a : Y → ℝ) :
    listRank (fun y => flat (a y • (D * spread (P y) - G * (D * spread (P y))))) ≤
      listRank (fun y => flat (P y)) := by
  have hh (y : Y) : flat (a y • (D * spread (P y) - G * (D * spread (P y)))) =
      a y • flat ((D-G*D) * spread (P y)) := by
    rw [Matrix.sub_mul,Matrix.mul_assoc G]
    rfl
  simp only [hh]
  exact (listRank_smul a _).trans
    ((listRank_matrix (D-G*D) (fun y => spread (P y))).trans (listRank_spread P))

end LogRank.Jet
