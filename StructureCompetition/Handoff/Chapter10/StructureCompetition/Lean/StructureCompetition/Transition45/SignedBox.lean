module

public import StructureCompetition.Transition45.RegularNear

/-! Each of the sixteen strict sign regions contains an open convex subset at every radius. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

open Metric

def sector (σ : Signs) (r : ℝ) := ball (0:Shape) r ∩ {x | chamber σ x}
def signPoint (σ : Signs) (r : ℝ) : Shape := fun i => if σ i then r/2 else -(r/2)

theorem sector_open (σ : Signs) (r : ℝ) : IsOpen (sector σ r) :=
  isOpen_ball.inter (chamber_open _)

theorem sector_convex (σ : Signs) (r : ℝ) : Convex ℝ (sector σ r) :=
  (convex_ball _ _).inter (chamber_convex _)

theorem sign_mem (σ : Signs) {r : ℝ} (h : 0 < r) : signPoint σ r ∈ sector σ r := by
  constructor
  · have he : signPoint σ r ∈ closedBall (0:Shape) (r/2) := by
      rw [mem_closedBall,dist_pi_le_iff (half_pos h).le]
      intro i
      simp only [signPoint,Real.dist_eq,Pi.zero_apply,sub_zero]
      split <;> simp [abs_of_pos (half_pos h)]
    exact closedBall_subset_ball (half_lt_self h) he
  intro i
  unfold signPoint
  split <;> linarith

theorem sector_nonempty (σ : Signs) {r : ℝ} (h : 0 < r) : (sector σ r).Nonempty :=
  ⟨_,sign_mem σ h⟩

theorem sector_disjoint {σ τ : Signs} (h : σ ≠ τ) (r : ℝ) :
    Disjoint (sector σ r) (sector τ r) := by
  refine Set.disjoint_left.mpr fun z a b => h ?_
  funext i
  have h₁ := (show chamber σ z from a.2).positive i
  have h₂ := (show chamber τ z from b.2).positive i
  exact Bool.eq_iff_iff.mpr (h₁.symm.trans h₂)

theorem sector_boundary (σ : Signs) {r : ℝ} (h : 0 < r) : (0:Shape) ∈ closure (sector σ r) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let R := min r ε
  obtain ⟨small,side⟩ := sign_mem σ (lt_min h he)
  refine ⟨_,⟨ball_subset_ball (min_le_left _ _) small,side⟩,?_⟩
  rw [dist_comm]
  exact lt_of_lt_of_le small (min_le_right _ _)

end
end StructureCompetition.Transition45
