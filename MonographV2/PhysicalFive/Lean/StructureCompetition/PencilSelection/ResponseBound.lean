module

public import StructureCompetition.PencilSelection.TrialSpace

/-!
# Uniform linear dependence of the correction on the terminal readout

PAIR-OBSTRUCTION.md (8). A response records its value at zero
and its 65 linear columns. The max norm on this auxiliary product
is compared explicitly with the Euclidean output norm.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

set_option maxRecDepth 2048 in
theorem response_dist (x y : Response) (z : Ambient) :
    dist (applyResponse x z) (applyResponse y z) ≤ (1+65*‖z‖)*dist x y := by
  have h₁ : dist x.1 y.1 ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,Prod.norm_def]
    exact le_max_left _ _
  have h₂ (i : Fin 65) : dist (x.2 i) (y.2 i) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,Prod.norm_def]
    exact (norm_le_pi_norm (x.2-y.2) i).trans (le_max_right _ _)
  have h₃ (i : Fin 65) : dist (z i • x.2 i) (z i • y.2 i) ≤ ‖z‖*dist x y := by
    apply le_trans (dist_smul_pair _ _ _)
    rw [dist_zero_right]
    exact mul_le_mul (PiLp.norm_apply_le z i) (h₂ i) dist_nonneg (norm_nonneg _)
  unfold applyResponse
  refine (dist_add_add_le _ _ _ _).trans ?_
  have hs := (dist_sum_sum_le Finset.univ (fun i => z i • x.2 i)
    (fun i => z i • y.2 i)).trans (Finset.sum_le_sum (fun i _ => h₃ i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  push_cast at hs
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add h₁ hs

theorem response_norm (x : Response) (z : Ambient) :
    ‖applyResponse x z‖ ≤ (1+65*‖z‖)*‖x‖ := by
  have he : applyResponse 0 z = 0 := by simp [applyResponse]
  simpa only [he,dist_zero_right] using response_dist x 0 z

def ComparisonCost (x : TrialSpace) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ y : TrialSpace, ‖response x‖ ≤ c*dist x y ∨
    (Usable (upper y) (lower y) ∧ dist (response x) (response y) ≤ c*dist x y)

def comparisonPrice (x : TrialSpace) := sInf {c | ComparisonCost x c}
def comparisonFactor (x : TrialSpace) := 65*comparisonPrice x

variable {x : TrialSpace} {c d : ℝ}

theorem ComparisonCost.mono (h : ComparisonCost x c) (hd : c ≤ d) : ComparisonCost x d := by
  refine ⟨h.1.trans hd,fun y => ?_⟩
  have he := mul_le_mul_of_nonneg_right hd (dist_nonneg (x := x) (y := y))
  exact (h.2 y).imp (fun hh => hh.trans he) (fun hh => ⟨hh.1,hh.2.trans he⟩)

end
end StructureCompetition.PencilSelection
