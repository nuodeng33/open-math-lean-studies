import PrefixActualLedger
import PrefixGround

open Polynomial Set Filter Topology
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds MultiplicationBudget.KhanBounds MultiplicationBudget.DropUnion
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Matrix.Norms.Elementwise
namespace MF25.PrefixFreedom
noncomputable section

theorem FamilyHistory.compress {A : Set CutMat} {b n h : ℕ} {V : Space ℝ}
    {c : Finset ℝ} (H : FamilyHistory A b n V)
    (hc : ∀ P ∈ A, ∀ W, CutRep W P → CutSmall (generated c) h W) :
    ∃ k ≤ n, History b k V ∧ (k = n → PrefixHistory (generated c) h b n V) := by
  induction H with
  | start => exact ⟨0,le_rfl,.start,fun _ => .start⟩
  | @step n V f g old left right bound cut ih =>
    obtain ⟨k,hk,hist,hpre⟩ := ih
    by_cases hm : f*g ∈ V
    · have he : adjoin V (f*g) = V :=
        le_antisymm (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr hm)) le_sup_left
      rw [he]
      exact ⟨k,by omega,hist,fun hkn => (by omega : False).elim⟩
    · refine ⟨k+1,by omega,.step hist left right bound hm,fun hkn => ?_⟩
      refine .step (hpre (by omega)) left right bound hm ?_
      intro hn
      obtain ⟨P,hP,hrep⟩ := cut hn
      exact hc P hP V hrep

#print axioms FamilyHistory.compress
end
end MF25.PrefixFreedom
