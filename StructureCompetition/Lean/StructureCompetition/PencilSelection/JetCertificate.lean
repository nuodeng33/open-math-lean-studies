module

public import StructureCompetition.PencilSelection.JetRowCheck
public import StructureCompetition.PencilSelection.JetNumbers

/-!
# The 43-dimensional dyadic certificate interpreted over the reals

ONE-DIRECTION.md §1. The three inequalities are established without
assuming invertibility of either matrix. All integer coordinates and
weights were checked by reduction in the kernel.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure SeedSystem (p : SeedVector) (B : SeedVector →ₗ[ℝ] SeedVector)
    (F : SeedVector → SeedVector) : Prop where
  bound : ∀ z, ‖B z‖ ≤ 2^32*‖z‖
  small : ‖B (F p)‖ ≤ 1/2^160
  error : ∀ x ∈ jetBox p, ∀ y ∈ jetBox p,
    ‖B (F x)-B (F y)-(x-y)‖ ≤ (1/4)*‖x-y‖

variable {W : ℕ → List ℤ} {s : List ℤ}

theorem checked_row {w : List ℤ} {j : ℕ} (h : checkRow s w j = true) :
    (w.length = 43 ∧ safeWeights w) ∧ checkJet (jetDot w (jetY (jetParam s))) j = true := by
  simpa only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,safeWeights] using h

theorem certify_seed (hs : seedGood s)
    (hw : checkCount (fun i => checkRow s (W i) i) 43 = true) :
    SeedSystem (seedPoint s) (seedMultiplier W) seedMap := by
  have hc (i : Fin 43) := checked_row ((checkCount_spec _ _).mp hw i.val i.isLt)
  let u := fun i : Fin 43 => jetDot (W i.val) (jetY (jetParam s))
  have he (i : Fin 43) : CheckedJet (u i) i := jet_checked (hc i).2
  have hm (i : Fin 43) : JetModels (seedPoint s) (u i)
      (fun z => seedMultiplier W (seedMap z) i) :=
    multiplier_model hs (hc i).1.1 (hc i).1.2
  refine ⟨multiplier_bound (fun i => (hc i).1),?_,?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs,(hm i).center]
    exact (he i).small
  intro x hx y hy
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  exact (he i).error (hm i) hx hy

abbrev seedCenter := seedPoint jetSeed
abbrev seedInverse := seedMultiplier jetWeights

theorem certified_system : SeedSystem seedCenter seedInverse seedMap :=
  certify_seed jetSeed_ok jetMatrix_ok

end
end StructureCompetition.PencilSelection
