import EllipticGatePick
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I F : Type} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℂ F]

abbrev Block (I F : Type) := PiLp 2 (fun _ : I => F)
def off (i : I) : Set (Block I F) := {x | x i = 0}

omit [NormedSpace ℂ F] in
theorem exact_off (i : I) (x : Block I F) :
    strategyErr off i x = ‖x i‖ := by
  classical
  rw [strategyErr_eq_infDist_S]
  apply le_antisymm
  · let y : Block I F := WithLp.toLp 2 (fun j => if j = i then 0 else x j)
    have hy : y ∈ off i := by simp [off,y]
    apply (Metric.infDist_le_dist_of_mem hy).trans
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.dist_sq_eq_of_L2,Finset.sum_eq_single i]
    · simp [y]
    · intro j _ hj
      simp [y,hj]
    · simp
  · refine (Metric.le_infDist (show (off i : Set (Block I F)).Nonempty from ⟨0,rfl⟩)).mpr ?_
    intro y hy
    apply le_of_sq_le_sq _ dist_nonneg
    have h : y i = 0 := hy
    rw [PiLp.dist_sq_eq_of_L2]
    have h' := Finset.single_le_sum
      (s := Finset.univ) (f := fun j => dist (x j) (y j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [h] using h'

end EllipticGate
