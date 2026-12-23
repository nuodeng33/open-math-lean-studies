module

public import StructureCompetition.Intrinsic.AxisCosts

/-! In the maximum norm one corner sits at distance one from both coordinate axes. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Axes
open Metric
variable {X : Type} [NormedAddCommGroup X] [ProperSpace X] {A : J → Set X} {d : ℝ}

def maxAxes (i : J) : Set (J → ℝ) := {x | x i = 0}

lemma max_lower (i : J) (y : J → ℝ) (hy : y ∈ maxAxes i) :
    1 ≤ dist (fun _ : J => (1:ℝ)) y := by
  have h := dist_le_pi_dist (fun _ : J => (1:ℝ)) y i
  change y i = 0 at hy
  simpa only [hy,dist_zero_right,norm_one] using h

lemma max_unit : (fun _ : J => (1:ℝ)) ∈ sphere (0 : J → ℝ) 1 := by
  rw [mem_sphere]
  exact le_antisymm ((dist_pi_le_iff zero_le_one).mpr fun _ => by simp)
    (max_lower 0 0 rfl)

theorem maximum :
    W maxAxes (sphere 0 1) 1 = 1 ∧ W_inf maxAxes (sphere 0 1) = 1 ∧
      Gamma maxAxes (sphere 0 1) = 0 := by
  obtain ⟨one,ad,gap⟩ := costs (A := maxAxes) (d := 1) (fun _ => rfl)
    (fun i => ⟨_,max_unit,max_lower i⟩)
    (fun x hx => ⟨0,0,rfl,(mem_sphere.mp hx).le⟩)
    ⟨_,max_unit,max_lower⟩
  exact ⟨one,ad,gap.trans (sub_self _)⟩

end Axes

end
end StructureCompetition.Intrinsic
