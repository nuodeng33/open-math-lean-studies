module

public import StructureCompetition.Intrinsic.EuclideanAxes

/-! The same coordinate axes have exact gaps in the Euclidean and maximum norms. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Axes
open Metric
variable {X : Type} [NormedAddCommGroup X] [ProperSpace X] {A : J → Set X} {d : ℝ}

theorem same_lines (i : J) :
    (fun x : Plane => fun j : J => x j) '' euclideanAxes i = maxAxes i := by
  ext x
  exact ⟨fun ⟨y,hy,h⟩ => by rw [← h];exact hy,fun hx => ⟨WithLp.toLp 2 x,hx,rfl⟩⟩

theorem two_norms :
    (∀ i, (fun x : Plane => fun j : J => x j) '' euclideanAxes i = maxAxes i) ∧
      Gamma euclideanAxes (sphere 0 1) = 1-1/Real.sqrt 2 ∧
      0 < Gamma euclideanAxes (sphere 0 1) ∧ Gamma maxAxes (sphere 0 1) = 0 := by
  refine ⟨same_lines,euclidean.2.2,?_,maximum.2.2⟩
  rw [euclidean.2.2]
  change 0 < 1-radius
  nlinarith [radius_sq]

end Axes

end
end StructureCompetition.Intrinsic
