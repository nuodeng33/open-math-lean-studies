import ProfilesCone
import Mathlib.Topology.Order.IntermediateValue

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

omit [Fintype I] in
theorem point_cont (S : U → Set I) (u : U) (z : I → ℝ) :
    Continuous (point S u z) := by
  unfold point
  apply Continuous.subtype_mk
  apply continuous_const.prodMk
  apply continuous_pi
  intro i
  by_cases g : i ∈ S u
  · simp only [ite_eq_left g]
    exact ((continuous_const.sub continuous_id).mul continuous_const).add continuous_id
  · simp only [ite_eq_right g]
    exact continuous_const

abbrev Island (S : U → Set I) := ConnectedComponents (stableCore (out S))
abbrev span (S : U → Set I) (c : Island S) :=
  out S '' stableComponentSet (out S) c

theorem at_one (g : full S u) : point S u 0 1 ∈ stableCore (out S) :=
  supported g _ rfl (positive_point S u (fun _ => le_rfl) ⟨zero_lt_one,le_rfl⟩)

def island (g : full S u) : Island S := ConnectedComponents.mk ⟨_,at_one g⟩

def track (g : full S u) (nz : ∀ i, 0 ≤ z i)
    (t : Set.Ioc (0:ℝ) 1) : stableCore (out S) :=
  ⟨point S u z t.val,supported g _ rfl (positive_point S u nz t.property)⟩

theorem track_cont (g : full S u) (nz : ∀ i, 0 ≤ z i) :
    Continuous (track g nz) :=
  ((point_cont S u z).comp continuous_subtypeVal).subtype_mk _

end Profiles
