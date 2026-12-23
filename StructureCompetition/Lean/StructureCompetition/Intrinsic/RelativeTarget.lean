module

public import StructureCompetition.Intrinsic.Height

/-! Open restrictions, the robust locus and maximality relative to a specified target. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Relative

variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]

def OpenRestriction (f : P → Y) (L : Set Y) (M : Set P) :=
  ∀ x ∈ M, ∀ U ∈ 𝓝 x, f '' (U ∩ M) ∈ 𝓝[L] (f x)

def OpenAt (f : P → Y) (L : Set Y) :=
  {x | ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝[L] (f x)}

def Robust (f : P → Y) (L : Set Y) := interior (OpenAt f L)

def Largest (f : P → Y) (L : Set Y) (M : Set P) :=
  OpenRestriction f L M ∧ ∀ S, OpenRestriction f L S → S ⊆ M

end Relative

end
end StructureCompetition.Intrinsic
