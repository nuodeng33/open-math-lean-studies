module

public import StructureCompetition.ProjectionBands.BaryClosed
public import StructureCompetition.ProjectionBands.BaryLift
public import StructureCompetition.ProjectionBands.BaryInject

/-! Barycentric subdivision, including the empty complex. The largest
subdivision label records the exact support of the realized point. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

open Bary

def subdivide_complex (K : Set (V → ℝ)) (simplex : ∀ x ∈ K, normalized x)
    (faces : ∀ x ∈ K, ∀ y, normalized y → support y ⊆ support x → y ∈ K) : Subdivision K where
  L := carrier K
  closed := Bary.closed K
  definable := Bary.definable K
  simplex := fun _ hl => hl.1
  chain := fun _ hl => hl.2.1
  faces := fun _ hl => downward hl
  g := realize
  continuous := realize.continuous_of_finiteDimensional
  poly := PMap.linear realize
  bijOn := by
    refine ⟨?_,Bary.injective K,onto K simplex⟩
    intro l hl
    obtain ⟨σ,top⟩ := top_label hl
    obtain ⟨_,x,hx,sub⟩ := hl.2.2 σ top.1
    refine faces x hx _ (image_normal hl) ?_
    rwa [image_support hl top]
  greatest := by
    intro l hl
    obtain ⟨σ,top⟩ := top_label hl
    exact ⟨σ,top,image_support hl top⟩

end
end StructureCompetition.ProjectionBands
