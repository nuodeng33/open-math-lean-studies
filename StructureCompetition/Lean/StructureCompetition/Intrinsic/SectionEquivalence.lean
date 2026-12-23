module

public import StructureCompetition.Intrinsic.SlideMotion

/-! The full preimage is semialgebraically homotopy equivalent to its base by the zero section. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Geometric
open RealProjection SemiGeometry
variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {c : HeightRule P ι} {k : ℕ} {e : P → E} {M R : Set P} {A : Set (c.space k)}

namespace Region

variable [FiniteDimensional ℝ E]

theorem section_equivalence (w : Region e c k M R A)
    (g : M → A) (hg : Trace (downstairs e M) (upstairs e c k A) g)
    (sec : ∀ x, w.project (g x) = x) :
    Equivalence (upstairs e c k A) (downstairs e M) w.project := by
  refine ⟨w.projection,g,hg,?_,?_⟩
  · exact w.slide_motion (Trace.identity w.upper) (hg.comp w.projection w.down_embedding.injective)
      (fun z => (sec (w.project z)).symm)
  rw [show w.project ∘ g = id from funext sec]
  exact Motion.stationary w.lower

theorem full_equivalence (w : Region e c k M M A) :
    Equivalence (upstairs e c k A) (downstairs e M) w.project := by
  let g : M → A := fun x => w.put x 0 ⟨c.vertical_zero k _,Or.inr x.property⟩
  have cg : Continuous g :=
    ((c.continuous_base k).comp continuous_subtypeVal).subtype_mk _
  have poly : PMap (fun x : E => (x,(0:ℝ))) := PMap.id.prod (IsPoly.const 0).as_map
  have hg : Trace (downstairs e M) (upstairs e c k A) g :=
    Trace.of_poly cg w.lower poly (fun _ => rfl)
  exact w.section_equivalence g hg (fun _ => rfl)

end Region

end Geometric

end
end StructureCompetition.Intrinsic
