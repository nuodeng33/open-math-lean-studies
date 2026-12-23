module

public import StructureCompetition.Intrinsic.TurnAbove

/-! The same inverse and two homotopies work for each preserved zero-height marking. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace BalancedChart
open Marked RealProjection SemiGeometry Geometric
open scoped Classical
variable {P E V : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype V] [PartialOrder V] {e : P → E} {M R : Set P} (d : BalancedChart e M R V)

variable {ι : Type} {c : HeightRule P ι} {k : ℕ} {S : Set P} {A : Set (c.space k)}
  (h : d.Compatible c k) (w : Region d.b c k M S A) (hs : d.Preserves S)

include h hs

theorem region_equivalence :
    Geometric.Equivalence (upstairs d.b c k A) (downstairs d.b M) w.project := by
  have inv := d.top_graph h w
  refine ⟨w.projection,d.top h w,inv,?_,?_⟩
  · let a := upstairs d.b c k A
    let u : A → A := fun x => d.turnUp h w hs (1,x)
    have tr := d.turnUp_graph h w hs
    have ins : Trace a (clock a) (fun x => ((1:I),x)) :=
      Trace.of_poly (continuous_const.prodMk continuous_id) w.upper
        ((PMap.const (1:ℝ)).prod PMap.id) (fun _ => rfl)
    have hu : Trace a a u := tr.comp ins (clock_injective w.up_embedding.injective)
    have hv := inv.comp w.projection w.down_embedding.injective
    have first : Motion a a id u := ⟨_,tr,d.turnUp_zero h w hs,fun _ => rfl⟩
    have last := w.slide_motion hu hv (fun _ => rfl)
    exact Motion.join w.up_embedding.injective continuous_id hu.cont hv.cont first last
  exact ⟨_,d.trace_turn w.lower,d.turn_zero,fun _ => rfl⟩

end BalancedChart

end
end StructureCompetition.Intrinsic
