module

public import StructureCompetition.Intrinsic.WeightGraph

/-! The marked motion and its final map have continuous semialgebraic graphs. -/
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

lemma down_embed : IsEmbedding (downstairs d.b M) := d.embedding.comp IsEmbedding.subtypeVal

lemma continuous_turn : Continuous (fun p : I × M => d.turn p.1 p.2) := by
  apply d.down_embed.isInducing.continuous_iff.mpr
  have eq : downstairs d.b M ∘ (fun p : I × M => d.turn p.1 p.2) =
      fun p => d.moved p.1 p.2 := funext fun _ => d.turn_eq _ _
  rw [eq]
  have hc : Continuous (clock (downstairs d.b M)) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk
      (d.down_embed.continuous.comp continuous_snd)
  apply continuous_pi
  intro i
  exact ((poly_continuous (weight_poly d.good i)).comp hc).div
    ((poly_continuous (mass_poly d.good)).comp hc) (fun p => (d.positive_mass p.1 p.2).ne')

lemma trace_turn (hs : Semi (fun z => z ∈ range (downstairs d.b M))) :
    Trace (clock (downstairs d.b M)) (downstairs d.b M)
      (fun p : I × M => d.turn p.1 p.2) := by
  refine Trace.of_relation d.continuous_turn (semi_clock hs) (motion_relation d.good) ?_
  rintro ⟨t,x⟩ y
  change (∀ i, weight d.good t (d.b x.val) i = y i * mass d.good t (d.b x.val)) ↔
    d.b (d.turn t x).val = y
  rw [d.turn_eq]
  have hp := (d.positive_mass t x).ne'
  exact ⟨fun h => funext (fun i => (div_eq_iff hp).mpr (h i)),
    fun eq i => (div_eq_iff hp).mp (congrFun eq i)⟩

lemma trace_last (hs : Semi (fun z => z ∈ range (downstairs d.b M))) :
    Trace (downstairs d.b M) (downstairs d.b M) (d.turn 1) := by
  have ins : Trace (downstairs d.b M) (clock (downstairs d.b M)) (fun x => ((1:I),x)) :=
    Trace.of_poly (continuous_const.prodMk continuous_id) hs
      ((PMap.const (1:ℝ)).prod PMap.id) (fun _ => rfl)
  exact (d.trace_turn hs).comp ins (clock_injective d.down_embed.injective)

end BalancedChart

end
end StructureCompetition.Intrinsic
