module

public import StructureCompetition.Intrinsic.ChangeTrace
public import StructureCompetition.Intrinsic.TurnEquivalence

/-! The homotopy equivalence is semialgebraic in the original coordinates too. -/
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

variable [FiniteDimensional ℝ E] {ι : Type} {c : HeightRule P ι} {k : ℕ}
  {A : Set (c.space k)} {S : Set P} (w : Region d.b c k M S A)

omit [FiniteDimensional ℝ E] in
lemma coordinate_eq (x : P) (z : E) : (d.b x,z) ∈ Diagram e d.b ↔ e x = z := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨a,b⟩ := Prod.mk.inj hy
    exact (congrArg e (d.embedding.injective a).symm).trans b
  exact fun h => ⟨x,Prod.ext rfl h⟩

omit [FiniteDimensional ℝ E] in
include w in
lemma lower_switch : Trace (downstairs d.b M) (downstairs e M) id :=
  Trace.of_relation continuous_id w.lower d.graph fun x y => d.coordinate_eq x.val y

omit [FiniteDimensional ℝ E] in
include w in
lemma upper_switch : Trace (upstairs d.b c k A) (upstairs e c k A) id := by
  let W := ((V → ℝ) × ℝ) × E × ℝ
  have hx : PMap (fun z : W => z.1.1) := PMap.fst.comp PMap.fst
  have hy : PMap (fun z : W => z.2.1) := PMap.fst.comp PMap.snd
  have hs : IsPoly (fun z : W => z.1.2) := (PMap.snd.comp PMap.fst).scalar
  have ht : IsPoly (fun z : W => z.2.2) := (PMap.snd.comp PMap.snd).scalar
  refine Trace.of_relation continuous_id w.upper
    ((d.graph.preimage (hx.prod hy)).and (hs.eq ht)) ?_
  rintro z ⟨y,t⟩
  change ((d.b (c.project k z.val),y) ∈ Diagram e d.b ∧ c.height k z.val = t) ↔
    (e (c.project k z.val),c.height k z.val) = (y,t)
  rw [d.coordinate_eq,Prod.mk.injEq]

lemma switch_equivalence (he : IsEmbedding e)
    (h : Geometric.Equivalence (upstairs d.b c k A) (downstairs d.b M) w.project) :
    EquivOver e c k M S A := by
  have lo := d.lower_switch w
  have hi := d.upper_switch w
  have u : Region e c k M S A := ⟨he,lo.flip.domain,hi.flip.domain,w.criterion⟩
  exact ⟨u,h.switch w.up_embedding.injective w.down_embedding.injective hi lo⟩

end BalancedChart

end
end StructureCompetition.Intrinsic
