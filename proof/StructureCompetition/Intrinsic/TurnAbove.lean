module

public import StructureCompetition.Intrinsic.Compatible

/-! Lift the marked motion at fixed height and record the final section at height one. -/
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

def top (d : BalancedChart e M R V) (h : d.Compatible c k)
    (w : Region d.b c k M S A) (x : M) : A :=
  w.put (d.turn 1 x) 1 ⟨(h x).1,Or.inl one_pos⟩

def turnUp (d : BalancedChart e M R V) (h : d.Compatible c k)
    (w : Region d.b c k M S A) (hs : d.Preserves S) (z : I × A) : A :=
  let x := w.project z.2
  w.put (d.turn z.1 x) (c.height k z.2.val)
    ⟨(h x).2 z.1 (w.allowed z.2).1,(w.allowed z.2).2.imp_right (hs z.1 x)⟩

lemma top_graph :
    Trace (downstairs d.b M) (upstairs d.b c k A) (d.top h w) := by
  have poly : PMap (fun x : V → ℝ => (x,(1:ℝ))) :=
    PMap.id.prod (IsPoly.const 1).as_map
  exact (d.trace_last w.lower).polynomial w.down_embedding.continuous w.up_embedding
    poly (fun _ => rfl)

lemma turnUp_zero (z : A) : d.turnUp h w hs (0,z) = z := by
  apply w.ext
  · exact d.turn_zero (w.project z)
  rfl

lemma turnUp_graph : Trace (clock (upstairs d.b c k A)) (upstairs d.b c k A)
    (d.turnUp h w hs) := by
  let a := upstairs d.b c k A
  let b := downstairs d.b M

  have cp : Trace (clock a) (clock b) (fun z => (z.1,w.project z.2)) :=
    Trace.of_poly (continuous_fst.prodMk (w.continuous_project.comp continuous_snd))
      (semi_clock w.upper) (PMap.fst.prod (PMap.fst.comp PMap.snd)) (fun _ => rfl)
  have ht := (d.trace_turn w.lower).comp cp (clock_injective w.down_embedding.injective)
  have hyp : Trace (clock a) (id : ℝ → ℝ) (fun z => c.height k z.2.val) :=
    Trace.of_poly ((c.continuous_height k).comp (continuous_subtypeVal.comp continuous_snd))
      (semi_clock w.upper) (PMap.snd.comp PMap.snd) (fun _ => rfl)
  have pair := ht.pair hyp (clock_injective w.up_embedding.injective)
  exact pair.polynomial (w.down_embedding.continuous.prodMap continuous_id)
    w.up_embedding PMap.id (fun _ => rfl)

end BalancedChart

end
end StructureCompetition.Intrinsic
