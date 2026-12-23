module

public import StructureCompetition.Intrinsic.Average

/-! An explicit semialgebraic homotopy between maps with the same base projection. -/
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

def mix (p : ℝ × (E × ℝ) × E × ℝ) :=
  (p.2.1.1,average p.1 p.2.1.2 p.2.2.2)

theorem mix_poly : PMap (mix (E := E)) := by
  let W := ℝ × (E × ℝ) × E × ℝ
  have hu : IsPoly (fun z : W => z.1) := PMap.fst.scalar
  have x : PMap (fun z : W => z.2.1) := PMap.fst.comp PMap.snd
  have y : PMap (fun z : W => z.2.2) := PMap.snd.comp PMap.snd
  have s : IsPoly (fun z : W => z.2.1.2) := (PMap.snd.comp x).scalar
  have t : IsPoly (fun z : W => z.2.2.2) := (PMap.snd.comp y).scalar
  exact (PMap.fst.comp x).prod ((((IsPoly.const 1).sub hu).mul s).add (hu.mul t)).as_map

variable [FiniteDimensional ℝ E] (w : Region e c k M R A)
  {u v : A → A}

theorem slide_motion (hu : Trace (upstairs e c k A) (upstairs e c k A) u)
    (hv : Trace (upstairs e c k A) (upstairs e c k A) v)
    (same : ∀ x : A, w.project (u x) = w.project (v x)) :
    Motion (upstairs e c k A) (upstairs e c k A) u v := by
  let a := upstairs e c k A
  let H : I × A → A := fun z => w.slide z.1 (u z.2) (v z.2) (same z.2)
  have eq : ∀ z : I × A,
      mix ((z.1:ℝ),a (u z.2),a (v z.2)) = a (H z) := fun _ => rfl
  have ha := w.up_embedding
  have track := (hu.pair hv ha.injective).comp (Trace.snd w.upper) ha.injective
  have pair := (Trace.time w.upper).pair track (clock_injective ha.injective)
  have cont : Continuous (Prod.map (id : ℝ → ℝ) (Prod.map a a)) :=
    continuous_id.prodMap (ha.continuous.prodMap ha.continuous)
  exact ⟨H,pair.polynomial cont ha mix_poly eq,fun _ => w.slide_zero _ _ _,
    fun _ => w.slide_one _ _ _⟩

end Region

end Geometric

end
end StructureCompetition.Intrinsic
