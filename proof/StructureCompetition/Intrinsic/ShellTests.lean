module

public import StructureCompetition.Intrinsic.Shells

/-! The compact lifting and common-cost assertions are semialgebraic in the center and both radii. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Lift
open RealProjection SemiGeometry Metric Module
open scoped Classical
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type} {c : HeightRule E ι} {f : E → Y} {L : Set Y}

variable [FiniteDimensional ℝ Y]

lemma Data.first (D : Data c f L) (J : Finset ι) (B : ℕ) :
    Semi (firstTest c f L J B) := by
  let W := ((E × ℝ × ℝ) × ℝ × ℝ) × Y
  have hx : PMap (fun z : W => z.1.1.1) := PMap.fst.comp (PMap.fst.comp PMap.fst)
  have hy : PMap (fun z : W => z.2) := PMap.snd
  have hr : IsPoly (fun z : W => z.1.1.2.1) :=
    (PMap.fst.comp (PMap.snd.comp (PMap.fst.comp PMap.fst))).scalar
  have hR : IsPoly (fun z : W => z.1.1.2.2) :=
    (PMap.snd.comp (PMap.snd.comp (PMap.fst.comp PMap.fst))).scalar
  have hs : IsPoly (fun z : W => z.1.2.1) := (PMap.fst.comp (PMap.snd.comp PMap.fst)).scalar
  have ht : IsPoly (fun z : W => z.1.2.2) := (PMap.snd.comp (PMap.snd.comp PMap.fst)).scalar
  have pre := (D.target.preimage hy).and (D.length_power (J := J) hx hy hr ht B)
  have post := D.image (A := fun z : W => narrow c J z.1.1.1 z.1.1.2.2 z.1.2.1)
    (narrow_semi D.rule PMap.snd (hx.comp PMap.fst) (hR.comp PMap.fst) (hs.comp PMap.fst)) hy
  exact (pre.imp post).forall_vector

lemma Data.second (D : Data c f L) (J : Finset ι) (B N k : ℕ) :
    Semi (secondTest c f L J B N k) := by
  let W := ((E × ℝ × ℝ) × ℝ × ℝ) × Y
  have hx : PMap (fun z : W => z.1.1.1) := PMap.fst.comp (PMap.fst.comp PMap.fst)
  have hy : PMap (fun z : W => z.2) := PMap.snd
  have hr : IsPoly (fun z : W => z.1.1.2.1) :=
    (PMap.fst.comp (PMap.snd.comp (PMap.fst.comp PMap.fst))).scalar
  have hR : IsPoly (fun z : W => z.1.1.2.2) :=
    (PMap.snd.comp (PMap.snd.comp (PMap.fst.comp PMap.fst))).scalar
  have ht : IsPoly (fun z : W => z.1.2.1) := (PMap.fst.comp (PMap.snd.comp PMap.fst)).scalar
  have ha : IsPoly (fun z : W => z.1.2.2) := (PMap.snd.comp (PMap.snd.comp PMap.fst)).scalar
  have pre := D.shell_semi (J := J) hx hy hr hR ht B
  have post := D.image (A := fun z : W => buffer c J z.1.1.1 z.1.1.2.2 N k z.1.2.1 z.1.2.2)
    (buffer_semi D.rule PMap.snd (hx.comp PMap.fst) (hR.comp PMap.fst)
      (ht.comp PMap.fst) (ha.comp PMap.fst) N k) hy
  exact (pre.imp post).forall_vector

end Lift

end
end StructureCompetition.Intrinsic
