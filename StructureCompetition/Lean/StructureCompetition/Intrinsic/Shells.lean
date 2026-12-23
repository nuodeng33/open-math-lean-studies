module

public import StructureCompetition.Intrinsic.PatchSemi

/-! Two lifted image tests involving adjacent radii and a common shell level. -/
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

def shell (c : HeightRule E ι) (f : E → Y) (L : Set Y) (J : Finset ι)
    (x : E) (r R : ℝ) (B : ℕ) (t : ℝ) :=
  {y ∈ L | t = infDist y (centerSet c f J x R) ∧ infDist y (centerSet c f J x r)^B ≤ t}

def firstTest (c : HeightRule E ι) (f : E → Y) (L : Set Y) (J : Finset ι)
    (B : ℕ) (z : (E × ℝ × ℝ) × ℝ × ℝ) :=
  ∀ y : Y, y ∈ L ∧ infDist y (centerSet c f J z.1.1 z.1.2.1)^B ≤ z.2.2 →
    y ∈ f '' (narrow c J z.1.1 z.1.2.2 z.2.1 ∩ c.domain)

def secondTest (c : HeightRule E ι) (f : E → Y) (L : Set Y) (J : Finset ι)
    (B N k : ℕ) (z : (E × ℝ × ℝ) × ℝ × ℝ) :=
  ∀ y ∈ shell c f L J z.1.1 z.1.2.1 z.1.2.2 B z.2.1,
    y ∈ f '' (buffer c J z.1.1 z.1.2.2 N k z.2.1 z.2.2 ∩ c.domain)

variable [FiniteDimensional ℝ Y] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {x : W → E} {y : W → Y} {r R t : W → ℝ} {J : Finset ι}

variable [FiniteDimensional ℝ W]

lemma Data.length_graph (D : Data c f L)
    (hx : PMap x) (hy : PMap y) (hr : IsPoly r) (ht : IsPoly t) :
    Semi (fun w => t w = infDist (y w) (centerSet c f J (x w) (r w))) :=
  by
    have hg : Semi (fun z : W × Y => z.2 ∈ centerSet c f J (x z.1) (r z.1)) :=
      D.center_semi (hx.comp PMap.fst) (hr.comp PMap.fst) PMap.snd
    exact D.balls.family_graph (S := fun w => centerSet c f J (x w) (r w))
      hg PMap.id hy ht

lemma Data.length_power (D : Data c f L)
    (hx : PMap x) (hy : PMap y) (hr : IsPoly r) (ht : IsPoly t) (B : ℕ) :
    Semi (fun w => infDist (y w) (centerSet c f J (x w) (r w))^B ≤ t w) := by
  have hu : IsPoly (fun z : W × ℝ => z.2) := PMap.snd.scalar
  have hg := D.length_graph (J := J) (hx.comp PMap.fst) (hy.comp PMap.fst)
    (hr.comp PMap.fst) hu
  refine (hg.and ((hu.pow B).le (ht.comp PMap.fst))).exists_real.congr ?_
  exact fun _ => ⟨fun ⟨_,eq,le⟩ => eq ▸ le,fun le => ⟨_,rfl,le⟩⟩

lemma Data.shell_semi (D : Data c f L)
    (hx : PMap x) (hy : PMap y) (hr : IsPoly r) (hR : IsPoly R) (ht : IsPoly t) (B : ℕ) :
    Semi (fun w => y w ∈ shell c f L J (x w) (r w) (R w) B (t w)) :=
  (D.target.preimage hy).and ((D.length_graph hx hy hR ht).and (D.length_power hx hy hr ht B))

end Lift

end
end StructureCompetition.Intrinsic
