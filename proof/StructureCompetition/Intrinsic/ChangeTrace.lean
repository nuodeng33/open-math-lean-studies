module

public import StructureCompetition.Intrinsic.TracePairs

/-! Re-express the maps and both homotopies in a second system of semialgebraic coordinates. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Geometric
open RealProjection SemiGeometry
variable {X Y Z E F G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {e : X → E} {a : Y → F} {b : Z → G}

lemma Trace.flip {u : X → F} (h : Trace e u id) : Trace u e id := by
  refine ⟨continuous_id,(h.graph.preimage (PMap.snd.prod PMap.fst)).congr ?_⟩
  exact fun _ => ⟨fun ⟨x,h₁,h₂⟩ => ⟨x,h₂,h₁⟩,fun ⟨x,h₁,h₂⟩ => ⟨x,h₂,h₁⟩⟩

lemma Trace.clock_map {u : X → F} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Trace e u id) (he : Function.Injective e) : Trace (clock e) (clock u) id := by
  have p := h.comp (Trace.snd h.domain) he
  have pair := (Trace.time h.domain).pair p (clock_injective he)
  exact ⟨continuous_id,pair.graph⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {e' : X → E'} {a' : Y → F'}

lemma Trace.switch {f : X → Y} (hg : Trace e a f)
    (he : Function.Injective e) (ha : Function.Injective a)
    (se : Trace e e' id) (sa : Trace a a' id) : Trace e' a' f :=
  sa.comp (hg.comp se.flip he) ha

variable [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F']

omit [FiniteDimensional ℝ F'] in
lemma Motion.switch {f g : X → Y} (m : Motion e a f g)
    (he : Function.Injective e) (ha : Function.Injective a)
    (se : Trace e e' id) (sa : Trace a a' id) : Motion e' a' f g := by
  obtain ⟨H,h,h₁,h₂⟩ := m
  exact ⟨H,h.switch (clock_injective he) ha (se.clock_map he) sa,h₁,h₂⟩

theorem Equivalence.switch {q : X → Y} (h : Equivalence e a q)
    (he : Function.Injective e) (ha : Function.Injective a)
    (se : Trace e e' id) (sa : Trace a a' id) : Equivalence e' a' q := by
  obtain ⟨hq,g,hg,h₁,h₂⟩ := h
  exact ⟨hq.switch he ha se sa,g,hg.switch ha he sa se,
    h₁.switch he he se se,h₂.switch ha ha sa sa⟩

end Geometric

end
end StructureCompetition.Intrinsic
