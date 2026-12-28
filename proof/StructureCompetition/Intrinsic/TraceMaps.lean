module

public import StructureCompetition.Intrinsic.Traces

/-! Graphs compose through any injective coordinate system. -/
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

variable {g : X → Y} {h : Y → Z}

omit [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma clock_injective (he : Function.Injective e) : Function.Injective (clock e) := by
  intro x y h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact Prod.ext (Subtype.ext h₁) (he h₂)

lemma Trace.domain [FiniteDimensional ℝ F] (hg : Trace e a g) :
    Semi (fun x => x ∈ range e) := by
  refine hg.graph.exists_vector.congr ?_
  exact fun _ => ⟨fun ⟨_,x,hx,_⟩ => ⟨x,hx⟩,fun ⟨x,hx⟩ => ⟨_,x,hx,rfl⟩⟩

lemma Trace.eval (hg : Trace e a g) (he : Function.Injective e) {W : Type}
    [AddCommGroup W] [Module ℝ W] {x : W → X} {y : W → F}
    (hx : PMap (fun w => e (x w))) (hy : PMap y) :
    Semi (fun w => a (g (x w)) = y w) := by
  refine (hg.graph.preimage (hx.prod hy)).congr ?_
  exact fun _ => ⟨fun ⟨_,h₁,h₂⟩ => he h₁ ▸ h₂,fun h => ⟨_,rfl,h⟩⟩

lemma Trace.comp [FiniteDimensional ℝ F] (hh : Trace a b h) (hg : Trace e a g)
    (ha : Function.Injective a) : Trace e b (h ∘ g) := by
  let W := (E × G) × F
  have hx : PMap (fun z : W => z.1.1) := PMap.fst.comp PMap.fst
  have hy : PMap (fun z : W => z.2) := PMap.snd
  have hz : PMap (fun z : W => z.1.2) := PMap.snd.comp PMap.fst
  have m := (hg.graph.preimage (hx.prod hy)).and (hh.graph.preimage (hy.prod hz))
  refine ⟨hh.cont.comp hg.cont,m.exists_vector.congr ?_⟩
  intro z
  constructor
  · rintro ⟨_,⟨x,hx,eq⟩,u,hu,hz⟩
    have he := ha (hu.trans eq.symm)
    exact ⟨x,hx,(congrArg (b ∘ h) he.symm).trans hz⟩
  rintro ⟨x,hx,hz⟩
  exact ⟨a (g x),⟨x,hx,rfl⟩,g x,rfl,hz⟩

lemma Trace.identity [FiniteDimensional ℝ E] (he : Semi (fun z => z ∈ range e)) :
    Trace e e id := Trace.of_poly continuous_id he PMap.id (fun _ => rfl)

lemma Motion.stationary [FiniteDimensional ℝ E] (he : Semi (fun z => z ∈ range e)) :
    Motion e e id id :=
  ⟨Prod.snd,Trace.of_poly continuous_snd (semi_clock he) PMap.snd (fun _ => rfl),
    fun _ => rfl,fun _ => rfl⟩

end Geometric

end
end StructureCompetition.Intrinsic
