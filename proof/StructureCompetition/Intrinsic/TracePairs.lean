module

public import StructureCompetition.Intrinsic.TraceMaps

/-! Pairing traces and changing their embedded output by a polynomial map. -/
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

variable {f : X → Y} {g : X → Z}

lemma Trace.pair (hf : Trace e a f) (hg : Trace e b g) (he : Function.Injective e) :
    Trace e (Prod.map a b) (fun x => (f x,g x)) := by
  let W := E × F × G
  have x : PMap (fun z : W => z.1) := PMap.fst
  have y : PMap (fun z : W => z.2.1) := PMap.fst.comp PMap.snd
  have z : PMap (fun z : W => z.2.2) := PMap.snd.comp PMap.snd
  refine ⟨hf.cont.prodMk hg.cont,
    ((hf.graph.preimage (x.prod y)).and (hg.graph.preimage (x.prod z))).congr ?_⟩
  intro w
  constructor
  · rintro ⟨⟨u,h₁,h₂⟩,v,h₃,h₄⟩
    have eq := he (h₃.trans h₁.symm)
    subst v
    exact ⟨u,h₁,Prod.ext h₂ h₄⟩
  rintro ⟨u,h₁,h₂⟩
  exact ⟨⟨u,h₁,(Prod.mk.inj h₂).1⟩,u,h₁,(Prod.mk.inj h₂).2⟩

lemma Trace.polynomial [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hf : Trace e a f) (ha : Continuous a) (hb : IsEmbedding b)
    {p : F → G} (hp : PMap p) (eq : ∀ x, p (a (f x)) = b (g x)) : Trace e b g := by
  have cont : Continuous g := hb.isInducing.continuous_iff.mpr (by
    rw [show b ∘ g = p ∘ a ∘ f from funext fun x => (eq x).symm]
    exact (pmap_continuous hp).comp (ha.comp hf.cont))
  let W := (E × G) × F
  have x : PMap (fun z : W => z.1.1) := PMap.fst.comp PMap.fst
  have y : PMap (fun z : W => z.2) := PMap.snd
  have z : PMap (fun z : W => z.1.2) := PMap.snd.comp PMap.fst
  refine ⟨cont,((hf.graph.preimage (x.prod y)).and (semi_eq (hp.comp y) z)).exists_vector.congr ?_⟩
  rintro ⟨u,v⟩
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,h⟩
    exact ⟨w,hw,(eq w).symm.trans h⟩
  rintro ⟨w,hw,h⟩
  exact ⟨a (f w),⟨w,hw,rfl⟩,(eq w).trans h⟩

lemma Trace.snd [FiniteDimensional ℝ E] (he : Semi (fun z => z ∈ range e)) :
    Trace (clock e) e Prod.snd :=
  Trace.of_poly continuous_snd (semi_clock he) PMap.snd (fun _ => rfl)

lemma Trace.time (he : Semi (fun z => z ∈ range e)) :
    Trace (clock e) (id : ℝ → ℝ) (fun z => (z.1:ℝ)) :=
  Trace.of_poly (continuous_subtypeVal.comp continuous_fst) (semi_clock he) PMap.fst (fun _ => rfl)

end Geometric

end
end StructureCompetition.Intrinsic
