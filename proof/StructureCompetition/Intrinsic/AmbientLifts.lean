module

public import StructureCompetition.Intrinsic.LiftingInduction

/-! Transport the lifting estimate from polynomial coordinates to an arbitrary finite-dimensional norm. -/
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

variable [Finite ι] [FiniteDimensional ℝ Y]

theorem ambient_lifts (hr : Definable c) (ht : Semi (fun y => y ∈ L))
    (hg : Semi (fun z : E × Y => z.1 ∈ c.domain ∧ f z.1 = z.2))
    (hL : IsClosed L) (hc : ContinuousOn f c.domain) (hm : MapsTo f c.domain L)
    (hp : ∀ x ∈ c.domain, ∀ U ∈ 𝓝 x, f '' (U ∩ c.domain) ∈ 𝓝[L] (f x)) :
    ∃ k : ℕ, 0 < k ∧ c.Lifts k f L := by
  let := Fintype.ofFinite ι
  let a := coords Y
  have he : IsEmbedding a := a.toHomeomorph.isEmbedding
  have hn := PMap.linear a.symm.toLinearMap
  have d : Data c (a ∘ f) (a '' L) := by
    refine ⟨hr,model_balls _,?_,?_,a.toHomeomorph.isClosedMap _ hL,
      a.continuous.comp_continuousOn hc,fun x hx => ⟨_,hm hx,rfl⟩,?_⟩
    · refine (ht.preimage hn).congr ?_
      intro z
      change a.symm z ∈ L ↔ z ∈ a '' L
      exact ⟨fun h => ⟨_,h,a.apply_symm_apply z⟩,fun ⟨y,hy,h⟩ =>
        by rw [← h,a.symm_apply_apply];exact hy⟩
    · refine (hg.preimage (PMap.fst.prod (hn.comp PMap.snd))).congr ?_
      intro z
      change (z.1 ∈ c.domain ∧ f z.1 = a.symm z.2) ↔ (z.1 ∈ c.domain ∧ a (f z.1) = z.2)
      rw [a.eq_symm_apply]
    intro x hx U hu
    rw [Set.image_comp,Function.comp_apply,← he.map_nhdsWithin_eq]
    exact image_mem_map (hp x hx U hu)
  obtain ⟨k,hk,good⟩ := d.lifts
  refine ⟨k,hk,fun x hx U hu => ?_⟩
  have push := good x hx U hu
  rw [Set.image_comp,Function.comp_apply,← he.map_nhdsWithin_eq,
    mem_map,Set.preimage_image_eq _ a.injective] at push
  exact push

end Lift

end
end StructureCompetition.Intrinsic
