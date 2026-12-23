module

public import StructureCompetition.Intrinsic.RelativeOutputs

/-! Maximality, the relative robust locus and component outputs for any fixed closed target. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {P ι : Type} [TopologicalSpace P] {E Y : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y}
  {M : Set P} {L : Set Y}
namespace Relative

structure FixedModel (e : P → E) (f : P → Y) (L : Set Y) (M : Set P)
    (c : HeightRule P ι) (k : ℕ) : Prop where
  realizes : Realizes e f M L c k
  original : Largest f L M
  lifted : Largest (f ∘ c.project k) L (c.project k ⁻¹' M)
  locus : Robust (f ∘ c.project k) L = c.positive k ∪ c.base k '' Robust f L
  robust_image : c.project k '' Robust (f ∘ c.project k) L = M
  largest_image : c.project k '' (c.project k ⁻¹' M) = M
  positive_parts : ExactOutputs (c.project k) f (c.positive k) M
  robust_parts : ExactOutputs (c.project k) f (Robust (f ∘ c.project k) L) M
  largest_parts : ExactOutputs (c.project k) f (c.project k ⁻¹' M) M

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] [NormedSpace ℝ Y] in
lemma fixed_model [Finite ι] {c : HeightRule P ι} {k : ℕ}
    (h : Largest f L M) (r : Realizes e f M L c k) : FixedModel e f L M c k := by
  obtain ⟨a,b,u⟩ := three_outputs h r.active r.domain r.components
  exact ⟨r,h,largest_upstairs h r.active r.domain,robust_eq r.active,
    robust_image h r.active r.domain r.exponent,
    image_preimage_eq _ (c.onto k),a,b,u⟩

theorem fixed_target (he : IsEmbedding e) (hg : Semi (fun z => z ∈ Diagram e f))
    (hc : Continuous f) (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L)
    (hf : MapsTo f univ L) (hm : Semi (fun x => x ∈ e '' M)) (h : Largest f L M) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, FixedModel e f L M c k := by
  obtain ⟨i,_,c,N,hN,ok⟩ := proper_realization he hg hm ht hL hc.continuousOn
    (fun x _ => hf (mem_univ x)) h.1
  exact ⟨i,inferInstance,c,N,hN,fun k hk => fixed_model h (ok k hk)⟩

end Relative

end
end StructureCompetition.Intrinsic
