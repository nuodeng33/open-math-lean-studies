module

public import StructureCompetition.Intrinsic.AmbientLifts

/-! Ambient lift estimates restrict to an embedded parameter space, including nonclosed domains. -/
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

variable {P : Type} [TopologicalSpace P] {e : P → E} {g : P → Y} {M : Set P}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ Y] in
lemma transfer (he : IsEmbedding e) (eq : c.domain = e '' M) (fe : ∀ x, f (e x) = g x)
    {k : ℕ} (lift : c.Lifts k f L) : (restrict c he.continuous).Lifts k g L := by
  intro x hx U hu
  have hx' : e x ∈ c.domain := hx
  rw [he.isInducing.nhds_eq_comap] at hu
  obtain ⟨V,hV,sub⟩ := mem_comap.mp hu
  rw [← fe x]
  apply mem_of_superset (lift _ hx' V hV)
  rintro _ ⟨v,⟨hv,hd,good⟩,rfl⟩
  obtain ⟨p,_,rfl⟩ := eq.subset hd
  exact ⟨p,⟨sub hv,hd,good⟩,(fe p).symm⟩

variable [Finite ι] [FiniteDimensional ℝ Y]

theorem embedded_lifts (he : IsEmbedding e) (hr : Definable c) (eq : c.domain = e '' M)
    (ht : Semi (fun y => y ∈ L)) (hg : Semi (fun z => z ∈ restricted e g M))
    (hL : IsClosed L) (hc : ContinuousOn g M) (hm : MapsTo g M L)
    (hp : ∀ x ∈ M, ∀ U ∈ 𝓝 x, g '' (U ∩ M) ∈ 𝓝[L] (g x)) :
    ∃ k : ℕ, 0 < k ∧ (restrict c he.continuous).Lifts k g L := by
  let F := Function.extend e g (fun _ => 0)
  have fe : ∀ x, F (e x) = g x := he.injective.extend_apply g _
  have hs : Semi (fun z : E × Y => z.1 ∈ c.domain ∧ F z.1 = z.2) := by
    refine (hg.preimage (PMap.snd.prod PMap.fst)).congr ?_
    rintro ⟨x,y⟩
    change (y,x) ∈ restricted e g M ↔ x ∈ c.domain ∧ F x = y
    rw [eq]
    constructor
    · rintro ⟨p,hm,heq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨p,hm,rfl⟩,fe p⟩
    rintro ⟨⟨p,hm,rfl⟩,rfl⟩
    exact ⟨p,hm,Prod.ext (fe p).symm rfl⟩
  have cont : ContinuousOn F c.domain := by
    rw [eq,he.isInducing.continuousOn_image_iff,show F ∘ e = g from funext fe]
    exact hc
  have maps : MapsTo F c.domain L := by
    rw [eq]
    rintro _ ⟨p,hp,rfl⟩
    rw [fe]
    exact hm hp
  have pull : ∀ x ∈ c.domain, ∀ U ∈ 𝓝 x, F '' (U ∩ c.domain) ∈ 𝓝[L] (F x) := by
    rw [eq]
    rintro _ ⟨p,h,rfl⟩ U hu
    rw [fe]
    apply mem_of_superset (hp p h _ (he.continuous.continuousAt.preimage_mem_nhds hu))
    rintro _ ⟨q,⟨hq,hM⟩,rfl⟩
    exact ⟨e q,⟨hq,⟨q,hM,rfl⟩⟩,fe q⟩
  obtain ⟨k,hk,h⟩ := ambient_lifts hr ht hs hL cont maps pull
  exact ⟨k,hk,transfer he eq fe h⟩

end Lift

end
end StructureCompetition.Intrinsic
