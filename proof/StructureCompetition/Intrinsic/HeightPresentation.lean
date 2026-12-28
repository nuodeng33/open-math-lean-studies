module

public import StructureCompetition.Intrinsic.LevelGraph
public import StructureCompetition.SemiGeometry.Presentations

/-! The height construction gives an ordinary semialgebraic presentation of the original parameter space. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι P : Type} [TopologicalSpace P] {e : P → E}
  {c : HeightRule E ι} {M : Set P}

def restrict (c : HeightRule E ι) (he : Continuous e) : HeightRule P ι where
  r i := c.r i ∘ e
  h i := c.h i ∘ e
  cr i := (c.cr i).comp he
  ch i := (c.ch i).comp he
  nr i x := c.nr i (e x)
  nh i x := c.nh i (e x)
  cap i x := c.cap i (e x)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem restrict_domain (he : IsEmbedding e) (h : c.domain = e '' M) :
    (restrict c he.continuous).domain = M := by
  change e ⁻¹' c.domain = M
  rw [h,Set.preimage_image_eq _ he.injective]

theorem proper_presents [Finite ι] (he : IsEmbedding e)
    (hd : Semi (fun x => x ∈ Set.range e)) (hc : Definable c) (k : ℕ) :
    Presents e ((restrict c he.continuous).project k) := by
  let d := restrict c he.continuous
  let a : d.space k → E × ℝ := fun z => (e z.val.1,z.val.2.val)
  have ha : IsEmbedding a :=
    (he.prodMap (IsEmbedding.subtypeVal (p := fun x : ℝ => x ∈ I))).comp
      IsEmbedding.subtypeVal
  refine presents_of_graph (d.continuous_project k) (d.onto k) ha ?_
  let W := E × E × ℝ
  have h₁ : PMap (fun z : W => z.1) := PMap.fst
  have h₂ : PMap (fun z : W => z.2.1) := PMap.fst.comp PMap.snd
  have h₃ : PMap (fun z : W => z.2) := PMap.snd
  refine ((semi_eq h₁ h₂).and ((hd.preimage h₁).and
    ((levels_semi hc k).preimage h₃))).congr ?_
  rintro ⟨x,y,t⟩
  change x = y ∧ x ∈ Set.range e ∧ (y,t) ∈ levels c k ↔ _
  constructor
  · rintro ⟨rfl,⟨u,rfl⟩,ht,hs⟩
    exact ⟨⟨(u,⟨t,ht⟩),hs⟩,rfl⟩
  rintro ⟨z,eq⟩
  change (e z.val.1,e z.val.1,z.val.2.val) = (x,y,t) at eq
  obtain ⟨rfl,hz⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
  exact ⟨rfl,Set.mem_range_self _,z.val.2.property,z.property⟩

end
end StructureCompetition.Intrinsic
