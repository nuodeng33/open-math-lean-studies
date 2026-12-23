module

public import StructureCompetition.Intrinsic.Induced

/-! Projection maps each component onto its paired component, preserving every output. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact
open RealProjection SemiGeometry
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} {c : HeightRule E ι} {S : Set E} {k : ℕ}

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

def part (M : Set P) (b : ConnectedComponents M) :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {b} : Set M)

def Matches (q : Q → P) (A : Set Q) (M : Set P) :=
  ∃ b : ConnectedComponents A ≃ ConnectedComponents M,
    ∀ j, q '' part A j = part M (b j)

lemma matches_of_subtype {q : Q → P} {A : Set Q} {M : Set P} (p : A → M)
    (comm : ∀ z : A, (p z).val = q z.val) (onto : Function.Surjective p)
    (b : ConnectedComponents A ≃ ConnectedComponents M)
    (hb : ∀ z : A, b (ConnectedComponents.mk z) = ConnectedComponents.mk (p z)) :
    Matches q A M := by
  refine ⟨b,fun j => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨p z,(hb z).symm.trans (congrArg b hz),comm z⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨z,rfl⟩ := onto w
  exact ⟨z.val,⟨z,b.injective ((hb z).trans hw),rfl⟩,(comm z).symm⟩

variable {e : P → E} {M : Set P}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem Descends.matches (d : Descends c k) (he : IsEmbedding e) (eq : c.domain = e '' M)
    {A : Set Q} {q : Q → P} (hq : Continuous q) (onto : q '' A = M)
    {a : Q → E × ℝ} (ha : IsEmbedding a) (comm : ∀ z, (a z).1 = e (q z))
    (h : Represents c k (a '' A)) : Matches q A M := by
  let p : A → M := fun z => ⟨q z.val,onto.subset (mem_image_of_mem q z.property)⟩
  have cp : Continuous p := (hq.comp continuous_subtypeVal).subtype_mk _
  have sp : Function.Surjective p := by
    intro y
    obtain ⟨z,hz,eq⟩ := onto.symm.subset y.property
    exact ⟨⟨z,hz⟩,Subtype.ext eq⟩
  have hr : Represents c k (range (a ∘ (Subtype.val : A → Q))) := by
    rwa [Set.range_comp,Subtype.range_coe]
  have em : MapsTo (e ∘ (Subtype.val : M → P)) univ c.domain :=
    fun x _ => eq.symm.subset (mem_image_of_mem e x.property)
  obtain ⟨b,hb⟩ := d.components (ha.comp IsEmbedding.subtypeVal)
    (he.continuous.comp continuous_subtypeVal) cp sp hr em (fun z => comm z.val)
  exact matches_of_subtype p (fun _ => rfl) sp b hb

end Contact

end
end StructureCompetition.Intrinsic
