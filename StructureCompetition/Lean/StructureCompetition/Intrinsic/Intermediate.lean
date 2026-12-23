module

public import StructureCompetition.Intrinsic.Matching
public import StructureCompetition.Intrinsic.Descent

/-! A single power identifies all components above the embedded base, even after adding selected zero points. -/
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

variable {P : Type} [TopologicalSpace P] {e : P → E} {M : Set P}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem Descends.intermediate [Finite ι] (d : Descends c k) (hk : 0 < k)
    (he : IsEmbedding e) (eq : c.domain = e '' M) :
    let u := restrict c he.continuous
    ∀ A : Set (u.space k), u.positive k ⊆ A → A ⊆ u.project k ⁻¹' M →
      Matches (u.project k) A M := by
  intro u A lo hi
  let a : u.space k → E × ℝ := fun z => (e z.val.1,z.val.2.val)
  have ha : IsEmbedding a :=
    (he.prodMap (IsEmbedding.subtypeVal (p := fun x : ℝ => x ∈ I))).comp
      IsEmbedding.subtypeVal
  have onto : u.project k '' A = M :=
    Subset.antisymm (image_subset_iff.mpr hi)
      (((u.positive_image k hk).trans (restrict_domain he eq)).symm.subset.trans (image_mono lo))
  refine d.matches he eq (u.continuous_project k) onto ha (fun _ => rfl) ⟨?_,?_⟩
  · rintro ⟨x,s⟩ hz
    have hm : x ∈ c.domain := (layer_image hk).subset ⟨(x,s),hz,rfl⟩
    obtain ⟨p,_,rfl⟩ := eq.subset hm
    exact ⟨⟨(p,⟨s,hz.1.1⟩),hz.1.2⟩,lo hz.2,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨eq.symm.subset ⟨_,hi hz,rfl⟩,z.val.2.property,z.property⟩

theorem matching_eventually [Finite ι] (h : Definable c) (he : IsEmbedding e)
    (eq : c.domain = e '' M) :
    let u := restrict c he.continuous
    ∃ N : ℕ, 0 < N ∧ ∀ k ≥ N, ∀ A : Set (u.space k),
      u.positive k ⊆ A → A ⊆ u.project k ⁻¹' M → Matches (u.project k) A M := by
  obtain ⟨N,hN,hd⟩ := descends_eventually h
  exact ⟨N,hN,fun _ le => (hd _ le).intermediate (hN.trans_le le) he eq⟩

end Contact

end
end StructureCompetition.Intrinsic
