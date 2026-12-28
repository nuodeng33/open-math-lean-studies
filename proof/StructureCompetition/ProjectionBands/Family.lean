module

public import StructureCompetition.ProjectionBands.Roots

/-! Finite families of semantic polynomials share one finite list of continuous
semialgebraic functions covering their real roots over the entire base. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Polynomial RealProjection SemiGeometry Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {ι : Type*}

theorem family (s : Finset ι) (f : ι → E × ℝ → ℝ)
    (hf : ∀ i ∈ s, IsPoly (f i)) (hu : ∀ i ∈ s, Uniform (f i)) :
    ∃ S : Finset (Slice E), ∀ i ∈ s, ∀ x t, f i (x,t) = 0 → ∃ r ∈ S, r.val x = t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨U,hU⟩ := cover_one (hf i (Finset.mem_insert_self ..)) (hu i (Finset.mem_insert_self ..))
    obtain ⟨V,hV⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    refine ⟨U ∪ V,fun j hj x t ht => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|he
    · obtain ⟨r,hr,er⟩ := hU x t ht
      exact ⟨r,Finset.mem_union_left _ hr,er⟩
    obtain ⟨r,hr,er⟩ := hV j he x t ht
    exact ⟨r,Finset.mem_union_right _ hr,er⟩

theorem root_cover [Finite ι] (f : ι → E × ℝ → ℝ)
    (hf : ∀ i, IsPoly (f i)) (hu : ∀ i, Uniform (f i)) :
    ∃ S : Finset (E → ℝ),
      (∀ r ∈ S, Continuous r ∧ Semi (fun z : E × ℝ => r z.1 = z.2)) ∧
      ∀ i x t, f i (x,t) = 0 → ∃ r ∈ S, r x = t := by
  let := Fintype.ofFinite ι
  obtain ⟨U,hU⟩ := family Finset.univ f (fun i _ => hf i) (fun i _ => hu i)
  refine ⟨U.image Slice.val,?_,fun i x t ht => ?_⟩
  · intro r hr
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨u.continuous,u.graph⟩
  obtain ⟨u,hu,he⟩ := hU i (Finset.mem_univ i) x t ht
  exact ⟨u.val,Finset.mem_image_of_mem _ hu,he⟩

end
end StructureCompetition.ProjectionBands
