module

public import StructureCompetition.SemiGeometry.Isolated

/-! A semialgebraic subset of full relative dimension has relative interior. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {S T : Set E}

def Thin {X : Type*} [TopologicalSpace X] (T S : Set X) := ∀ x ∈ T, T ∉ 𝓝[S] x

theorem relative_interior (hs : Semi (fun x => x ∈ S)) (ht : Semi (fun x => x ∈ T))
    (h : T ⊆ S) (hn : T.Nonempty) (hd : dimension S ≤ dimension T) :
    ∃ x ∈ T, x ∈ S ∧ T ∈ 𝓝[S] x := by
  obtain ⟨g,hg⟩ := realized hn
  obtain ⟨U,ho,hu,f,hf,he⟩ := section_patch ht g hg
  obtain ⟨V,hv,hv',⟨y,hy⟩,d,hp,hi⟩ := section_isolated hs hd g ho hu hf
  obtain ⟨hy',hy''⟩ := he y (hv hy)
  refine ⟨f y,hy',h hy',?_⟩
  have hc : ContinuousAt (fun x => f (g x)) (f y) :=
    (hf.continuousAt (ho.mem_nhds (by rw [hy'']; exact hv hy))).comp g.continuous_of_finiteDimensional.continuousAt
  have hgap : ContinuousAt (fun x => gap x (f (g x))) (f y) :=
    (coords E).continuous.continuousAt.dist ((coords E).continuous.continuousAt.comp hc)
  have hlt : gap (f y) (f (g (f y))) < d := by rwa [hy'',gap_self]
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [(hv'.preimage g.continuous_of_finiteDimensional).mem_nhds
    (show f y ∈ g ⁻¹' V from by change g (f y) ∈ V; rwa [hy'']),
    hgap.eventually (gt_mem_nhds hlt)] with x hx hx'
  intro hxS
  exact (Set.mem_of_eq_of_mem (hi _ hxS hx hx') (he (g x) (hv hx)).1)

theorem dimension_drop (hs : Semi (fun x => x ∈ S)) (ht : Semi (fun x => x ∈ T))
    (h : T ⊆ S) (hn : T.Nonempty) (hl : Thin T S) : dimension T < dimension S := by
  by_contra! hd
  obtain ⟨x,hx,_,ht'⟩ := relative_interior hs ht h hn hd
  exact hl x hx ht'

end

end StructureCompetition.SemiGeometry
