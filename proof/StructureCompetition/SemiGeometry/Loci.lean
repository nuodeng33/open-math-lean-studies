module

public import StructureCompetition.SemiGeometry.OpenTest

/-! Semialgebraicity of the two original loci in the embedded parameter space. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F} {p : P}

omit [TopologicalSpace P] [FiniteDimensional ℝ E] in
lemma semi_parameter (h : Semi (fun z => z ∈ Diagram e f)) :
    Semi (fun x => x ∈ Set.range e) := by
  have hn : Semi (fun z : E × F => (z.2,z.1) ∈ Diagram e f) :=
    h.preimage (PMap.snd.prod PMap.fst)
  refine hn.exists_vector.congr ?_
  intro x
  constructor
  · rintro ⟨y,q,hq⟩
    exact ⟨q,(Prod.mk.inj hq).2⟩
  rintro ⟨q,rfl⟩
  exact ⟨f q,q,rfl⟩

theorem semi_open_locus (he : IsEmbedding e) (h : Semi (fun z => z ∈ Diagram e f)) :
    Semi (fun x => x ∈ e '' openLocus f) := by
  have hn : Semi (fun z : E × F =>
      (z.2,z.1) ∈ Diagram e f ∧ FiberOpen (Diagram e f) (z.2,z.1)) :=
    (h.and (semi_fiber_open h)).preimage (PMap.snd.prod PMap.fst)
  refine hn.exists_vector.congr ?_
  intro x
  change (∃ y, (y,x) ∈ Diagram e f ∧ FiberOpen (Diagram e f) (y,x)) ↔ _
  constructor
  · rintro ⟨y,⟨q,hq⟩,hf⟩
    rw [← hq] at hf
    exact ⟨q,(graph_open_iff he).mpr hf,(Prod.mk.inj hq).2⟩
  rintro ⟨q,hq,rfl⟩
  exact ⟨f q,⟨q,rfl⟩,(graph_open_iff he).mp hq⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma interior_image_iff (he : IsEmbedding e) (U : Set P) (x : E) :
    x ∈ e '' interior U ↔ x ∈ Set.range e ∧ e '' U ∈ 𝓝[Set.range e] x := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [mem_interior_iff_mem_nhds,he.toIsInducing.nhds_eq_comap,mem_comap] at hp
    obtain ⟨V,hv,hh⟩ := hp
    refine ⟨Set.mem_range_self _,mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨V,hv,?_⟩⟩
    rintro _ ⟨hy,q,rfl⟩
    exact ⟨q,hh hy,rfl⟩
  rintro ⟨⟨p,rfl⟩,hp⟩
  obtain ⟨V,hv,hh⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  refine ⟨p,mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
  refine Filter.mem_of_superset (he.continuous.continuousAt.preimage_mem_nhds hv) ?_
  intro q hq
  obtain ⟨u,hu,huq⟩ := hh ⟨hq,Set.mem_range_self q⟩
  exact he.injective huq ▸ hu

theorem semi_robust (he : IsEmbedding e) (h : Semi (fun z => z ∈ Diagram e f)) :
    Semi (fun x => x ∈ e '' robustLocus f) := by
  have hs := semi_parameter h
  have ho := (semi_open_locus he h).preimage (PMap.snd (E := E))
  have hh := semi_within (A := fun _ => e '' openLocus f) hs PMap.id ho
  exact (hs.and hh).congr (fun x => (interior_image_iff he (openLocus f) x).symm)

end

end StructureCompetition.SemiGeometry
