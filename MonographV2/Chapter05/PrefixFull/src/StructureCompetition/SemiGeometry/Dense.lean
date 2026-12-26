module

public import StructureCompetition.SemiGeometry.Generic
public import StructureCompetition.Components

/-! Pointwise openness for an embedded parameter space and its output graph. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F} {p : P}

def Diagram {P E F : Type*} (e : P → E) (f : P → F) : Set (F × E) :=
  Set.range (fun p => (f p,e p))

def FiberOpen {F E : Type*} [TopologicalSpace F] [TopologicalSpace E]
    (S : Set (F × E)) (z : F × E) :=
  ∀ V ∈ 𝓝 z.2, {y | ∃ b ∈ V, (y,b) ∈ S} ∈ 𝓝[closure (Prod.fst '' S)] z.1

omit [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma diagram_image (e : P → E) (f : P → F) :
    Prod.fst '' Diagram e f = Set.range f := by
  ext x
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨p,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨_,⟨p,rfl⟩,rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma graph_open_iff (he : IsEmbedding e) :
    IsOpenAtInTarget f p ↔ FiberOpen (Diagram e f) (f p,e p) := by
  simp only [FiberOpen,diagram_image]
  constructor
  · intro h V hv
    apply Filter.mem_of_superset (h (e ⁻¹' V) (he.continuous.continuousAt.preimage_mem_nhds hv))
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨e q,hq,q,rfl⟩
  intro h U hu
  rw [he.toIsInducing.nhds_eq_comap,mem_comap] at hu
  obtain ⟨V,hv,hs⟩ := hu
  apply Filter.mem_of_superset (h V hv)
  rintro y ⟨b,hb,q,hq⟩
  have hh : f q = y ∧ e q = b := Prod.mk.inj hq
  exact ⟨q,hs (show e q ∈ V from hh.2.symm ▸ hb),hh.1⟩

theorem dense_robust (he : IsEmbedding e) (hf : Continuous f)
    (h : Semi (fun z => z ∈ Diagram e f)) :
    closure (f '' robustLocus f) = closure (Set.range f) := by
  refine Subset.antisymm (closure_mono (image_subset_range _ _)) ?_
  intro y hy
  rw [mem_closure_iff]
  intro U ho hu
  obtain ⟨V,hv,hv',⟨z,hz,hz'⟩,hh⟩ :=
    generic_lifting h ho (show (U ∩ closure (Set.range f)).Nonempty from ⟨y,hu,hy⟩)
  obtain ⟨_,hw,p,rfl⟩ := mem_closure_iff.mp hz' V hv' hz
  refine ⟨f p,hv hw,p,?_,rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset ((hv'.preimage hf).mem_nhds (show p ∈ f ⁻¹' V from hw)) ?_
  intro q hq
  apply (graph_open_iff he).mpr
  simp only [FiberOpen,diagram_image]
  exact hh (f q) ⟨hq,subset_closure (Set.mem_range_self q)⟩ (e q) ⟨q,rfl⟩

end

end StructureCompetition.SemiGeometry
