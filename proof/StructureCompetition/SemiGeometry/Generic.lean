module

public import StructureCompetition.SemiGeometry.ConstantSigns

/-! A dense family of relative neighborhoods with open projection at every fiber point. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def LiftsOver (S : Set (E × F)) (L : Set E) (x : E) :=
  ∀ t, (x,t) ∈ S → ∀ V ∈ 𝓝 t, {y | ∃ a ∈ V, (y,a) ∈ S} ∈ 𝓝[L] x

variable {S T : Set (E × F)} {L U : Set E} {x : E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma lifts_union (h : LiftsOver S L x) (g : LiftsOver T L x) : LiftsOver (S ∪ T) L x := by
  intro t ht V hv
  rcases ht with ht|ht
  · exact Filter.mem_of_superset (h t ht V hv)
      (fun _ ⟨a,ha,ha'⟩ => ⟨a,ha,Or.inl ha'⟩)
  exact Filter.mem_of_superset (g t ht V hv)
    (fun _ ⟨a,ha,ha'⟩ => ⟨a,ha,Or.inr ha'⟩)

lemma lifts_piece (h : OpenPiece S) (ho : IsOpen U) (hu : (U ∩ L).Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ (V ∩ L).Nonempty ∧ ∀ x ∈ V ∩ L, LiftsOver S L x := by
  obtain ⟨V,hv,hv',hh,hc⟩ := uniform_truth h.1.project_fst ho hu
  refine ⟨V,hv,hv',hh,?_⟩
  intro x hx t ht W hw
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [hv'.mem_nhds hx.1,h.2 x t ht W hw] with y hy hy'
  intro hyL
  have h' : y ∈ Prod.fst '' S := (hc x hx y ⟨hy,hyL⟩).mp ⟨(x,t),ht,rfl⟩
  obtain ⟨⟨z,a⟩,hz,rfl⟩ := h'
  exact hy' a hz

theorem generic_lifting (h : Semi (fun z => z ∈ S)) (ho : IsOpen U) (hu : (U ∩ L).Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ (V ∩ L).Nonempty ∧ ∀ x ∈ V ∩ L, LiftsOver S L x := by
  have h' := open_cover h
  clear h
  induction h' generalizing U with
  | empty =>
    exact ⟨U,Subset.rfl,ho,hu,fun _ _ _ h => (notMem_empty _ h).elim⟩
  | single hp => exact lifts_piece hp ho hu
  | union _ _ i j =>
    obtain ⟨V,hv,hv',hvL,hv'₁⟩ := i ho hu
    obtain ⟨W,hw,hw',hwL,hw'₁⟩ := j hv' hvL
    exact ⟨W,hw.trans hv,hw',hwL,fun y hy =>
      lifts_union (hv'₁ y ⟨hw hy.1,hy.2⟩) (hw'₁ y hy)⟩

end

end StructureCompetition.SemiGeometry
