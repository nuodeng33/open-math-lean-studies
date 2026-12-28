module

public import StructureCompetition.SemiGeometry.Restricted

/-! Semialgebraicity throughout refinement and of the discarded output values. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F} {p : P}

variable (he : IsEmbedding e) (h : Semi (fun z => z ∈ Diagram e f))

omit [TopologicalSpace P] in
theorem semi_target (e : P → E) (f : P → F)
    (hg : Semi (fun z => z ∈ Diagram e f)) : Semi (fun x => x ∈ closure (Set.range f)) := by
  rw [← diagram_image e f]
  exact semi_closure hg.project_fst

include he h

theorem semi_step {T : Set P} (ht : Semi (fun z => z ∈ e '' T)) :
    Semi (fun z => z ∈ e '' glaeserStep f T) := by
  have hr := semi_restricted he h ht
  have hl := semi_target e f h
  have hh : Semi (fun z : E × F =>
      (z.2,z.1) ∈ restricted e f T ∧ Along (restricted e f T) (closure (Set.range f)) (z.2,z.1)) :=
    (hr.and (semi_along hr hl)).preimage (PMap.snd.prod PMap.fst)
  refine hh.exists_vector.congr ?_
  intro x
  change (∃ y, (y,x) ∈ restricted e f T ∧ Along (restricted e f T)
    (closure (Set.range f)) (y,x)) ↔ _
  constructor
  · rintro ⟨y,⟨q,hq,heq⟩,ha⟩
    obtain ⟨rfl,rfl⟩ := (show f q = y ∧ e q = x from Prod.mk.inj heq)
    exact ⟨q,(mem_glaeserStep_iff _ _ _).mpr ⟨hq,(along_iff he).mp ha⟩,rfl⟩
  rintro ⟨q,hq,rfl⟩
  obtain ⟨hp,ha⟩ := (mem_glaeserStep_iff _ _ _).mp hq
  exact ⟨f q,⟨q,hp,rfl⟩,(along_iff he).mpr ha⟩

theorem semi_iter (i : ℕ) : Semi (fun z => z ∈ e '' glaeserIter f i) := by
  induction i with
  | zero =>
    rw [glaeserIter_zero,image_univ]
    exact semi_parameter h
  | succ i ih => exact semi_step he h ih

theorem semi_bad (i : ℕ) : Semi (fun z => z ∈ glaeserBadImage f i) := by
  let T := glaeserIter f i \ glaeserIter f (i+1)
  have ht : Semi (fun x => x ∈ e '' T) := by
    unfold T
    rw [image_sdiff he.injective]
    exact (semi_iter he h i).and (semi_iter he h (i+1)).neg
  have hh := (semi_restricted he h ht).project_fst
  rw [restricted_image] at hh
  exact hh

end

end StructureCompetition.SemiGeometry
