module

public import StructureCompetition.SemiGeometry.Iterates

/-! Failure of lifting is thin, also along the closure of the previous discarded image. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F} {p : P}

lemma thin_of_failure {S : Set (F × E)} {B L : Set F} (h : Semi (fun z => z ∈ S))
    (hb : B ⊆ L) (hh : ∀ x ∈ B, ¬ LiftsOver S L x) : Thin B L := by
  intro x hx hn
  obtain ⟨U,ho,hu,hi⟩ := mem_nhdsWithin.mp hn
  obtain ⟨V,hv,_,⟨y,hy⟩,hV⟩ := generic_lifting h ho ⟨x,hu,hb hx⟩
  exact hh y (hi ⟨hv hy.1,hy.2⟩) (hV y hy)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma lift_survivor (he : IsEmbedding e) {T : Set P} {L : Set F} (hp : p ∈ T)
    (h : LiftsOver (restricted e f T) L (f p)) :
    ∀ U ∈ 𝓝 p, f '' (U ∩ T) ∈ 𝓝[L] f p :=
  (along_iff he).mp (h (e p) ⟨p,hp,rfl⟩)

variable (he : IsEmbedding e) (h : Semi (fun z => z ∈ Diagram e f))

include he h

theorem first_thin : Thin (glaeserBadImage f 0) (closure (Set.range f)) := by
  refine thin_of_failure (semi_restricted he h (semi_iter he h 0)) ?_ ?_
  · exact (image_subset_range _ _).trans subset_closure
  rintro _ ⟨p,⟨hp,hn⟩,rfl⟩ h'
  exact hn ((mem_glaeserStep_iff f _ p).mpr ⟨hp,lift_survivor he hp h'⟩)

theorem later_thin (i : ℕ) :
    Thin (glaeserBadImage f (i+1)) (closure (glaeserBadImage f i)) := by
  refine thin_of_failure (semi_restricted he h (semi_iter he h (i+1)))
    (glaeserBadImage_succ_subset_closure f i) ?_
  rintro _ ⟨p,⟨hp,hn⟩,rfl⟩ h'
  apply hn
  apply mem_glaeserIter_succ_of_open_along_bad_closure f i hp
  intro U hu
  exact (nhdsWithin_mono _ inter_subset_left) (lift_survivor he hp h' U hu)

end

end StructureCompetition.SemiGeometry
