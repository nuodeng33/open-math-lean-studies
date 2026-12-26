module

public import StructureCompetition.SemiGeometry.Vertical

/-! A finite cover by semialgebraic path-connected sets, one coordinate at a time. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def Piece (U : Set E) := Semi (fun x => x ∈ U) ∧ IsPathConnected U

omit [FiniteDimensional ℝ E] in
lemma restrict_semi {U : Set (E × ℝ)} {A : Set E}
    (hu : Semi (fun z => z ∈ U)) (ha : Semi (fun x => x ∈ A)) :
    Semi (fun z => z ∈ restrictBase U A) :=
  hu.and (ha.preimage PMap.fst)

lemma strip_cover {U : Set (E × ℝ)} (hu : Strip U)
    (ih : ∀ A : Set E, Semi (fun x => x ∈ A) → Covered Piece A) :
    Covered Piece U := by
  have h := (scalar_sections hu.1).refine (Q := fun A => Selects U A ∧ IsPathConnected A)
    (fun B _ hB => by
      obtain ⟨hb,g,hg,hg'⟩ := hB
      refine (ih _ hb).refine ?_
      intro A ha hA
      exact .single ⟨⟨hA.1,g,hg.mono ha,fun _ h => hg' _ (ha h)⟩,hA.2⟩)
  have he : restrictBase U ∅ = ∅ := by ext x; simp [restrictBase]
  have hh (A B : Set E) :
      restrictBase U (A ∪ B) = restrictBase U A ∪ restrictBase U B := by
    ext x
    simp only [restrictBase,mem_union,mem_ofPred_eq,and_or_left]
  rw [← over_proj U]
  refine h.map (restrictBase U) he hh ?_
  rintro A ⟨⟨ha,g,hc,hg⟩,hA⟩
  exact .single ⟨restrict_semi hu.1 ha,path_over hu.2.2 hA hc hg⟩

lemma cover_step {S : Set (E × ℝ)} (h : Semi (fun z => z ∈ S))
    (ih : ∀ A : Set E, Semi (fun x => x ∈ A) → Covered Piece A) :
    Covered Piece S :=
  (strips h).refine fun _ _ hU => strip_cover hU ih

omit [FiniteDimensional ℝ F] in
theorem cover_transfer (e : E ≃ₗ[ℝ] F) {S : Set F}
    (h : Covered Piece (e ⁻¹' S)) : Covered Piece S := by
  rw [← image_preimage_eq S e.surjective]
  refine h.map (fun A => e '' A) (image_empty _) (image_union _) ?_
  rintro A ⟨ha,hp⟩
  refine .single ⟨?_,hp.image e.toLinearMap.continuous_of_finiteDimensional⟩
  exact (ha.preimage (PMap.linear e.symm.toLinearMap)).congr
    (fun x => by change e.symm x ∈ A ↔ _; simp [LinearEquiv.image_eq_preimage_symm])

lemma model_cover (n : ℕ) (S : Set (Model n)) (h : Semi (fun x => x ∈ S)) :
    Covered Piece S := by
  induction n with
  | zero =>
    rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he]; exact .empty
    have he : S = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx,fun _ _ => Subsingleton.elim _ _⟩
    exact .single ⟨h,by rw [he]; exact isPathConnected_singleton x⟩
  | succ n ih =>
    exact cover_transfer (joinCoord n)
      (cover_step (h.preimage (PMap.linear (joinCoord n).toLinearMap)) ih)

theorem path_cover {S : Set E} (h : Semi (fun x => x ∈ S)) : Covered Piece S :=
  cover_transfer (fromModel E)
    (model_cover _ _ (h.preimage (PMap.linear (fromModel E).toLinearMap)))

theorem finite_path_cover {S : Set E} (h : Semi (fun x => x ∈ S)) :
    ∃ C : Set (Set E), C.Finite ∧ ⋃₀ C = S ∧ ∀ U ∈ C, Semi (fun x => x ∈ U) ∧ IsPathConnected U :=
  (path_cover h).finite

end

end StructureCompetition.SemiGeometry
