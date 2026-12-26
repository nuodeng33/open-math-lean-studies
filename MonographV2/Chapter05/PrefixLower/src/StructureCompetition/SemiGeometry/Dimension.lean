module

public import StructureCompetition.SemiGeometry.Images

/-! Dimension from the largest real linear projection with nonempty interior. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology Module
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def ShowsDim (S : Set E) (k : ℕ) :=
  ∃ g : E →ₗ[ℝ] Model k, (interior (g '' S)).Nonempty

def dimension (S : Set E) := sSup {n | ShowsDim S n}

variable {S T : Set E} {k : ℕ}

omit [FiniteDimensional ℝ E] in
theorem shows_zero (h : S.Nonempty) : ShowsDim S 0 := by
  let g : E →ₗ[ℝ] Model 0 := 0
  have he : g '' S = Set.univ :=
    Set.eq_univ_of_forall fun z => h.elim fun x hx => ⟨x,hx,Subsingleton.elim _ _⟩
  exact ⟨g,by rw [he,interior_univ]; exact univ_nonempty⟩

lemma ShowsDim.le_rank (h : ShowsDim S k) : k ≤ finrank ℝ E := by
  obtain ⟨g,hg⟩ := h
  have hs : g '' S ⊆ (g.range : Set (Model k)) := image_subset_range _ _
  have hu : Function.Surjective g := LinearMap.range_eq_top.mp
    (g.range.eq_top_of_nonempty_interior' (hg.mono (interior_mono hs)))
  simpa [Model] using LinearMap.finrank_le_finrank_of_surjective hu

lemma dims_bdd (S : Set E) : BddAbove {n | ShowsDim S n} :=
  ⟨finrank ℝ E,fun _ h => ShowsDim.le_rank h⟩

theorem ShowsDim.le (h : ShowsDim S k) : k ≤ dimension S :=
  le_csSup (dims_bdd S) h

theorem realized (hs : S.Nonempty) : ShowsDim S (dimension S) :=
  Nat.sSup_mem (show {n | ShowsDim S n}.Nonempty from ⟨0,shows_zero hs⟩) (dims_bdd S)

lemma dim_mono (hs : S.Nonempty) (ht : S ⊆ T) : dimension S ≤ dimension T := by
  obtain ⟨g,hg⟩ := realized hs
  exact ShowsDim.le ⟨g,hg.mono (interior_mono (image_mono ht))⟩

theorem increase (g : E →ₗ[ℝ] Model k) (a : E →ₗ[ℝ] ℝ)
    (h : (interior (g.prod a '' S)).Nonempty) : k < dimension S := by
  let j := joinCoord k
  let U := interior (g.prod a '' S)
  have ho : IsOpen (j '' U) := j.toContinuousLinearEquiv.isOpenMap _ isOpen_interior
  have hi : j '' U ⊆ (j.toLinearMap.comp (g.prod a)) '' S := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := interior_subset hx
    exact ⟨z,hz,rfl⟩
  exact ShowsDim.le (k := k+1) ⟨j.toLinearMap.comp (g.prod a),(h.image j).mono (interior_maximal hi ho)⟩

end

end StructureCompetition.SemiGeometry
