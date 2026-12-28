module

public import StructureCompetition.SemiGeometry.Failure

/-! Glaeser stabilization by the dimension of the original closed output set. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F} {p : P}

variable (he : IsEmbedding e) (h : Semi (fun z => z ∈ Diagram e f))

include he h

theorem first_drop (hn : (glaeserBadImage f 0).Nonempty) :
    dimension (glaeserBadImage f 0) < dimension (closure (Set.range f)) :=
  dimension_drop (semi_target e f h) (semi_bad he h 0)
    ((image_subset_range _ _).trans subset_closure) hn (first_thin he h)

theorem later_drop (i : ℕ) (hn : (glaeserBadImage f i).Nonempty)
    (hn' : (glaeserBadImage f (i+1)).Nonempty) :
    dimension (glaeserBadImage f (i+1)) < dimension (glaeserBadImage f i) := by
  have hi := semi_bad he h i
  have hd := dimension_drop (semi_closure hi) (semi_bad he h (i+1))
    (glaeserBadImage_succ_subset_closure f i) hn' (later_thin he h i)
  rwa [closure_dimension hi hn] at hd

theorem stabilization :
    glaeserIter f (dimension (closure (Set.range f)) + 1) =
      glaeserIter f (dimension (closure (Set.range f))) ∧
    stableCore f = glaeserIter f (dimension (closure (Set.range f))) :=
  glaeserIter_stabilizes_of_dim_drop f _ dimension (first_drop he h) (later_drop he h)

theorem stable_semi : Semi (fun x => x ∈ e '' stableCore f) := by
  rw [(stabilization he h).2]
  exact semi_iter he h _

theorem stable_finite : Finite (ConnectedComponents (stableCore f)) := by
  let g : stableCore f → E := fun z => e z.val
  have hg : IsEmbedding g := he.comp IsEmbedding.subtypeVal
  apply finite_embedded hg
  have hh := stable_semi he h
  rw [image_eq_range] at hh
  exact hh

theorem stable_local : LocallyPathConnectedSpace (stableCore f) := by
  let g : stableCore f → E := fun z => e z.val
  have hg : IsEmbedding g := he.comp IsEmbedding.subtypeVal
  have hs := stable_semi he h
  rw [image_eq_range] at hs
  let _ : LocallyPathConnectedSpace (Set.range g) := locally_path_connected hs
  exact hg.toHomeomorph.symm.locallyPathConnectedSpace

end

end StructureCompetition.SemiGeometry
