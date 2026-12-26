module

public import StructureCompetition.SemiGeometry.LocalPaths

/-! Finitely many connected components for semialgebraic subsets and embedded copies. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {S : Set E}

theorem finite_on_paths {Y : Type*} (h : Semi (fun z => z ∈ S)) (g : S → Y)
    (hg : ∀ u v, Joined u v → g u = g v) : (Set.range g).Finite := by
  have aux (T : Set E) (ht : Covered Piece T) (hts : T ⊆ S) :
      (g '' ((Subtype.val : S → E) ⁻¹' T)).Finite := by
    induction ht with
    | empty => simp
    | single hp =>
      apply Set.Subsingleton.finite
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      exact hg u v ((joinedIn_iff_joined u.property v.property).mp
        ((hp.2.joinedIn u.val hu v.val hv).mono hts))
    | union _ _ i j =>
      rw [preimage_union,image_union]
      exact (i (subset_union_left.trans hts)).union (j (subset_union_right.trans hts))
  have he : (Subtype.val : S → E) ⁻¹' S = univ := Set.eq_univ_of_forall fun z => z.property
  simpa only [he,image_univ] using aux S (path_cover h) Subset.rfl

theorem components_of_homeomorph {X : Type*} [TopologicalSpace X] (e : S ≃ₜ X)
    (h : Semi (fun z => z ∈ S)) : Finite (ConnectedComponents X) := by
  let _ := locally_path_connected h
  let _ := e.locallyPathConnectedSpace
  let g := fun z : S => ConnectedComponents.mk (e z)
  have hg : (Set.range g).Finite := finite_on_paths h g (fun u v hj =>
    ConnectedComponents.coe_eq_coe.mpr ((connectedComponent_eq_iff_joined _ _).mpr
      (hj.map e.continuous)))
  have hu : Set.range g = univ := by
    apply Set.eq_univ_of_forall
    intro c
    obtain ⟨x,rfl⟩ := Quotient.exists_rep c
    exact ⟨e.symm x,by simp [g]; rfl⟩
  rw [hu] at hg
  exact Set.finite_univ_iff.mp hg

theorem finite_components (h : Semi (fun z => z ∈ S)) : Finite (ConnectedComponents S) :=
  components_of_homeomorph (Homeomorph.refl S) h

theorem finite_embedded {X : Type*} [TopologicalSpace X] {f : X → E}
    (he : Topology.IsEmbedding f) (h : Semi (fun z => z ∈ Set.range f)) :
    Finite (ConnectedComponents X) :=
  components_of_homeomorph he.toHomeomorph.symm h

end

end StructureCompetition.SemiGeometry
