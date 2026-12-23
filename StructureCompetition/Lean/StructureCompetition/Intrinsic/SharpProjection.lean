module

public import StructureCompetition.Intrinsic.Coverage

/-! STABLE-CORE, Theorem 2, with the entire semialgebraic source and the ambient linear projection. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open RealProjection SemiGeometry
noncomputable section

def SharpProjection (d r : ℕ) :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Set E) (π : E →ₗ[ℝ] V d),
    Semi (fun z => z ∈ s) ∧
    Semi (fun z => z ∈ Diagram (Subtype.val : s → E) (fun p => π p.val)) ∧
    Coverage s (fun p => π p.val) r

theorem sharp_projection_one : SharpProjection 1 2 := by
  refine ⟨Base 0, inferInstance, inferInstance, inferInstance, stepASet 0,
    LinearMap.fst ℝ _ _,first_graph,?_,first_coverage⟩
  exact polynomial_diagram first_graph PMap.fst

theorem sharp_projection_succ (n : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    SharpProjection (n+2) r := by
  refine ⟨SharpAmbient n r, inferInstance, inferInstance, inferInstance, sharpSpace n r,
    LinearMap.fst ℝ _ _,sharp_semi n r,?_,?_⟩
  · exact polynomial_diagram (sharp_semi n r) PMap.fst
  let top := fun m : MetricSpace (AuxSpace (n+2)) =>
    @instTopologicalSpaceProd (V (n+2)) (AuxSpace (n+2) × (Fin r → ℝ)) inferInstance
      (@instTopologicalSpaceProd (AuxSpace (n+2)) (Fin r → ℝ) m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace inferInstance)
  change @Coverage _ (top (auxGroup (n+2)).toMetricSpace) (n+2) (sharpSpace n r) (sharpProj n r) r
  rw [aux_metric]
  exact theorem2_sharpness_coverage n hr

theorem sharp_projection (d r : ℕ) (h : d = 1 ∧ r = 2 ∨ 2 ≤ d ∧ 2 ≤ r) :
    SharpProjection d r := by
  rcases h with ⟨rfl,rfl⟩|⟨hd,hr⟩
  · exact sharp_projection_one
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact sharp_projection_succ n hr

end
end StructureCompetition.Intrinsic
